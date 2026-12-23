/*
 * Copyright (c) 2026 5G-Lean contributors. All rights reserved.
 *
 * LD_PRELOAD shim for hosts whose kernel has no SCTP. It replaces the SCTP
 * transport of NGAP by TCP with one frame per SCTP user message:
 *
 *     4 octets payload length | 4 octets PPID | 2 octets stream | payload
 *
 * Only the transport changes: the NGAP and NAS octets that the two programs
 * exchange are those they would give to SCTP. Never use it where SCTP exists.
 */
#define _GNU_SOURCE
#include <arpa/inet.h>
#include <errno.h>
#include <netinet/in.h>
#include <netinet/sctp.h>
#include <stdint.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/syscall.h>
#include <unistd.h>

#define SHIM_SOL_SCTP 132

/* The kernels without SCTP that this shim was written for have no IPv6 either,
 * and UERANSIM opens IPv6 sockets (NGAP and its simulated radio link): they
 * become IPv4 ones, and IPv4-mapped addresses become IPv4 addresses. */
static socklen_t to_ipv4(const struct sockaddr *a, socklen_t len, struct sockaddr_storage *out)
{
    memset(out, 0, sizeof(*out));
    if (a->sa_family == AF_INET6) {
        const struct sockaddr_in6 *six = (const struct sockaddr_in6 *)a;
        struct sockaddr_in *four = (struct sockaddr_in *)out;
        four->sin_family = AF_INET;
        four->sin_port = six->sin6_port;
        memcpy(&four->sin_addr, &six->sin6_addr.s6_addr[12], 4);
        return sizeof(*four);
    }
    memcpy(out, a, len);
    return len;
}

int bind(int fd, const struct sockaddr *a, socklen_t len)
{
    struct sockaddr_storage s;
    socklen_t n = to_ipv4(a, len, &s);
    return (int)syscall(SYS_bind, fd, &s, n);
}

int connect(int fd, const struct sockaddr *a, socklen_t len)
{
    struct sockaddr_storage s;
    socklen_t n = to_ipv4(a, len, &s);
    return (int)syscall(SYS_connect, fd, &s, n);
}

ssize_t sendto(int fd, const void *buf, size_t n, int flags, const struct sockaddr *a,
               socklen_t len)
{
    struct sockaddr_storage s;
    if (a) {
        len = to_ipv4(a, len, &s);
        a = (const struct sockaddr *)&s;
    }
    return syscall(SYS_sendto, fd, buf, n, flags, a, len);
}

int socket(int domain, int type, int protocol)
{
    if (domain == AF_INET6)
        domain = AF_INET;
    if (protocol == IPPROTO_SCTP) {
        protocol = IPPROTO_TCP;
        type = (type & ~0xf) | SOCK_STREAM;
    }
    return (int)syscall(SYS_socket, domain, type, protocol);
}

int setsockopt(int fd, int level, int optname, const void *optval, socklen_t optlen)
{
    if (level == SHIM_SOL_SCTP || level == IPPROTO_IPV6)
        return 0;
    return (int)syscall(SYS_setsockopt, fd, level, optname, optval, optlen);
}

int getsockopt(int fd, int level, int optname, void *optval, socklen_t *optlen)
{
    if (level == SHIM_SOL_SCTP) {
        if (optval && optlen) {
            memset(optval, 0, *optlen);
            /* UERANSIM reads the stream counts here and divides by them. */
            if (optname == SCTP_STATUS && *optlen >= sizeof(struct sctp_status)) {
                struct sctp_status *st = optval;
                st->sstat_state = SCTP_ESTABLISHED;
                st->sstat_instrms = 10;
                st->sstat_outstrms = 10;
            }
        }
        return 0;
    }
    return (int)syscall(SYS_getsockopt, fd, level, optname, optval, optlen);
}

int sctp_bindx(int sd, struct sockaddr *addrs, int addrcnt, int flags)
{
    (void)addrcnt;
    (void)flags;
    socklen_t len = addrs->sa_family == AF_INET6 ? sizeof(struct sockaddr_in6)
                                                 : sizeof(struct sockaddr_in);
    return bind(sd, addrs, len);
}

int sctp_connectx(int sd, struct sockaddr *addrs, int addrcnt, sctp_assoc_t *id)
{
    (void)addrcnt;
    if (id)
        *id = 1;
    socklen_t len = addrs->sa_family == AF_INET6 ? sizeof(struct sockaddr_in6)
                                                 : sizeof(struct sockaddr_in);
    return connect(sd, addrs, len);
}

static int read_all(int fd, void *buf, size_t n)
{
    uint8_t *p = buf;
    while (n > 0) {
        ssize_t r = recv(fd, p, n, 0);
        if (r == 0)
            return 0;
        if (r < 0) {
            if (errno == EINTR || errno == EAGAIN)
                continue;
            return -1;
        }
        p += r;
        n -= (size_t)r;
    }
    return 1;
}

static int write_all(int fd, const void *buf, size_t n)
{
    const uint8_t *p = buf;
    while (n > 0) {
        ssize_t r = send(fd, p, n, MSG_NOSIGNAL);
        if (r < 0) {
            if (errno == EINTR || errno == EAGAIN)
                continue;
            return -1;
        }
        p += r;
        n -= (size_t)r;
    }
    return 1;
}

int sctp_sendmsg(int sd, const void *msg, size_t len, struct sockaddr *to, socklen_t tolen,
                 uint32_t ppid, uint32_t flags, uint16_t stream_no, uint32_t timetolive,
                 uint32_t context)
{
    static uint8_t frame[1 << 17];
    (void)to;
    (void)tolen;
    (void)flags;
    (void)timetolive;
    (void)context;
    if (len + 10 > sizeof(frame)) {
        errno = EMSGSIZE;
        return -1;
    }
    uint32_t n = htonl((uint32_t)len);
    uint16_t s = htons(stream_no);
    memcpy(frame, &n, 4);
    memcpy(frame + 4, &ppid, 4); /* the caller already gives it in network order */
    memcpy(frame + 8, &s, 2);
    memcpy(frame + 10, msg, len);
    if (write_all(sd, frame, len + 10) < 0)
        return -1;
    return (int)len;
}

/* Both programs wait for the COMM_UP notification of an association before they
 * use it: the first read of each descriptor returns it. */
static uint8_t notified[65536];

static int comm_up(void *msg, size_t len, int *msg_flags)
{
    struct sctp_assoc_change c;
    if (len < sizeof(c))
        return 0;
    memset(&c, 0, sizeof(c));
    c.sac_type = SCTP_ASSOC_CHANGE;
    c.sac_length = sizeof(c);
    c.sac_state = SCTP_COMM_UP;
    c.sac_outbound_streams = 10;
    c.sac_inbound_streams = 10;
    c.sac_assoc_id = 1;
    memcpy(msg, &c, sizeof(c));
    if (msg_flags)
        *msg_flags = MSG_NOTIFICATION | MSG_EOR;
    return (int)sizeof(c);
}

int sctp_recvmsg(int sd, void *msg, size_t len, struct sockaddr *from, socklen_t *fromlen,
                 struct sctp_sndrcvinfo *sinfo, int *msg_flags)
{
    uint8_t hdr[10];
    if (sd >= 0 && sd < (int)sizeof(notified) && !notified[sd]) {
        notified[sd] = 1;
        int c = comm_up(msg, len, msg_flags);
        if (c > 0) {
            if (from && fromlen)
                getpeername(sd, from, fromlen);
            if (sinfo)
                memset(sinfo, 0, sizeof(*sinfo));
            return c;
        }
    }
    int r = read_all(sd, hdr, sizeof(hdr));
    if (r <= 0)
        return r;
    uint32_t n;
    uint16_t s;
    memcpy(&n, hdr, 4);
    n = ntohl(n);
    memcpy(&s, hdr + 8, 2);
    if (n > len) {
        errno = EMSGSIZE;
        return -1;
    }
    r = read_all(sd, msg, n);
    if (r <= 0)
        return r;
    if (from && fromlen)
        getpeername(sd, from, fromlen);
    if (sinfo) {
        memset(sinfo, 0, sizeof(*sinfo));
        memcpy(&sinfo->sinfo_ppid, hdr + 4, 4);
        sinfo->sinfo_stream = ntohs(s);
        sinfo->sinfo_assoc_id = 1;
    }
    if (msg_flags)
        *msg_flags = MSG_EOR;
    return (int)n;
}
