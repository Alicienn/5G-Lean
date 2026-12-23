// Copyright (c) 2026 5G-Lean contributors. All rights reserved.

// Package sctp replaces github.com/ishidawataru/sctp in the PacketRusher build
// of the interop lab, on hosts whose kernel has no SCTP. That package issues raw
// system calls, so the LD_PRELOAD shim (../../sctp_shim.c) cannot reach it. This
// one carries each SCTP user message over TCP with the framing of the shim:
//
//	4 octets payload length | 4 octets PPID | 2 octets stream | payload
//
// Only the part of the interface that PacketRusher uses is provided, and only
// the dialling side works. Never use it where SCTP exists.
package sctp

import (
	"encoding/binary"
	"errors"
	"io"
	"net"
	"sync"
	"syscall"
	"time"
)

// SCTPAddr mirrors the address type of the replaced package.
type SCTPAddr struct {
	IPAddrs []net.IPAddr
	Port    int
}

func (a *SCTPAddr) tcp() *net.TCPAddr {
	if a == nil {
		return nil
	}
	t := &net.TCPAddr{Port: a.Port}
	if len(a.IPAddrs) > 0 {
		t.IP = a.IPAddrs[0].IP
	}
	return t
}

// Network returns "sctp".
func (a *SCTPAddr) Network() string { return "sctp" }

func (a *SCTPAddr) String() string { return a.tcp().String() }

// ResolveSCTPAddr resolves "host:port".
func ResolveSCTPAddr(_, address string) (*SCTPAddr, error) {
	t, err := net.ResolveTCPAddr("tcp4", address)
	if err != nil {
		return nil, err
	}
	return &SCTPAddr{IPAddrs: []net.IPAddr{{IP: t.IP}}, Port: t.Port}, nil
}

// InitMsg mirrors the association parameters; TCP ignores them.
type InitMsg struct {
	NumOstreams    uint16
	MaxInstreams   uint16
	MaxAttempts    uint16
	MaxInitTimeout uint16
}

// SndRcvInfo mirrors the per-message information. PPID holds the octets in
// network order as read into a little-endian word, as the kernel interface does.
type SndRcvInfo struct {
	Stream  uint16
	SSN     uint16
	Flags   uint16
	_       uint16
	PPID    uint32
	Context uint32
	TTL     uint32
	TSN     uint32
	CumTSN  uint32
	AssocID int32
}

// SCTP_EVENT_DATA_IO mirrors the event flag of the replaced package.
const SCTP_EVENT_DATA_IO = 1

// SCTPConn is one association, carried by a TCP connection.
type SCTPConn struct {
	conn net.Conn
	send sync.Mutex
}

// DialSCTPExt connects to raddr from laddr.
func DialSCTPExt(_ string, laddr, raddr *SCTPAddr, _ InitMsg) (*SCTPConn, error) {
	d := net.Dialer{}
	if laddr != nil {
		d.LocalAddr = laddr.tcp()
	}
	c, err := d.Dial("tcp4", raddr.String())
	if err != nil {
		return nil, err
	}
	return &SCTPConn{conn: c}, nil
}

// DialSCTP connects to raddr from laddr.
func DialSCTP(net_ string, laddr, raddr *SCTPAddr) (*SCTPConn, error) {
	return DialSCTPExt(net_, laddr, raddr, InitMsg{})
}

// SubscribeEvents does nothing: no notification is delivered.
func (c *SCTPConn) SubscribeEvents(int) error { return nil }

// GetDefaultSentParam returns empty parameters.
func (c *SCTPConn) GetDefaultSentParam() (*SndRcvInfo, error) { return &SndRcvInfo{}, nil }

// SetDefaultSentParam does nothing.
func (c *SCTPConn) SetDefaultSentParam(*SndRcvInfo) error { return nil }

// SCTPWrite sends one user message.
func (c *SCTPConn) SCTPWrite(b []byte, info *SndRcvInfo) (int, error) {
	frame := make([]byte, 10+len(b))
	binary.BigEndian.PutUint32(frame, uint32(len(b)))
	if info != nil {
		binary.LittleEndian.PutUint32(frame[4:], info.PPID)
		binary.BigEndian.PutUint16(frame[8:], info.Stream)
	}
	copy(frame[10:], b)
	c.send.Lock()
	defer c.send.Unlock()
	if _, err := c.conn.Write(frame); err != nil {
		return 0, err
	}
	return len(b), nil
}

// SCTPRead receives one user message.
func (c *SCTPConn) SCTPRead(b []byte) (int, *SndRcvInfo, error) {
	var head [10]byte
	if _, err := io.ReadFull(c.conn, head[:]); err != nil {
		return 0, nil, err
	}
	n := int(binary.BigEndian.Uint32(head[:]))
	if n > len(b) {
		return 0, nil, syscall.EMSGSIZE
	}
	if _, err := io.ReadFull(c.conn, b[:n]); err != nil {
		return 0, nil, err
	}
	return n, &SndRcvInfo{
		PPID:   binary.LittleEndian.Uint32(head[4:]),
		Stream: binary.BigEndian.Uint16(head[8:]),
	}, nil
}

// Read receives one user message.
func (c *SCTPConn) Read(b []byte) (int, error) {
	n, _, err := c.SCTPRead(b)
	return n, err
}

// Write sends one user message with no payload protocol identifier.
func (c *SCTPConn) Write(b []byte) (int, error) { return c.SCTPWrite(b, nil) }

// Close closes the association.
func (c *SCTPConn) Close() error { return c.conn.Close() }

// RemoteAddr returns the peer address.
func (c *SCTPConn) RemoteAddr() net.Addr { return c.conn.RemoteAddr() }

// LocalAddr returns the local address.
func (c *SCTPConn) LocalAddr() net.Addr { return c.conn.LocalAddr() }

// SetDeadline sets the read and write deadlines.
func (c *SCTPConn) SetDeadline(t time.Time) error { return c.conn.SetDeadline(t) }

// SetReadDeadline sets the read deadline.
func (c *SCTPConn) SetReadDeadline(t time.Time) error { return c.conn.SetReadDeadline(t) }

// SetWriteDeadline sets the write deadline.
func (c *SCTPConn) SetWriteDeadline(t time.Time) error { return c.conn.SetWriteDeadline(t) }

var errListen = errors.New("sctp over tcp: listening is not provided")

// SCTPListener exists for the server code of PacketRusher, unused by the lab.
type SCTPListener struct{}

// Accept always fails.
func (l *SCTPListener) Accept() (net.Conn, error) { return nil, errListen }

// AcceptSCTP always fails.
func (l *SCTPListener) AcceptSCTP() (*SCTPConn, error) { return nil, errListen }

// Close does nothing.
func (l *SCTPListener) Close() error { return nil }

// ListenSCTP always fails.
func ListenSCTP(string, *SCTPAddr) (*SCTPListener, error) { return nil, errListen }

// ListenSCTPExt always fails.
func ListenSCTPExt(string, *SCTPAddr, InitMsg) (*SCTPListener, error) { return nil, errListen }

// NewSCTPConn always returns nil.
func NewSCTPConn(int, func([]byte) error) *SCTPConn { return nil }

// NewSCTPSndRcvInfoWrappedConn returns c.
func NewSCTPSndRcvInfoWrappedConn(c *SCTPConn) *SCTPConn { return c }
