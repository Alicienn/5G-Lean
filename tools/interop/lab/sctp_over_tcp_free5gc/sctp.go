// Copyright (c) 2026 5G-Lean contributors. All rights reserved.

// Package sctp replaces github.com/free5gc/sctp in the AMF of the free5GC lab,
// on hosts whose kernel has no SCTP. That package issues raw system calls, so
// the LD_PRELOAD shim (../../sctp_shim.c) cannot reach it. This one carries each
// SCTP user message over TCP with the framing of the shim:
//
//	4 octets payload length | 4 octets PPID | 2 octets stream | payload
//
// Only the part of the interface that the AMF uses is provided, and only the
// listening side works. Never use it where SCTP exists.
package sctp

import (
	"encoding/binary"
	"io"
	"net"
	"sync"
	"sync/atomic"
	"syscall"
	"time"
)

// SCTPAddr mirrors the address type of the replaced package.
type SCTPAddr struct {
	IPAddrs []net.IPAddr
	Port    int
}

func (a *SCTPAddr) tcp() *net.TCPAddr {
	t := &net.TCPAddr{Port: a.Port}
	if len(a.IPAddrs) > 0 {
		t.IP = a.IPAddrs[0].IP
	}
	return t
}

// Network returns "sctp".
func (a *SCTPAddr) Network() string { return "sctp" }

func (a *SCTPAddr) String() string { return a.tcp().String() }

// InitMsg, RtoInfo and AssocInfo mirror the association parameters; TCP ignores them.
type InitMsg struct {
	NumOstreams    uint16
	MaxInstreams   uint16
	MaxAttempts    uint16
	MaxInitTimeout uint16
}

// RtoInfo mirrors the retransmission parameters.
type RtoInfo struct {
	SrtoAssocID int32
	SrtoInitial uint32
	SrtoMax     uint32
	StroMin     uint32
}

// SCTPAssocID identifies an association.
type SCTPAssocID int32

// AssocInfo mirrors the association limits.
type AssocInfo struct {
	AssocID    SCTPAssocID
	AsocMaxRxt uint16
}

// SocketConfig mirrors the listening configuration.
type SocketConfig struct {
	InitMsg   InitMsg
	RtoInfo   *RtoInfo
	AssocInfo *AssocInfo
}

// SndRcvInfo mirrors the per-message information. PPID holds the octets in
// network order as read into a little-endian word, as the kernel interface does.
type SndRcvInfo struct {
	Stream uint16
	PPID   uint32
}

// Event flags of the replaced package.
const (
	SCTP_EVENT_DATA_IO     = 1
	SCTP_EVENT_ASSOCIATION = 2
	SCTP_EVENT_SHUTDOWN    = 32
)

// SCTPState is the state of an association change.
type SCTPState uint16

// Association states and notification types of the replaced package.
const (
	SCTP_COMM_LOST     SCTPState = 1
	SCTP_SHUTDOWN_COMP SCTPState = 3
)

// SCTPNotificationType is the type of a notification.
type SCTPNotificationType int

// Notification types of the replaced package.
const (
	SCTP_ASSOC_CHANGE   SCTPNotificationType = 0x8001
	SCTP_SHUTDOWN_EVENT SCTPNotificationType = 0x8005
)

// Notification mirrors the notifications; this package delivers none.
type Notification interface {
	Type() SCTPNotificationType
	Flags() uint16
	Length() uint32
}

// SCTPAssocChangeEvent is never delivered.
type SCTPAssocChangeEvent struct{ state SCTPState }

// Type returns SCTP_ASSOC_CHANGE.
func (*SCTPAssocChangeEvent) Type() SCTPNotificationType { return SCTP_ASSOC_CHANGE }

// Flags returns 0.
func (*SCTPAssocChangeEvent) Flags() uint16 { return 0 }

// Length returns 0.
func (*SCTPAssocChangeEvent) Length() uint32 { return 0 }

// State returns the state of the association.
func (e *SCTPAssocChangeEvent) State() SCTPState { return e.state }

// SCTPListener is a TCP listener that stands for an SCTP one.
type SCTPListener struct {
	l       net.Listener
	addr    *SCTPAddr
	stopped atomic.Bool
}

// Listen listens on laddr.
func (c *SocketConfig) Listen(_ string, laddr *SCTPAddr) (*SCTPListener, error) {
	l, err := net.Listen("tcp4", laddr.tcp().String())
	if err != nil {
		return nil, err
	}
	return &SCTPListener{l: l, addr: laddr}, nil
}

// AcceptSCTP waits for an association.
func (l *SCTPListener) AcceptSCTP(int) (*SCTPConn, error) {
	c, err := l.l.Accept()
	if err != nil {
		return nil, err
	}
	return &SCTPConn{conn: c}, nil
}

// Addr returns the listening address.
func (l *SCTPListener) Addr() net.Addr { return l.addr }

// Close closes the listener.
func (l *SCTPListener) Close() error {
	l.stopped.Store(true)
	return l.l.Close()
}

// IsStopped tells whether Close has been called.
func (l *SCTPListener) IsStopped() bool { return l.stopped.Load() }

// SCTPConn is one association, carried by a TCP connection.
type SCTPConn struct {
	conn net.Conn
	send sync.Mutex
	def  SndRcvInfo
}

// GetDefaultSentParam returns the information used by Write.
func (c *SCTPConn) GetDefaultSentParam() (*SndRcvInfo, error) {
	info := c.def
	return &info, nil
}

// SetDefaultSentParam sets the information used by Write.
func (c *SCTPConn) SetDefaultSentParam(info *SndRcvInfo) error {
	c.def = *info
	return nil
}

// SubscribeEvents does nothing.
func (c *SCTPConn) SubscribeEvents(int) error { return nil }

// SetReadBuffer does nothing.
func (c *SCTPConn) SetReadBuffer(int) error { return nil }

// SetReadTimeout does nothing: reads block until a message or the end.
func (c *SCTPConn) SetReadTimeout(syscall.Timeval) error { return nil }

// SCTPRead receives one user message.
func (c *SCTPConn) SCTPRead(b []byte) (int, *SndRcvInfo, Notification, error) {
	var head [10]byte
	if _, err := io.ReadFull(c.conn, head[:]); err != nil {
		return 0, nil, nil, err
	}
	n := int(binary.BigEndian.Uint32(head[:]))
	if n > len(b) {
		return 0, nil, nil, syscall.EMSGSIZE
	}
	if _, err := io.ReadFull(c.conn, b[:n]); err != nil {
		return 0, nil, nil, err
	}
	return n, &SndRcvInfo{
		PPID:   binary.LittleEndian.Uint32(head[4:]),
		Stream: binary.BigEndian.Uint16(head[8:]),
	}, nil, nil
}

// Write sends one user message with the default information.
func (c *SCTPConn) Write(b []byte) (int, error) {
	frame := make([]byte, 10+len(b))
	binary.BigEndian.PutUint32(frame, uint32(len(b)))
	binary.LittleEndian.PutUint32(frame[4:], c.def.PPID)
	binary.BigEndian.PutUint16(frame[8:], c.def.Stream)
	copy(frame[10:], b)
	c.send.Lock()
	defer c.send.Unlock()
	if _, err := c.conn.Write(frame); err != nil {
		return 0, err
	}
	return len(b), nil
}

// Read receives one user message.
func (c *SCTPConn) Read(b []byte) (int, error) {
	n, _, _, err := c.SCTPRead(b)
	return n, err
}

// Close closes the association.
func (c *SCTPConn) Close() error { return c.conn.Close() }

// LocalAddr returns the local address.
func (c *SCTPConn) LocalAddr() net.Addr { return c.conn.LocalAddr() }

// RemoteAddr returns the peer address.
func (c *SCTPConn) RemoteAddr() net.Addr { return c.conn.RemoteAddr() }

// SetDeadline sets the read and write deadlines.
func (c *SCTPConn) SetDeadline(t time.Time) error { return c.conn.SetDeadline(t) }

// SetReadDeadline sets the read deadline.
func (c *SCTPConn) SetReadDeadline(t time.Time) error { return c.conn.SetReadDeadline(t) }

// SetWriteDeadline sets the write deadline.
func (c *SCTPConn) SetWriteDeadline(t time.Time) error { return c.conn.SetWriteDeadline(t) }
