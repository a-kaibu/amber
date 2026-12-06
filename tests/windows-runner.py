"""Minimal native-hardware probe for custom x86-64 entries on Windows.

Executes entry bytes through a callee-save thunk (Windows x64 ABI adapts
rcx/rdx/r8/r9 into the SysV-style custom entry ABI rdi/rsi/rdx) so the real
hardware behavior can be compared against the verified machine model.
"""
import ctypes
import ctypes.wintypes
import json
import sys

kernel32 = ctypes.windll.kernel32
kernel32.VirtualAlloc.restype = ctypes.c_void_p
kernel32.VirtualAlloc.argtypes = [ctypes.c_void_p, ctypes.c_size_t, ctypes.c_ulong, ctypes.c_ulong]
MEM_COMMIT = 0x1000
MEM_RESERVE = 0x2000
PAGE_EXECUTE_READWRITE = 0x40


def alloc(size):
    ptr = kernel32.VirtualAlloc(None, size, MEM_COMMIT | MEM_RESERVE, PAGE_EXECUTE_READWRITE)
    assert ptr, "VirtualAlloc failed"
    return ptr


THUNK = bytes([
    0x53,                          # push rbx
    0x57,                          # push rdi
    0x56,                          # push rsi
    0x41, 0x54,                    # push r12
    0x41, 0x55,                    # push r13
    0x41, 0x56,                    # push r14
    0x41, 0x57,                    # push r15
    0x48, 0x89, 0xC8,              # mov rax, rcx
    0x48, 0x89, 0xD7,              # mov rdi, rdx
    0x4C, 0x89, 0xC6,              # mov rsi, r8
    0x4C, 0x89, 0xCA,              # mov rdx, r9
    0xFF, 0xD0,                    # call rax
    0x41, 0x5F,                    # pop r15
    0x41, 0x5E,                    # pop r14
    0x41, 0x5D,                    # pop r13
    0x41, 0x5C,                    # pop r12
    0x5E,                          # pop rsi
    0x5F,                          # pop rdi
    0x5B,                          # pop rbx
    0xC3,                          # ret
])


def execute(code, entry, data, prior, length):
    arena = alloc(65536 + len(code))
    ctypes.memmove(arena, THUNK, len(THUNK))
    ctypes.memmove(arena + 4096, code, len(code))
    dst = alloc(4096)
    src = alloc(4096)
    ctypes.memmove(dst, bytes(prior) + bytes(64 - len(prior)), 64)
    ctypes.memmove(src, bytes(data), len(data))
    fn = ctypes.CFUNCTYPE(None, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint64)(
        arena)
    fn(arena + 4096 + entry, dst, src, length)
    out = list(ctypes.string_at(dst, 64))
    return out


def main():
    elf = open(sys.argv[1], "rb").read()
    layout = json.load(open(sys.argv[1] + ".layout.json"))
    entry, size = layout["entries"][sys.argv[2]]
    code = elf[entry:entry + size]
    data = [int(x, 0) for x in sys.argv[3].split(",")] if sys.argv[3] else []
    prior = [int(x, 0) for x in sys.argv[4].split(",")] if len(sys.argv) > 4 and sys.argv[4] else []
    out = execute(code, 0, data, prior, len(data))
    print("output:", out[:8], "...")


if __name__ == "__main__":
    main()
