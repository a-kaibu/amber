// Hardware conformance probe: executes individual x86-64 instructions on
// real silicon and reports the result value plus the six status flags
// (CF, OF, AF, SF, ZF, PF) exactly as the hardware computes them.
//
// This is development-time conformance tooling (kohaku-conformance in the
// architecture document): it exists to validate that the Sail-derived
// bitvector semantics in src/isa_x86.rs match the actual instruction
// behavior.  It is never part of the verification pipeline itself.
//
// Input on stdin, one case per line:
//   <op> <width> <a-hex> <b-hex>
// where op is one of add sub and xor cmp test inc dec shr, width is 32 or
// 64, and the operands are hex without 0x.  For inc/dec/shr the second
// operand is the increment/decrement placeholder (ignored) or the shift
// count.  Output, one line per case:
//   <result-hex> <cf> <of> <af> <sf> <zf> <pf>
// with each flag 0 or 1.  cmp/test report the flags of the non-writing
// operation with the destination value as the "result" (unchanged a).

#include <cstdint>
#include <cstdio>
#include <cstring>
#include <iostream>
#include <sstream>
#include <string>

// rflags bit positions.
#define CF_BIT 0
#define PF_BIT 2
#define AF_BIT 4
#define ZF_BIT 6
#define SF_BIT 7
#define OF_BIT 11

struct Outcome {
    uint64_t result;
    uint64_t flags;
};

template <typename T>
static Outcome run_add(T a, T b) {
    T result;
    uint64_t flags;
    if (sizeof(T) == 4) {
        uint32_t r;
        __asm__ volatile(
            "movl %2, %%eax\n\t"
            "addl %3, %%eax\n\t"
            "pushfq\n\t"
            "popq %1\n\t"
            "movl %%eax, %0"
            : "=m"(r), "=r"(flags)
            : "r"((uint32_t)a), "r"((uint32_t)b)
            : "eax", "cc");
        result = r;
    } else {
        uint64_t r;
        __asm__ volatile(
            "movq %2, %%rax\n\t"
            "addq %3, %%rax\n\t"
            "pushfq\n\t"
            "popq %1\n\t"
            "movq %%rax, %0"
            : "=m"(r), "=r"(flags)
            : "r"((uint64_t)a), "r"((uint64_t)b)
            : "rax", "cc");
        result = r;
    }
    return {(uint64_t)result, flags};
}

template <typename T>
static Outcome run_sub(T a, T b, bool write) {
    T result;
    uint64_t flags;
    if (sizeof(T) == 4) {
        uint32_t r;
        __asm__ volatile(
            "movl %2, %%eax\n\t"
            "subl %3, %%eax\n\t"
            "pushfq\n\t"
            "popq %1\n\t"
            "movl %%eax, %0"
            : "=m"(r), "=r"(flags)
            : "r"((uint32_t)a), "r"((uint32_t)b)
            : "eax", "cc");
        result = r;
    } else {
        uint64_t r;
        __asm__ volatile(
            "movq %2, %%rax\n\t"
            "subq %3, %%rax\n\t"
            "pushfq\n\t"
            "popq %1\n\t"
            "movq %%rax, %0"
            : "=m"(r), "=r"(flags)
            : "r"((uint64_t)a), "r"((uint64_t)b)
            : "rax", "cc");
        result = r;
    }
    if (!write) {
        result = a;
    }
    return {(uint64_t)result, flags};
}

template <typename T>
static Outcome run_logic(T a, T b, const char* op, bool write) {
    T result;
    uint64_t flags;
    char insn[8];
    std::snprintf(insn, sizeof(insn), "%s", op);
    if (sizeof(T) == 4) {
        uint32_t r;
        if (std::strcmp(op, "and") == 0) {
            __asm__ volatile(
                "movl %2, %%eax\n\t"
                "andl %3, %%eax\n\t"
                "pushfq\n\t"
                "popq %1\n\t"
                "movl %%eax, %0"
                : "=m"(r), "=r"(flags)
                : "r"((uint32_t)a), "r"((uint32_t)b)
                : "eax", "cc");
        } else {
            __asm__ volatile(
                "movl %2, %%eax\n\t"
                "xorl %3, %%eax\n\t"
                "pushfq\n\t"
                "popq %1\n\t"
                "movl %%eax, %0"
                : "=m"(r), "=r"(flags)
                : "r"((uint32_t)a), "r"((uint32_t)b)
                : "eax", "cc");
        }
        result = r;
    } else {
        uint64_t r;
        if (std::strcmp(op, "and") == 0) {
            __asm__ volatile(
                "movq %2, %%rax\n\t"
                "andq %3, %%rax\n\t"
                "pushfq\n\t"
                "popq %1\n\t"
                "movq %%rax, %0"
                : "=m"(r), "=r"(flags)
                : "r"((uint64_t)a), "r"((uint64_t)b)
                : "rax", "cc");
        } else {
            __asm__ volatile(
                "movq %2, %%rax\n\t"
                "xorq %3, %%rax\n\t"
                "pushfq\n\t"
                "popq %1\n\t"
                "movq %%rax, %0"
                : "=m"(r), "=r"(flags)
                : "r"((uint64_t)a), "r"((uint64_t)b)
                : "rax", "cc");
        }
        result = r;
    }
    if (!write) {
        result = a;
    }
    return {(uint64_t)result, flags};
}

template <typename T>
static Outcome run_incdec(T a, bool inc) {
    T result;
    uint64_t flags;
    if (sizeof(T) == 4) {
        uint32_t r;
        if (inc) {
            __asm__ volatile(
                "movl %2, %%eax\n\t"
                "incl %%eax\n\t"
                "pushfq\n\t"
                "popq %1\n\t"
                "movl %%eax, %0"
                : "=m"(r), "=r"(flags)
                : "r"((uint32_t)a)
                : "eax", "cc");
        } else {
            __asm__ volatile(
                "movl %2, %%eax\n\t"
                "decl %%eax\n\t"
                "pushfq\n\t"
                "popq %1\n\t"
                "movl %%eax, %0"
                : "=m"(r), "=r"(flags)
                : "r"((uint32_t)a)
                : "eax", "cc");
        }
        result = r;
    } else {
        uint64_t r;
        if (inc) {
            __asm__ volatile(
                "movq %2, %%rax\n\t"
                "incq %%rax\n\t"
                "pushfq\n\t"
                "popq %1\n\t"
                "movq %%rax, %0"
                : "=m"(r), "=r"(flags)
                : "r"((uint64_t)a)
                : "rax", "cc");
        } else {
            __asm__ volatile(
                "movq %2, %%rax\n\t"
                "decq %%rax\n\t"
                "pushfq\n\t"
                "popq %1\n\t"
                "movq %%rax, %0"
                : "=m"(r), "=r"(flags)
                : "r"((uint64_t)a)
                : "rax", "cc");
        }
        result = r;
    }
    return {(uint64_t)result, flags};
}

// Condition-code evaluation: cmp a, b then SETcc.  The output "result" is
// the setcc byte (0 or 1) exactly as hardware computes the condition.
// Explicit per-case asm blocks: the mnemonic differs per condition and
// inline assembly cannot parameterize it.
template <typename T>
static Outcome run_cc(T a, T b, uint32_t cc) {
    uint32_t byte_out = 0;
    if (sizeof(T) == 4) {
        switch (cc) {
        case 0:
            __asm__ volatile(
                "movl %1, %%eax\n\t"
                "cmpl %2, %%eax\n\t"
                "seto %%al\n\t"
                "movzbl %%al, %%eax\n\t"
                "movl %%eax, %0"
                : "=m"(byte_out)
                : "r"((uint32_t)a), "r"((uint32_t)b)
                : "eax", "cc");
            break;
        case 1:
            __asm__ volatile(
                "movl %1, %%eax\n\t"
                "cmpl %2, %%eax\n\t"
                "setno %%al\n\t"
                "movzbl %%al, %%eax\n\t"
                "movl %%eax, %0"
                : "=m"(byte_out)
                : "r"((uint32_t)a), "r"((uint32_t)b)
                : "eax", "cc");
            break;
        case 2:
            __asm__ volatile(
                "movl %1, %%eax\n\t"
                "cmpl %2, %%eax\n\t"
                "setb %%al\n\t"
                "movzbl %%al, %%eax\n\t"
                "movl %%eax, %0"
                : "=m"(byte_out)
                : "r"((uint32_t)a), "r"((uint32_t)b)
                : "eax", "cc");
            break;
        case 3:
            __asm__ volatile(
                "movl %1, %%eax\n\t"
                "cmpl %2, %%eax\n\t"
                "setae %%al\n\t"
                "movzbl %%al, %%eax\n\t"
                "movl %%eax, %0"
                : "=m"(byte_out)
                : "r"((uint32_t)a), "r"((uint32_t)b)
                : "eax", "cc");
            break;
        case 4:
            __asm__ volatile(
                "movl %1, %%eax\n\t"
                "cmpl %2, %%eax\n\t"
                "sete %%al\n\t"
                "movzbl %%al, %%eax\n\t"
                "movl %%eax, %0"
                : "=m"(byte_out)
                : "r"((uint32_t)a), "r"((uint32_t)b)
                : "eax", "cc");
            break;
        case 5:
            __asm__ volatile(
                "movl %1, %%eax\n\t"
                "cmpl %2, %%eax\n\t"
                "setne %%al\n\t"
                "movzbl %%al, %%eax\n\t"
                "movl %%eax, %0"
                : "=m"(byte_out)
                : "r"((uint32_t)a), "r"((uint32_t)b)
                : "eax", "cc");
            break;
        case 6:
            __asm__ volatile(
                "movl %1, %%eax\n\t"
                "cmpl %2, %%eax\n\t"
                "setbe %%al\n\t"
                "movzbl %%al, %%eax\n\t"
                "movl %%eax, %0"
                : "=m"(byte_out)
                : "r"((uint32_t)a), "r"((uint32_t)b)
                : "eax", "cc");
            break;
        case 7:
            __asm__ volatile(
                "movl %1, %%eax\n\t"
                "cmpl %2, %%eax\n\t"
                "seta %%al\n\t"
                "movzbl %%al, %%eax\n\t"
                "movl %%eax, %0"
                : "=m"(byte_out)
                : "r"((uint32_t)a), "r"((uint32_t)b)
                : "eax", "cc");
            break;
        case 8:
            __asm__ volatile(
                "movl %1, %%eax\n\t"
                "cmpl %2, %%eax\n\t"
                "sets %%al\n\t"
                "movzbl %%al, %%eax\n\t"
                "movl %%eax, %0"
                : "=m"(byte_out)
                : "r"((uint32_t)a), "r"((uint32_t)b)
                : "eax", "cc");
            break;
        case 9:
            __asm__ volatile(
                "movl %1, %%eax\n\t"
                "cmpl %2, %%eax\n\t"
                "setns %%al\n\t"
                "movzbl %%al, %%eax\n\t"
                "movl %%eax, %0"
                : "=m"(byte_out)
                : "r"((uint32_t)a), "r"((uint32_t)b)
                : "eax", "cc");
            break;
        case 10:
            __asm__ volatile(
                "movl %1, %%eax\n\t"
                "cmpl %2, %%eax\n\t"
                "setp %%al\n\t"
                "movzbl %%al, %%eax\n\t"
                "movl %%eax, %0"
                : "=m"(byte_out)
                : "r"((uint32_t)a), "r"((uint32_t)b)
                : "eax", "cc");
            break;
        case 11:
            __asm__ volatile(
                "movl %1, %%eax\n\t"
                "cmpl %2, %%eax\n\t"
                "setnp %%al\n\t"
                "movzbl %%al, %%eax\n\t"
                "movl %%eax, %0"
                : "=m"(byte_out)
                : "r"((uint32_t)a), "r"((uint32_t)b)
                : "eax", "cc");
            break;
        case 12:
            __asm__ volatile(
                "movl %1, %%eax\n\t"
                "cmpl %2, %%eax\n\t"
                "setl %%al\n\t"
                "movzbl %%al, %%eax\n\t"
                "movl %%eax, %0"
                : "=m"(byte_out)
                : "r"((uint32_t)a), "r"((uint32_t)b)
                : "eax", "cc");
            break;
        case 13:
            __asm__ volatile(
                "movl %1, %%eax\n\t"
                "cmpl %2, %%eax\n\t"
                "setge %%al\n\t"
                "movzbl %%al, %%eax\n\t"
                "movl %%eax, %0"
                : "=m"(byte_out)
                : "r"((uint32_t)a), "r"((uint32_t)b)
                : "eax", "cc");
            break;
        case 14:
            __asm__ volatile(
                "movl %1, %%eax\n\t"
                "cmpl %2, %%eax\n\t"
                "setle %%al\n\t"
                "movzbl %%al, %%eax\n\t"
                "movl %%eax, %0"
                : "=m"(byte_out)
                : "r"((uint32_t)a), "r"((uint32_t)b)
                : "eax", "cc");
            break;
        case 15:
            __asm__ volatile(
                "movl %1, %%eax\n\t"
                "cmpl %2, %%eax\n\t"
                "setg %%al\n\t"
                "movzbl %%al, %%eax\n\t"
                "movl %%eax, %0"
                : "=m"(byte_out)
                : "r"((uint32_t)a), "r"((uint32_t)b)
                : "eax", "cc");
            break;
            default: break;
        }
    } else {
        switch (cc) {
        case 0:
            __asm__ volatile(
                "movq %1, %%rax\n\t"
                "cmpq %2, %%rax\n\t"
                "seto %%al\n\t"
                "movzbl %%al, %%eax\n\t"
                "movl %%eax, %0"
                : "=m"(byte_out)
                : "r"((uint64_t)a), "r"((uint64_t)b)
                : "rax", "cc");
            break;
        case 1:
            __asm__ volatile(
                "movq %1, %%rax\n\t"
                "cmpq %2, %%rax\n\t"
                "setno %%al\n\t"
                "movzbl %%al, %%eax\n\t"
                "movl %%eax, %0"
                : "=m"(byte_out)
                : "r"((uint64_t)a), "r"((uint64_t)b)
                : "rax", "cc");
            break;
        case 2:
            __asm__ volatile(
                "movq %1, %%rax\n\t"
                "cmpq %2, %%rax\n\t"
                "setb %%al\n\t"
                "movzbl %%al, %%eax\n\t"
                "movl %%eax, %0"
                : "=m"(byte_out)
                : "r"((uint64_t)a), "r"((uint64_t)b)
                : "rax", "cc");
            break;
        case 3:
            __asm__ volatile(
                "movq %1, %%rax\n\t"
                "cmpq %2, %%rax\n\t"
                "setae %%al\n\t"
                "movzbl %%al, %%eax\n\t"
                "movl %%eax, %0"
                : "=m"(byte_out)
                : "r"((uint64_t)a), "r"((uint64_t)b)
                : "rax", "cc");
            break;
        case 4:
            __asm__ volatile(
                "movq %1, %%rax\n\t"
                "cmpq %2, %%rax\n\t"
                "sete %%al\n\t"
                "movzbl %%al, %%eax\n\t"
                "movl %%eax, %0"
                : "=m"(byte_out)
                : "r"((uint64_t)a), "r"((uint64_t)b)
                : "rax", "cc");
            break;
        case 5:
            __asm__ volatile(
                "movq %1, %%rax\n\t"
                "cmpq %2, %%rax\n\t"
                "setne %%al\n\t"
                "movzbl %%al, %%eax\n\t"
                "movl %%eax, %0"
                : "=m"(byte_out)
                : "r"((uint64_t)a), "r"((uint64_t)b)
                : "rax", "cc");
            break;
        case 6:
            __asm__ volatile(
                "movq %1, %%rax\n\t"
                "cmpq %2, %%rax\n\t"
                "setbe %%al\n\t"
                "movzbl %%al, %%eax\n\t"
                "movl %%eax, %0"
                : "=m"(byte_out)
                : "r"((uint64_t)a), "r"((uint64_t)b)
                : "rax", "cc");
            break;
        case 7:
            __asm__ volatile(
                "movq %1, %%rax\n\t"
                "cmpq %2, %%rax\n\t"
                "seta %%al\n\t"
                "movzbl %%al, %%eax\n\t"
                "movl %%eax, %0"
                : "=m"(byte_out)
                : "r"((uint64_t)a), "r"((uint64_t)b)
                : "rax", "cc");
            break;
        case 8:
            __asm__ volatile(
                "movq %1, %%rax\n\t"
                "cmpq %2, %%rax\n\t"
                "sets %%al\n\t"
                "movzbl %%al, %%eax\n\t"
                "movl %%eax, %0"
                : "=m"(byte_out)
                : "r"((uint64_t)a), "r"((uint64_t)b)
                : "rax", "cc");
            break;
        case 9:
            __asm__ volatile(
                "movq %1, %%rax\n\t"
                "cmpq %2, %%rax\n\t"
                "setns %%al\n\t"
                "movzbl %%al, %%eax\n\t"
                "movl %%eax, %0"
                : "=m"(byte_out)
                : "r"((uint64_t)a), "r"((uint64_t)b)
                : "rax", "cc");
            break;
        case 10:
            __asm__ volatile(
                "movq %1, %%rax\n\t"
                "cmpq %2, %%rax\n\t"
                "setp %%al\n\t"
                "movzbl %%al, %%eax\n\t"
                "movl %%eax, %0"
                : "=m"(byte_out)
                : "r"((uint64_t)a), "r"((uint64_t)b)
                : "rax", "cc");
            break;
        case 11:
            __asm__ volatile(
                "movq %1, %%rax\n\t"
                "cmpq %2, %%rax\n\t"
                "setnp %%al\n\t"
                "movzbl %%al, %%eax\n\t"
                "movl %%eax, %0"
                : "=m"(byte_out)
                : "r"((uint64_t)a), "r"((uint64_t)b)
                : "rax", "cc");
            break;
        case 12:
            __asm__ volatile(
                "movq %1, %%rax\n\t"
                "cmpq %2, %%rax\n\t"
                "setl %%al\n\t"
                "movzbl %%al, %%eax\n\t"
                "movl %%eax, %0"
                : "=m"(byte_out)
                : "r"((uint64_t)a), "r"((uint64_t)b)
                : "rax", "cc");
            break;
        case 13:
            __asm__ volatile(
                "movq %1, %%rax\n\t"
                "cmpq %2, %%rax\n\t"
                "setge %%al\n\t"
                "movzbl %%al, %%eax\n\t"
                "movl %%eax, %0"
                : "=m"(byte_out)
                : "r"((uint64_t)a), "r"((uint64_t)b)
                : "rax", "cc");
            break;
        case 14:
            __asm__ volatile(
                "movq %1, %%rax\n\t"
                "cmpq %2, %%rax\n\t"
                "setle %%al\n\t"
                "movzbl %%al, %%eax\n\t"
                "movl %%eax, %0"
                : "=m"(byte_out)
                : "r"((uint64_t)a), "r"((uint64_t)b)
                : "rax", "cc");
            break;
        case 15:
            __asm__ volatile(
                "movq %1, %%rax\n\t"
                "cmpq %2, %%rax\n\t"
                "setg %%al\n\t"
                "movzbl %%al, %%eax\n\t"
                "movl %%eax, %0"
                : "=m"(byte_out)
                : "r"((uint64_t)a), "r"((uint64_t)b)
                : "rax", "cc");
            break;
            default: break;
        }
    }
    return {(uint64_t)byte_out, 0};
}

template <typename T>
static Outcome run_shr(T a, uint32_t count) {
    T result;
    uint64_t flags;
    if (sizeof(T) == 4) {
        uint32_t r;
        __asm__ volatile(
            "movl %2, %%eax\n\t"
            "movl %3, %%ecx\n\t"
            "shrl %%cl, %%eax\n\t"
            "pushfq\n\t"
            "popq %1\n\t"
            "movl %%eax, %0"
            : "=m"(r), "=r"(flags)
            : "r"((uint32_t)a), "r"(count)
            : "eax", "ecx", "cc");
        result = r;
    } else {
        uint64_t r;
        __asm__ volatile(
            "movq %2, %%rax\n\t"
            "movl %3, %%ecx\n\t"
            "shrq %%cl, %%rax\n\t"
            "pushfq\n\t"
            "popq %1\n\t"
            "movq %%rax, %0"
            : "=m"(r), "=r"(flags)
            : "r"((uint64_t)a), "r"(count)
            : "rax", "rcx", "cc");
        result = r;
    }
    return {(uint64_t)result, flags};
}

// Memory access forms.  All take operands through the uniform line
// format with op-specific meanings documented per case.

// movzx loads: write byte `a` to memory, movzx into 32/64-bit register,
// report the register.  Distinguishes zero-extension from sign extension
// when the byte's high bit is set.
static Outcome run_movzx(uint64_t byte_val, int width) {
    static unsigned char mem[8] = {0};
    mem[0] = (unsigned char)byte_val;
    uint64_t result = 0;
    uint64_t flags = 0;
    if (width == 32) {
        uint32_t r = 0;
        __asm__ volatile(
            "movzbl %1, %%eax\n\t"
            "movl %%eax, %0"
            : "=m"(r)
            : "m"(mem[0])
            : "eax");
        result = r;
    } else {
        uint64_t r = 0;
        __asm__ volatile(
            "movzbl %1, %%eax\n\t"
            "movq %%rax, %0"
            : "=m"(r)
            : "m"(mem[0])
            : "rax");
        result = r;
    }
    return {result, flags};
}

// Store `a` as a 64-bit little-endian value and report the memory bytes
// lowest-address first, packed into the result as byte0 | byte1<<8 | ...
// (i.e. the same value back - the interesting output is via `stldchk`).
static Outcome run_store8x8(uint64_t val) {
    static unsigned char mem[8] = {0};
    uint64_t flags = 0;
    __asm__ volatile(
        "movq %1, %%rax\n\t"
        "movq %%rax, %0"
        : "=m"(*(uint64_t*)mem)
        : "r"(val)
        : "rax");
    uint64_t packed = 0;
    for (int i = 0; i < 8; i++) {
        packed |= (uint64_t)mem[i] << (8 * i);
    }
    return {packed, flags};
}

// Partial register writes: load `a` (old) into rax, then write the low
// byte (`wr8`: mov al) or low 32 bits (`wr32`: mov eax) from `b`, report
// the full 64-bit register.
static Outcome run_wr8(uint64_t old, uint64_t byte_val) {
    uint64_t result = 0;
    __asm__ volatile(
        "movq %1, %%rax\n\t"
        "movb %2, %%al\n\t"
        "movq %%rax, %0"
        : "=m"(result)
        : "r"(old), "r"((unsigned char)byte_val)
        : "rax");
    return {result, 0};
}

static Outcome run_wr32(uint64_t old, uint64_t val32) {
    uint64_t result = 0;
    __asm__ volatile(
        "movq %1, %%rax\n\t"
        "movl %2, %%eax\n\t"
        "movq %%rax, %0"
        : "=m"(result)
        : "r"(old), "r"((uint32_t)val32)
        : "rax");
    return {result, 0};
}

// cmovw: the width-32 cmovcc with the destination preloaded at FULL
// width.  IA-32e mode zeroes the upper half of the destination even when
// the condition is false (SDM: `ELSE DEST[63:32] := 0`), which the
// width-masked cmov cases cannot observe - their 32-bit preload already
// zeroed the upper half.  Here the preload carries junk-capable upper
// bits and the readback is the full 64-bit register.
static Outcome run_cmovw(uint64_t a, uint64_t b, uint32_t cc) {
    uint64_t result = 0;
    switch (cc) {
    case 0:
        __asm__ volatile(
            "movq %1, %%rax\n\t"
            "movl %2, %%edx\n\t"
            "cmpl %2, %%eax\n\t"
            "cmovol %%edx, %%eax\n\t"
            "movq %%rax, %0"
            : "=m"(result)
            : "r"(a), "r"((uint32_t)b)
            : "rax", "edx", "cc");
        break;
    case 1:
        __asm__ volatile(
            "movq %1, %%rax\n\t"
            "movl %2, %%edx\n\t"
            "cmpl %2, %%eax\n\t"
            "cmovnol %%edx, %%eax\n\t"
            "movq %%rax, %0"
            : "=m"(result)
            : "r"(a), "r"((uint32_t)b)
            : "rax", "edx", "cc");
        break;
    case 2:
        __asm__ volatile(
            "movq %1, %%rax\n\t"
            "movl %2, %%edx\n\t"
            "cmpl %2, %%eax\n\t"
            "cmovbl %%edx, %%eax\n\t"
            "movq %%rax, %0"
            : "=m"(result)
            : "r"(a), "r"((uint32_t)b)
            : "rax", "edx", "cc");
        break;
    case 3:
        __asm__ volatile(
            "movq %1, %%rax\n\t"
            "movl %2, %%edx\n\t"
            "cmpl %2, %%eax\n\t"
            "cmovael %%edx, %%eax\n\t"
            "movq %%rax, %0"
            : "=m"(result)
            : "r"(a), "r"((uint32_t)b)
            : "rax", "edx", "cc");
        break;
    case 4:
        __asm__ volatile(
            "movq %1, %%rax\n\t"
            "movl %2, %%edx\n\t"
            "cmpl %2, %%eax\n\t"
            "cmovel %%edx, %%eax\n\t"
            "movq %%rax, %0"
            : "=m"(result)
            : "r"(a), "r"((uint32_t)b)
            : "rax", "edx", "cc");
        break;
    case 5:
        __asm__ volatile(
            "movq %1, %%rax\n\t"
            "movl %2, %%edx\n\t"
            "cmpl %2, %%eax\n\t"
            "cmovnel %%edx, %%eax\n\t"
            "movq %%rax, %0"
            : "=m"(result)
            : "r"(a), "r"((uint32_t)b)
            : "rax", "edx", "cc");
        break;
    case 6:
        __asm__ volatile(
            "movq %1, %%rax\n\t"
            "movl %2, %%edx\n\t"
            "cmpl %2, %%eax\n\t"
            "cmovbel %%edx, %%eax\n\t"
            "movq %%rax, %0"
            : "=m"(result)
            : "r"(a), "r"((uint32_t)b)
            : "rax", "edx", "cc");
        break;
    case 7:
        __asm__ volatile(
            "movq %1, %%rax\n\t"
            "movl %2, %%edx\n\t"
            "cmpl %2, %%eax\n\t"
            "cmoval %%edx, %%eax\n\t"
            "movq %%rax, %0"
            : "=m"(result)
            : "r"(a), "r"((uint32_t)b)
            : "rax", "edx", "cc");
        break;
    case 8:
        __asm__ volatile(
            "movq %1, %%rax\n\t"
            "movl %2, %%edx\n\t"
            "cmpl %2, %%eax\n\t"
            "cmovsl %%edx, %%eax\n\t"
            "movq %%rax, %0"
            : "=m"(result)
            : "r"(a), "r"((uint32_t)b)
            : "rax", "edx", "cc");
        break;
    case 9:
        __asm__ volatile(
            "movq %1, %%rax\n\t"
            "movl %2, %%edx\n\t"
            "cmpl %2, %%eax\n\t"
            "cmovnsl %%edx, %%eax\n\t"
            "movq %%rax, %0"
            : "=m"(result)
            : "r"(a), "r"((uint32_t)b)
            : "rax", "edx", "cc");
        break;
    case 10:
        __asm__ volatile(
            "movq %1, %%rax\n\t"
            "movl %2, %%edx\n\t"
            "cmpl %2, %%eax\n\t"
            "cmovpl %%edx, %%eax\n\t"
            "movq %%rax, %0"
            : "=m"(result)
            : "r"(a), "r"((uint32_t)b)
            : "rax", "edx", "cc");
        break;
    case 11:
        __asm__ volatile(
            "movq %1, %%rax\n\t"
            "movl %2, %%edx\n\t"
            "cmpl %2, %%eax\n\t"
            "cmovnpl %%edx, %%eax\n\t"
            "movq %%rax, %0"
            : "=m"(result)
            : "r"(a), "r"((uint32_t)b)
            : "rax", "edx", "cc");
        break;
    case 12:
        __asm__ volatile(
            "movq %1, %%rax\n\t"
            "movl %2, %%edx\n\t"
            "cmpl %2, %%eax\n\t"
            "cmovll %%edx, %%eax\n\t"
            "movq %%rax, %0"
            : "=m"(result)
            : "r"(a), "r"((uint32_t)b)
            : "rax", "edx", "cc");
        break;
    case 13:
        __asm__ volatile(
            "movq %1, %%rax\n\t"
            "movl %2, %%edx\n\t"
            "cmpl %2, %%eax\n\t"
            "cmovgel %%edx, %%eax\n\t"
            "movq %%rax, %0"
            : "=m"(result)
            : "r"(a), "r"((uint32_t)b)
            : "rax", "edx", "cc");
        break;
    case 14:
        __asm__ volatile(
            "movq %1, %%rax\n\t"
            "movl %2, %%edx\n\t"
            "cmpl %2, %%eax\n\t"
            "cmovlel %%edx, %%eax\n\t"
            "movq %%rax, %0"
            : "=m"(result)
            : "r"(a), "r"((uint32_t)b)
            : "rax", "edx", "cc");
        break;
    case 15:
        __asm__ volatile(
            "movq %1, %%rax\n\t"
            "movl %2, %%edx\n\t"
            "cmpl %2, %%eax\n\t"
            "cmovgl %%edx, %%eax\n\t"
            "movq %%rax, %0"
            : "=m"(result)
            : "r"(a), "r"((uint32_t)b)
            : "rax", "edx", "cc");
        break;
    default:
        std::fprintf(stderr, "bad cmovw cc %u\n", cc);
        std::exit(1);
    }
    return {result, 0};
}

// cmovcc: load dst into the register, cmp operands, cmovcc src in.
// Line format: cmovN <width> <a> <b> - compares a,b with dst/src drawn
// from fixed patterns derived from the inputs so the mux both ways is
// exercised: dst = a, src = b means the result is b when the condition
// holds and a otherwise - a pure function of the comparison.
template <typename T>
static Outcome run_cmov(T a, T b, uint32_t cc) {
    uint64_t result = 0;
    if (sizeof(T) == 4) {
        switch (cc) {
        case 0:
            __asm__ volatile(
                "movl %1, %%eax\n\t"
                "movl %2, %%edx\n\t"
                "cmpl %2, %%eax\n\t"
                "cmovol %%edx, %%eax\n\t"
                "movl %%eax, %0"
                : "=m"(result)
                : "r"((uint32_t)a), "r"((uint32_t)b)
                : "eax", "edx", "cc");
            break;
        case 1:
            __asm__ volatile(
                "movl %1, %%eax\n\t"
                "movl %2, %%edx\n\t"
                "cmpl %2, %%eax\n\t"
                "cmovnol %%edx, %%eax\n\t"
                "movl %%eax, %0"
                : "=m"(result)
                : "r"((uint32_t)a), "r"((uint32_t)b)
                : "eax", "edx", "cc");
            break;
        case 2:
            __asm__ volatile(
                "movl %1, %%eax\n\t"
                "movl %2, %%edx\n\t"
                "cmpl %2, %%eax\n\t"
                "cmovbl %%edx, %%eax\n\t"
                "movl %%eax, %0"
                : "=m"(result)
                : "r"((uint32_t)a), "r"((uint32_t)b)
                : "eax", "edx", "cc");
            break;
        case 3:
            __asm__ volatile(
                "movl %1, %%eax\n\t"
                "movl %2, %%edx\n\t"
                "cmpl %2, %%eax\n\t"
                "cmovael %%edx, %%eax\n\t"
                "movl %%eax, %0"
                : "=m"(result)
                : "r"((uint32_t)a), "r"((uint32_t)b)
                : "eax", "edx", "cc");
            break;
        case 4:
            __asm__ volatile(
                "movl %1, %%eax\n\t"
                "movl %2, %%edx\n\t"
                "cmpl %2, %%eax\n\t"
                "cmovel %%edx, %%eax\n\t"
                "movl %%eax, %0"
                : "=m"(result)
                : "r"((uint32_t)a), "r"((uint32_t)b)
                : "eax", "edx", "cc");
            break;
        case 5:
            __asm__ volatile(
                "movl %1, %%eax\n\t"
                "movl %2, %%edx\n\t"
                "cmpl %2, %%eax\n\t"
                "cmovnel %%edx, %%eax\n\t"
                "movl %%eax, %0"
                : "=m"(result)
                : "r"((uint32_t)a), "r"((uint32_t)b)
                : "eax", "edx", "cc");
            break;
        case 6:
            __asm__ volatile(
                "movl %1, %%eax\n\t"
                "movl %2, %%edx\n\t"
                "cmpl %2, %%eax\n\t"
                "cmovbel %%edx, %%eax\n\t"
                "movl %%eax, %0"
                : "=m"(result)
                : "r"((uint32_t)a), "r"((uint32_t)b)
                : "eax", "edx", "cc");
            break;
        case 7:
            __asm__ volatile(
                "movl %1, %%eax\n\t"
                "movl %2, %%edx\n\t"
                "cmpl %2, %%eax\n\t"
                "cmoval %%edx, %%eax\n\t"
                "movl %%eax, %0"
                : "=m"(result)
                : "r"((uint32_t)a), "r"((uint32_t)b)
                : "eax", "edx", "cc");
            break;
        case 8:
            __asm__ volatile(
                "movl %1, %%eax\n\t"
                "movl %2, %%edx\n\t"
                "cmpl %2, %%eax\n\t"
                "cmovsl %%edx, %%eax\n\t"
                "movl %%eax, %0"
                : "=m"(result)
                : "r"((uint32_t)a), "r"((uint32_t)b)
                : "eax", "edx", "cc");
            break;
        case 9:
            __asm__ volatile(
                "movl %1, %%eax\n\t"
                "movl %2, %%edx\n\t"
                "cmpl %2, %%eax\n\t"
                "cmovnsl %%edx, %%eax\n\t"
                "movl %%eax, %0"
                : "=m"(result)
                : "r"((uint32_t)a), "r"((uint32_t)b)
                : "eax", "edx", "cc");
            break;
        case 10:
            __asm__ volatile(
                "movl %1, %%eax\n\t"
                "movl %2, %%edx\n\t"
                "cmpl %2, %%eax\n\t"
                "cmovpl %%edx, %%eax\n\t"
                "movl %%eax, %0"
                : "=m"(result)
                : "r"((uint32_t)a), "r"((uint32_t)b)
                : "eax", "edx", "cc");
            break;
        case 11:
            __asm__ volatile(
                "movl %1, %%eax\n\t"
                "movl %2, %%edx\n\t"
                "cmpl %2, %%eax\n\t"
                "cmovnpl %%edx, %%eax\n\t"
                "movl %%eax, %0"
                : "=m"(result)
                : "r"((uint32_t)a), "r"((uint32_t)b)
                : "eax", "edx", "cc");
            break;
        case 12:
            __asm__ volatile(
                "movl %1, %%eax\n\t"
                "movl %2, %%edx\n\t"
                "cmpl %2, %%eax\n\t"
                "cmovll %%edx, %%eax\n\t"
                "movl %%eax, %0"
                : "=m"(result)
                : "r"((uint32_t)a), "r"((uint32_t)b)
                : "eax", "edx", "cc");
            break;
        case 13:
            __asm__ volatile(
                "movl %1, %%eax\n\t"
                "movl %2, %%edx\n\t"
                "cmpl %2, %%eax\n\t"
                "cmovgel %%edx, %%eax\n\t"
                "movl %%eax, %0"
                : "=m"(result)
                : "r"((uint32_t)a), "r"((uint32_t)b)
                : "eax", "edx", "cc");
            break;
        case 14:
            __asm__ volatile(
                "movl %1, %%eax\n\t"
                "movl %2, %%edx\n\t"
                "cmpl %2, %%eax\n\t"
                "cmovlel %%edx, %%eax\n\t"
                "movl %%eax, %0"
                : "=m"(result)
                : "r"((uint32_t)a), "r"((uint32_t)b)
                : "eax", "edx", "cc");
            break;
        case 15:
            __asm__ volatile(
                "movl %1, %%eax\n\t"
                "movl %2, %%edx\n\t"
                "cmpl %2, %%eax\n\t"
                "cmovgl %%edx, %%eax\n\t"
                "movl %%eax, %0"
                : "=m"(result)
                : "r"((uint32_t)a), "r"((uint32_t)b)
                : "eax", "edx", "cc");
            break;
        default: break;
        }
    } else {
        switch (cc) {
        case 0:
            __asm__ volatile(
                "movq %1, %%rax\n\t"
                "movq %2, %%rdx\n\t"
                "cmpq %2, %%rax\n\t"
                "cmovoq %%rdx, %%rax\n\t"
                "movq %%rax, %0"
                : "=m"(result)
                : "r"((uint64_t)a), "r"((uint64_t)b)
                : "rax", "rdx", "cc");
            break;
        case 1:
            __asm__ volatile(
                "movq %1, %%rax\n\t"
                "movq %2, %%rdx\n\t"
                "cmpq %2, %%rax\n\t"
                "cmovnoq %%rdx, %%rax\n\t"
                "movq %%rax, %0"
                : "=m"(result)
                : "r"((uint64_t)a), "r"((uint64_t)b)
                : "rax", "rdx", "cc");
            break;
        case 2:
            __asm__ volatile(
                "movq %1, %%rax\n\t"
                "movq %2, %%rdx\n\t"
                "cmpq %2, %%rax\n\t"
                "cmovbq %%rdx, %%rax\n\t"
                "movq %%rax, %0"
                : "=m"(result)
                : "r"((uint64_t)a), "r"((uint64_t)b)
                : "rax", "rdx", "cc");
            break;
        case 3:
            __asm__ volatile(
                "movq %1, %%rax\n\t"
                "movq %2, %%rdx\n\t"
                "cmpq %2, %%rax\n\t"
                "cmovaeq %%rdx, %%rax\n\t"
                "movq %%rax, %0"
                : "=m"(result)
                : "r"((uint64_t)a), "r"((uint64_t)b)
                : "rax", "rdx", "cc");
            break;
        case 4:
            __asm__ volatile(
                "movq %1, %%rax\n\t"
                "movq %2, %%rdx\n\t"
                "cmpq %2, %%rax\n\t"
                "cmoveq %%rdx, %%rax\n\t"
                "movq %%rax, %0"
                : "=m"(result)
                : "r"((uint64_t)a), "r"((uint64_t)b)
                : "rax", "rdx", "cc");
            break;
        case 5:
            __asm__ volatile(
                "movq %1, %%rax\n\t"
                "movq %2, %%rdx\n\t"
                "cmpq %2, %%rax\n\t"
                "cmovneq %%rdx, %%rax\n\t"
                "movq %%rax, %0"
                : "=m"(result)
                : "r"((uint64_t)a), "r"((uint64_t)b)
                : "rax", "rdx", "cc");
            break;
        case 6:
            __asm__ volatile(
                "movq %1, %%rax\n\t"
                "movq %2, %%rdx\n\t"
                "cmpq %2, %%rax\n\t"
                "cmovbeq %%rdx, %%rax\n\t"
                "movq %%rax, %0"
                : "=m"(result)
                : "r"((uint64_t)a), "r"((uint64_t)b)
                : "rax", "rdx", "cc");
            break;
        case 7:
            __asm__ volatile(
                "movq %1, %%rax\n\t"
                "movq %2, %%rdx\n\t"
                "cmpq %2, %%rax\n\t"
                "cmovaq %%rdx, %%rax\n\t"
                "movq %%rax, %0"
                : "=m"(result)
                : "r"((uint64_t)a), "r"((uint64_t)b)
                : "rax", "rdx", "cc");
            break;
        case 8:
            __asm__ volatile(
                "movq %1, %%rax\n\t"
                "movq %2, %%rdx\n\t"
                "cmpq %2, %%rax\n\t"
                "cmovsq %%rdx, %%rax\n\t"
                "movq %%rax, %0"
                : "=m"(result)
                : "r"((uint64_t)a), "r"((uint64_t)b)
                : "rax", "rdx", "cc");
            break;
        case 9:
            __asm__ volatile(
                "movq %1, %%rax\n\t"
                "movq %2, %%rdx\n\t"
                "cmpq %2, %%rax\n\t"
                "cmovnsq %%rdx, %%rax\n\t"
                "movq %%rax, %0"
                : "=m"(result)
                : "r"((uint64_t)a), "r"((uint64_t)b)
                : "rax", "rdx", "cc");
            break;
        case 10:
            __asm__ volatile(
                "movq %1, %%rax\n\t"
                "movq %2, %%rdx\n\t"
                "cmpq %2, %%rax\n\t"
                "cmovpq %%rdx, %%rax\n\t"
                "movq %%rax, %0"
                : "=m"(result)
                : "r"((uint64_t)a), "r"((uint64_t)b)
                : "rax", "rdx", "cc");
            break;
        case 11:
            __asm__ volatile(
                "movq %1, %%rax\n\t"
                "movq %2, %%rdx\n\t"
                "cmpq %2, %%rax\n\t"
                "cmovnpq %%rdx, %%rax\n\t"
                "movq %%rax, %0"
                : "=m"(result)
                : "r"((uint64_t)a), "r"((uint64_t)b)
                : "rax", "rdx", "cc");
            break;
        case 12:
            __asm__ volatile(
                "movq %1, %%rax\n\t"
                "movq %2, %%rdx\n\t"
                "cmpq %2, %%rax\n\t"
                "cmovlq %%rdx, %%rax\n\t"
                "movq %%rax, %0"
                : "=m"(result)
                : "r"((uint64_t)a), "r"((uint64_t)b)
                : "rax", "rdx", "cc");
            break;
        case 13:
            __asm__ volatile(
                "movq %1, %%rax\n\t"
                "movq %2, %%rdx\n\t"
                "cmpq %2, %%rax\n\t"
                "cmovgeq %%rdx, %%rax\n\t"
                "movq %%rax, %0"
                : "=m"(result)
                : "r"((uint64_t)a), "r"((uint64_t)b)
                : "rax", "rdx", "cc");
            break;
        case 14:
            __asm__ volatile(
                "movq %1, %%rax\n\t"
                "movq %2, %%rdx\n\t"
                "cmpq %2, %%rax\n\t"
                "cmovleq %%rdx, %%rax\n\t"
                "movq %%rax, %0"
                : "=m"(result)
                : "r"((uint64_t)a), "r"((uint64_t)b)
                : "rax", "rdx", "cc");
            break;
        case 15:
            __asm__ volatile(
                "movq %1, %%rax\n\t"
                "movq %2, %%rdx\n\t"
                "cmpq %2, %%rax\n\t"
                "cmovgq %%rdx, %%rax\n\t"
                "movq %%rax, %0"
                : "=m"(result)
                : "r"((uint64_t)a), "r"((uint64_t)b)
                : "rax", "rdx", "cc");
            break;
        default: break;
        }
    }
    return {result, 0};
}

// Stack ordering: push stores at the DECREMENTED rsp, pop loads before
// incrementing.  Balanced push/pop pairs are safe inside the probe frame.
// result packs the readback at the new rsp; if the pop roundtrip differs
// the result is poisoned so the comparison fails loudly.
static Outcome run_pushpop(uint64_t val) {
    uint64_t at_new_rsp = 0;
    uint64_t roundtrip = 0;
    __asm__ volatile(
        "movq %2, %%rdx\n\t"
        "push %%rdx\n\t"
        "movq (%%rsp), %%rax\n\t"
        "pop %%rcx\n\t"
        "movq %%rax, %0\n\t"
        "movq %%rcx, %1"
        : "=m"(at_new_rsp), "=m"(roundtrip)
        : "r"(val)
        : "rax", "rcx", "rdx");
    uint64_t result = at_new_rsp;
    if (roundtrip != at_new_rsp) {
        result = 0xDEADDEADDEADDEADULL;
    }
    return {result, 0};
}

static void print_flags(uint64_t flags) {
    std::printf(" %d %d %d %d %d %d",
        (int)((flags >> CF_BIT) & 1),
        (int)((flags >> OF_BIT) & 1),
        (int)((flags >> AF_BIT) & 1),
        (int)((flags >> SF_BIT) & 1),
        (int)((flags >> ZF_BIT) & 1),
        (int)((flags >> PF_BIT) & 1));
}

int main() {
    std::string line;
    while (std::getline(std::cin, line)) {
        if (line.empty()) {
            continue;
        }
        std::istringstream in(line);
        std::string op;
        uint32_t width;
        uint64_t a, b;
        in >> op >> width >> std::hex >> a >> b;
        Outcome out{0, 0};
        if (width == 32) {
            uint32_t a32 = (uint32_t)a, b32 = (uint32_t)b;
            if (op == "add") out = run_add<uint32_t>(a32, b32);
            else if (op == "sub") out = run_sub<uint32_t>(a32, b32, true);
            else if (op == "cmp") out = run_sub<uint32_t>(a32, b32, false);
            else if (op == "and") out = run_logic<uint32_t>(a32, b32, "and", true);
            else if (op == "xor") out = run_logic<uint32_t>(a32, b32, "xor", true);
            else if (op == "test") out = run_logic<uint32_t>(a32, b32, "and", false);
            else if (op == "inc") out = run_incdec<uint32_t>(a32, true);
            else if (op == "dec") out = run_incdec<uint32_t>(a32, false);
            else if (op == "shr") out = run_shr<uint32_t>(a32, (uint32_t)b);
            else if (op.rfind("cc", 0) == 0) out = run_cc<uint32_t>(a32, b32, (uint32_t)std::stoul(op.substr(2)));
            else if (op == "movzx") out = run_movzx(a, 32);
            else if (op.rfind("cmov", 0) == 0) out = run_cmov<uint32_t>(a32, b32, (uint32_t)std::stoul(op.substr(4)));
            else { std::fprintf(stderr, "unknown op %s\n", op.c_str()); return 1; }
        } else if (width == 64) {
            if (op == "add") out = run_add<uint64_t>(a, b);
            else if (op == "sub") out = run_sub<uint64_t>(a, b, true);
            else if (op == "cmp") out = run_sub<uint64_t>(a, b, false);
            else if (op == "and") out = run_logic<uint64_t>(a, b, "and", true);
            else if (op == "xor") out = run_logic<uint64_t>(a, b, "xor", true);
            else if (op == "test") out = run_logic<uint64_t>(a, b, "and", false);
            else if (op == "inc") out = run_incdec<uint64_t>(a, true);
            else if (op == "dec") out = run_incdec<uint64_t>(a, false);
            else if (op == "shr") out = run_shr<uint64_t>(a, (uint32_t)b);
            else if (op.rfind("cc", 0) == 0) out = run_cc<uint64_t>(a, b, (uint32_t)std::stoul(op.substr(2)));
            else if (op == "movzx") out = run_movzx(a, 64);
            else if (op.rfind("cmovw", 0) == 0) out = run_cmovw(a, b, (uint32_t)std::stoul(op.substr(5)));
            else if (op.rfind("cmov", 0) == 0) out = run_cmov<uint64_t>(a, b, (uint32_t)std::stoul(op.substr(4)));
            else if (op == "store8") out = run_store8x8(a);
            else if (op == "wr8") out = run_wr8(a, b);
            else if (op == "wr32") out = run_wr32(a, b);
            else if (op == "pushpop") out = run_pushpop(a);
            else { std::fprintf(stderr, "unknown op %s\n", op.c_str()); return 1; }
        } else {
            std::fprintf(stderr, "unsupported width %u\n", width);
            return 1;
        }
        std::printf("%llx", (unsigned long long)out.result);
        print_flags(out.flags);
        std::printf("\n");
    }
    return 0;
}
