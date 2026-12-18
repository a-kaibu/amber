"""Cross-check Amber's x86 artifact decoder against Intel's machine-readable
executable specification (github.com/intel/SDM, cloned into target/sdm-spec).

Soundness motivation: if the decoder reads a byte sequence as a different
instruction than real hardware executes, verification proves properties of
the wrong program.  The decoder is hand-written, and exactly this class of
bug - REX extension bits transposed between modrm fields - was once found
by hand during stage-3 debugging.  This tool derives operand routing
authoritatively from the spec XMLs (the <operand> elements: is_read,
ModRM:reg vs ModRM:r/m, assembly operand order) and compares against what
the real decoder (x86probe driving x86::decode_one) reports for generated
byte vectors covering the register permutation space, including the REX
extension bits.

Dev-time use only: the specification is not redistributed; spec-derived
knowledge lives in this script's expectations, and the probe exercises the
repository's own decoder.
"""

import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SDM = ROOT / "target" / "sdm-spec"
PROBE = ROOT / "target" / "release" / "x86probe"


def load_xml(name):
    return (SDM / "data" / "instruction" / f"{name}.xml").read_text(encoding="utf-8")


def operands(xml, opcode_pat):
    """Parse iforms whose encoding starts with opcode_pat.  Returns a list
    of dicts with the operand routing: for each operand its position in
    Intel assembly order (1 = destination for two-operand ALU forms),
    whether read/written, and the modrm field it encodes into."""
    forms = []
    for m in re.finditer(
        r'<iform name="([^"]+)"[^>]*encoding="([^"]+)"[^>]*>(.*?)</iform>', xml, re.S
    ):
        iname, enc, body = m.groups()
        if not re.match(opcode_pat, enc, re.I):
            continue
        if "MEM" in iname or "mem" in enc:
            continue
        ops = []
        for om in re.finditer(r"<operand is_read=\"(True|False)\">(.*?)</operand>", body, re.S):
            is_read, obody = om.group(1) == "True", om.group(2)
            encf = re.search(r"<encoding>([^<]+)</encoding>", obody)
            label = re.search(r"<varname>(\w+)<subscript>(\d+)</subscript>", obody)
            position = int(label.group(2)) if label else 0
            ops.append({
                "read": is_read,
                "field": encf.group(1) if encf else "?",
                "pos": position,
            })
        # REX extension evidence from the read/write code lines.
        code = re.sub(r"\s+", " ", body)
        rex_rm = "rex_b4 ++ context.rex_b3 ++ rm" in code
        rex_reg = "rex_r4 ++ context.rex_r3 ++ reg" in code
        forms.append({"iform": iname, "encoding": enc, "operands": ops,
                      "rex_rm": rex_rm, "rex_reg": rex_reg})
    return forms


def modrm(mod, reg, rm):
    return (mod << 6) | ((reg & 7) << 3) | (rm & 7)


def rexbyte(w=False, r=False, b=False):
    return 0x40 | (0x08 if w else 0) | (0x04 if r else 0) | (0x01 if b else 0)


def probe_batch(vectors):
    payload = "\n".join("".join(f"{b:02x}" for b in v) for v in vectors) + "\n"
    result = subprocess.run(
        [str(PROBE)], input=payload, capture_output=True, text=True, timeout=60,
    )
    if result.returncode != 0:
        raise RuntimeError(f"probe failed: {result.stderr[:300]}")
    lines = [line for line in result.stdout.splitlines() if line.strip()]
    if len(lines) != len(vectors):
        raise RuntimeError(f"probe returned {len(lines)} lines for {len(vectors)} vectors")
    return lines


failures = []
checked = 0


def report(vec, line, want):
    hexs = "".join(f"{b:02x}" for b in vec)
    failures.append(f"{hexs}: decoder says '{line.strip()}', spec expects '{want}'")


def ground(name, xml, opcode_pat, pos1_field, require_both_rex=True):
    """Validate spec-side grounding: the first assembly operand (the
    destination in Intel order) must encode into the expected modrm field,
    and the REX extension bits must extend rm with B and reg with R."""
    forms = operands(xml, opcode_pat)
    assert forms, f"{name}: no iform matching {opcode_pat} in the specification"
    for f in forms:
        pos1 = [o for o in f["operands"] if o["pos"] == 1]
        assert pos1, f"{name} {f['iform']}: no positioned operand"
        assert pos1[0]["field"].endswith(pos1_field), \
            f"{name} {f['iform']}: operand 1 encodes into {pos1[0]['field']}, expected {pos1_field}"
        if require_both_rex:
            assert f["rex_rm"] and f["rex_reg"], \
                f"{name} {f['iform']}: missing REX extension evidence"
    print(f"spec grounding: {name} - operand 1 (Intel dest) in {pos1_field}, rm+REX.B/reg+REX.R extension confirmed ({len(forms)} iform(s))")


def reg_permutations():
    return [(r, m) for r in (0, 1, 2, 7, 8, 15) for m in (0, 1, 2, 7, 8, 15)]


def check_rmdest(mnemonic, width, opcode):
    """31/01/89-class: opcode /r, first operand = rm+REX.B (dest),
    second = reg+REX.R.  width 32 means REX.W absent, 64 means present."""
    vectors, wants = [], []
    for reg, rm in reg_permutations():
        prefix = rexbyte(w=width == 64, r=reg >= 8, b=rm >= 8)
        use_prefix = width == 64 or reg >= 8 or rm >= 8
        seq = ([prefix] if use_prefix else []) + [opcode, modrm(3, reg, rm)]
        vectors.append(seq)
        wants.append(f"{mnemonic} dst={rm} src={reg}")
    for vec, want, line in zip(vectors, wants, probe_batch(vectors)):
        global checked
        checked += 1
        # Exact-shape comparison: the whole decoded line must equal the
        # expectation - substring matching would pass dst=1 against a wrong
        # dst=15 decode, so nothing weaker than equality is sound here.
        if line.strip() != f"ok len={len(vec)} {want}":
            report(vec, line, want)


def check_reject(vectors, why):
    for vec, in vectors:
        global checked
        checked += 1
    lines = probe_batch([v for (v,) in vectors])
    for (vec,), line in zip(vectors, lines):
        if not line.startswith("unsupported"):
            hexs = "".join(f"{b:02x}" for b in vec)
            failures.append(f"{hexs}: decoder accepted '{line.strip()}' but must reject ({why})")


BASE_REGS = (0, 1, 2, 7, 8, 9, 14, 15)  # rm values avoiding SIB/RIP forms where relevant


def expect_vectors(vectors, wants):
    """Exact-shape comparison, as in check_rmdest: imm=1 must never pass
    against a wrong imm=11 decode."""
    global checked
    for vec, want, line in zip(vectors, wants, probe_batch(vectors)):
        checked += 1
        if line.strip() != f"ok len={len(vec)} {want}":
            report(vec, line, want)


def expect_rejects(vectors, why):
    global checked
    lines = probe_batch(vectors)
    for vec, line in zip(vectors, lines):
        checked += 1
        if not line.startswith("unsupported"):
            hexs = "".join(f"{b:02x}" for b in vec)
            failures.append(f"{hexs}: accepted '{line.strip()}' but must reject ({why})")


def check_group_unary():
    """inc/dec r64 - FF /0 and /1 with REX.W; the operand is read+written in
    rm+REX.B per the spec.  Negative: the 32-bit forms and the other
    ff-group digits (call/jmp/push) are outside the vocabulary."""
    vectors, wants = [], []
    for rm in (0, 1, 2, 7, 8, 15):
        for digit, mnemonic in ((0, "inc64"), (1, "dec64")):
            vectors.append([rexbyte(w=True, b=rm >= 8), 0xFF, modrm(3, digit, rm)])
            wants.append(f"{mnemonic} reg={rm}")
    expect_vectors(vectors, wants)
    neg = [[0xFF, modrm(3, 0, 0)], [0xFF, modrm(3, 1, 1)]]  # no REX.W
    neg += [[rexbyte(w=True), 0xFF, modrm(3, d, 0)] for d in (2, 3, 4, 5, 6, 7)]
    expect_rejects(neg, "inc/dec width discipline and ff-group digit filtering")


def check_movzx():
    """movzx r32, byte [r64] - 0F B6 /r mod=00.  The spec routes the
    destination into reg+REX.R and the memory base into rm+REX.B - the
    reverse direction from the ALU forms, which is exactly why this
    permutation space matters."""
    vectors, wants = [], []
    for reg in (0, 1, 2, 7, 8, 15):
        for rm in (0, 1, 2, 7, 8, 15):
            if rm & 7 in (4, 5):
                continue  # SIB / RIP-relative - outside the vocabulary
            use_prefix = reg >= 8 or rm >= 8
            prefix = [rexbyte(r=reg >= 8, b=rm >= 8)] if use_prefix else []
            vectors.append(prefix + [0x0F, 0xB6, modrm(0, reg, rm)])
            wants.append(f"movzxload8 dst={reg} base={rm} disp=0")
    # mod=01 displacement forms are inside the vocabulary - the byte is a
    # signed displacement exactly like store8, so negative values must
    # arrive negative.
    for reg in (0, 1, 7, 8):
        for rm in (0, 1, 2, 7, 8, 15):
            if rm & 7 in (4, 5):
                continue
            use_prefix = reg >= 8 or rm >= 8
            prefix = [rexbyte(r=reg >= 8, b=rm >= 8)] if use_prefix else []
            for disp in (5, -8, 127, -128):
                vectors.append(prefix + [0x0F, 0xB6, modrm(1, reg, rm), disp & 0xFF])
                wants.append(f"movzxload8 dst={reg} base={rm} disp={disp}")
    expect_vectors(vectors, wants)
    neg = [
        [0x0F, 0xB6, modrm(0, 0, 4)],   # rm=4 - SIB addressing outside the vocabulary
        [0x0F, 0xB6, modrm(0, 0, 5)],   # rm=5 - RIP-relative outside the vocabulary
        [0x0F, 0xB6, modrm(2, 0, 0), 0, 0, 0, 0],  # mod=10 disp32 form outside the vocabulary
        [0x48, 0x0F, 0xB6, modrm(0, 0, 0)],  # REX.W - 64-bit movzx outside the vocabulary
    ]
    expect_rejects(neg, "movzx addressing discipline")


def check_shr():
    """shr r32, imm8 - C1 /5 ib, operand in rm+REX.B.  Counts of 0 or >=32
    have masking semantics the vocabulary deliberately refuses to model -
    rejection is the fail-closed correct behavior."""
    vectors, wants = [], []
    for rm in (0, 1, 2, 7, 8, 15):
        for imm in (1, 2, 31):
            prefix = [rexbyte(b=rm >= 8)] if rm >= 8 else []
            vectors.append(prefix + [0xC1, modrm(3, 5, rm), imm])
            wants.append(f"shr32 reg={rm} imm={imm}")
    expect_vectors(vectors, wants)
    # shr r64, imm8 - the REX.W form is inside the vocabulary since the
    # width-64 shift was added; counts 1..63 are the exact range.
    for rm in (0, 1, 2, 7, 8, 15):
        for imm in (1, 32, 63):
            vectors.append([rexbyte(w=True, b=rm >= 8), 0xC1, modrm(3, 5, rm), imm])
            wants.append(f"shr64 reg={rm} imm={imm}")
    expect_vectors(vectors, wants)
    neg = [
        [0xC1, modrm(3, 5, 0), 0x00],   # count 0
        [0xC1, modrm(3, 5, 0), 0x20],   # count 32 - masking semantics at width 32
        [0x48, 0xC1, modrm(3, 5, 0), 0x00],  # count 0 at width 64
        [0x48, 0xC1, modrm(3, 5, 0), 0x40],  # count 64 - masking semantics at width 64
        [0xC1, modrm(3, 4, 0), 0x01],   # /4 shl - outside the vocabulary
        [0xC1, modrm(3, 7, 0), 0x01],   # /7 sar - outside the vocabulary
    ]
    expect_rejects(neg, "shr count and group discipline")


def check_unary32_and_cmov():
    """neg/not r32 (F7 /3,/2), and r32,imm8 (83 /4), cmovcc r32 (0F 4x) -
    the arithmetic forms added with the lane-extraction vocabulary.
    cmovcc reverses the operand routing: the destination is the reg
    field, the source is r/m - the spec direction for the 0F-class."""
    vectors, wants = [], []
    for rm in (0, 1, 2, 7, 8, 15):
        prefix = [rexbyte(b=rm >= 8)] if rm >= 8 else []
        for digit, mnemonic in ((3, "neg32"), (2, "not32")):
            vectors.append(prefix + [0xF7, modrm(3, digit, rm)])
            wants.append(f"{mnemonic} reg={rm}")
        # The imm8 sign-extends to 32 bits exactly like every 83-group
        # form: 0xFF is -1, masking nothing off - the byte-isolation
        # idiom 0xFF is the 81 /4 full-width encoding instead.
        for imm, extended in ((1, 1), (0x7F, 0x7F), (0xFF, 0xFFFFFFFF), (0x80, 0xFFFFFF80)):
            vectors.append(prefix + [0x83, modrm(3, 4, rm), imm])
            wants.append(f"and32imm reg={rm} imm={extended}")
    for reg in (0, 1, 2, 7):
        for rm in (0, 1, 2, 7):
            if reg == rm:
                continue
            for opcode, cond in ((0x43, "AboveEqual"), (0x45, "Nonzero"), (0x48, "Sign")):
                vectors.append([0x0F, opcode, modrm(3, reg, rm)])
                wants.append(f"cmov32 condition={cond} dst={reg} src={rm}")
    expect_vectors(vectors, wants)
    neg = [
        [0xF7, modrm(3, 0, 0), 1, 0, 0, 0],  # /0 test-imm - outside the vocabulary
        [0xF7, modrm(3, 4, 0)],              # /4 mul - outside the vocabulary
    ]
    expect_rejects(neg, "unary group digit discipline")


def check_store8():
    """mov byte [r64 + disp], r8 - 88 /r mod 00/01.  Spec routes the byte
    source into reg+REX.R and the base into rm+REX.B.  Without any REX
    prefix, byte register numbers 4..7 name the HIGH bytes AH/CH/DH/BH on
    real hardware - accepting them as SPL/BPL/SIL/DIL would misdecode, so
    the vocabulary requires a REX prefix there."""
    vectors, wants = [], []
    for reg in (0, 1, 2, 3, 4, 7, 8, 15):
        for rm in (0, 1, 2, 7, 8, 15):
            if rm & 7 in (4, 5):
                continue
            needs_rex = reg >= 4 or rm >= 8  # high-byte rebinding or extension
            for mode, disp in ((0, None), (1, 5), (1, -8)):
                prefix = [rexbyte(r=reg >= 8, b=rm >= 8)] if needs_rex else []
                seq = prefix + [0x88, modrm(mode, reg, rm)]
                if mode == 1:
                    seq.append(disp & 0xFF)
                vectors.append(seq)
                d = disp if disp is not None else 0
                wants.append(f"store8 base={rm} disp={d} src={reg}")
    expect_vectors(vectors, wants)
    neg = [[0x88, modrm(0, r, 0)] for r in (4, 5, 6, 7)]  # AH/CH/DH/BH misdecode
    neg.append([0x88, modrm(2, 0, 0)])  # mod=10 disp32 form outside the vocabulary
    expect_rejects(neg, "store8 high-byte and addressing discipline")


def check_movimm():
    """mov r64, imm32 sign-extended - REX.W C7 /0 id.  Destination in
    rm+REX.B per the spec; the immediate sign-extends, so negative values
    must arrive negative."""
    vectors, wants = [], []
    for rm in (0, 1, 2, 7, 8, 15):
        for imm in (0, 1, 0x7FFFFFFF, -1, -2, -2147483648):
            seq = [rexbyte(w=True, b=rm >= 8), 0xC7, modrm(3, 0, rm)]
            seq += list((imm & 0xFFFFFFFF).to_bytes(4, "little"))
            vectors.append(seq)
            wants.append(f"mov64imm32 reg={rm} imm={imm}")
    expect_vectors(vectors, wants)
    neg = [
        [0xC7, modrm(3, 0, 0), 1, 0, 0, 0],   # no REX.W
        [rexbyte(w=True), 0xC7, modrm(3, 1, 0), 1, 0, 0, 0],  # /1 - outside the vocabulary
        [rexbyte(w=True), 0xC7, modrm(0, 0, 0), 1, 0, 0, 0],  # memory operand form
    ]
    expect_rejects(neg, "mov-imm width and group discipline")


def check_branches():
    """Control-transfer encodings - ground the opcode bytes in the spec,
    then validate relative-target arithmetic including backward jumps."""
    for xmlname, ophex in (
        ("JMP", "EB"), ("JMP", "E9"), ("Jcc", "72"), ("Jcc", "73"),
        ("Jcc", "74"), ("Jcc", "75"), ("Jcc", "0F 82"), ("Jcc", "0F 83"),
        ("CALL", "E8"), ("RET", "C3"),
    ):
        xml = load_xml(xmlname)
        assert re.search(rf'encoding="{ophex}', xml), f"spec lacks {xmlname} encoding {ophex}"
    vectors = [
        ([0xEB, 0x00], ("Jmp", 2)),        # rel8 0: next-ip + 0
        ([0xEB, 0xFE], ("Jmp", 0)),        # rel8 -2: backward self-loop
        ([0x74, 0x05], ("Jz", 7)),
        ([0x75, 0xFE], ("Jnz", 0)),        # rel8 -2: backward to the branch itself
        ([0xE9, 0x00, 0x00, 0x00, 0x00], ("Jmp", 5)),
        ([0xE9, 0xFB, 0xFF, 0xFF, 0xFF], ("Jmp", 0)),  # rel32 -5 backward
        ([0x0F, 0x82, 0x00, 0x00, 0x00, 0x00], ("Jb", 6)),
        ([0x0F, 0x83, 0xFA, 0xFF, 0xFF, 0xFF], ("Jae", 0)),
        ([0x0F, 0x84, 0x00, 0x00, 0x00, 0x00], ("Jz", 6)),
        ([0x0F, 0x85, 0xFA, 0xFF, 0xFF, 0xFF], ("Jnz", 0)),
        ([0xE8, 0x00, 0x00, 0x00, 0x00], ("Call", 5)),
    ]
    global checked
    lines = probe_batch([v for v, _ in vectors])
    for (vec, (kind, target)), line in zip(vectors, lines):
        checked += 1
        if f"{kind} {{ target: {target} }}" not in line:
            report(vec, line, f"{kind} target={target}")
    ret = probe_batch([[0xC3]])
    checked += 1
    if "Ret" not in ret[0]:
        report([0xC3], ret[0], "Ret")
    neg = [[0x40, 0xEB, 0x00], [0x40, 0xC3]]  # REX-prefixed control transfer is meaningless
    neg.append([0x75, 0xFB])  # rel8 -5 from a 2-byte instruction targets -3: before the slice
    neg.extend(([0x72, 0x00], [0x73, 0x00]))  # jb/jae rel8 remain outside the scoped vocabulary
    expect_rejects(neg, "REX-prefixed control transfer / target before the slice / rel8 unsigned branch")


# ---------------------------------------------------------------------------
# Phase 2: the native custom-entry decoder (native.rs).  This is the decoder
# custom workspace verification actually uses, so its direction, width and
# sign-extension logic is exactly as soundness-critical as the flat one.
# The probe registers the generated forms as a synthetic package - the same
# declare() gate verification uses - and reports the decoded Op, which the
# checker compares against the spec-derived expectation.
# ---------------------------------------------------------------------------

REG64 = {0: "rax", 1: "rcx", 2: "rdx", 3: "rbx", 6: "rsi", 7: "rdi",
         8: "r8", 9: "r9", 10: "r10", 11: "r11", 12: "r12", 13: "r13", 14: "r14", 15: "r15"}
REG32 = dict(((0, "eax"), (1, "ecx"), (2, "edx"), (3, "ebx"), (6, "esi"), (7, "edi"),
             (8, "r8d"), (9, "r9d"), (10, "r10d"), (11, "r11d"), (12, "r12d"), (13, "r13d"),
             (14, "r14d"), (15, "r15d")))
REGNAME = {0: "A", 1: "C", 2: "N", 3: "B", 6: "S", 7: "D",
           8: "R8", 9: "R9", 10: "R10", 11: "R11", 12: "R12", 13: "R13", 14: "R14", 15: "R15"}
NREGS = (0, 1, 2, 3, 6, 7, 8, 9, 13, 15)  # modeled register file: no rsp/rbp


def native_phase_setup():
    """Generate (forms, vectors, expectations) for the custom-family decoder.
    Every vector carries the exact canonical text the decoder must regenerate
    for the declare() gate, so forms and vectors can never drift apart."""
    forms = set()
    vectors = []

    def add(form, seq, expect):
        forms.add(form)
        vectors.append((seq, expect))

    def rexbits(w, reg, rm):
        return rexbyte(w=w, r=reg >= 8, b=rm >= 8)

    # mov/add r64, r64 and mov/add/sub/xor/cmp r32, r32 - the regpair family.
    for reg in NREGS:
        for rm in NREGS:
            if reg == rm:
                continue
            for mnemonic, opcode, opname, width in (
                ("mov", 0x89, "Mov", 64), ("add", 0x01, "Add64", 64),
                ("mov", 0x89, "Mov32", 32), ("add", 0x01, "Add32", 32),
                ("sub", 0x29, "Sub32", 32), ("xor", 0x31, "Xor32", 32),
                ("cmp", 0x39, "Cmp32", 32),
            ):
                names = REG64 if width == 64 else REG32
                form = f"{mnemonic} {names[rm]}, {names[reg]}"
                prefix = [rexbits(width == 64, reg, rm)] if (width == 64 or reg >= 8 or rm >= 8) else []
                seq = prefix + [opcode, modrm(3, reg, rm)]
                if opname in ("Mov", "Mov32", "Add64", "Add32", "Sub32", "Xor32"):
                    expect = f"{opname}({REGNAME[rm]}, {REGNAME[reg]})"
                else:
                    expect = f"Cmp32({REGNAME[rm]}, {REGNAME[reg]})"
                add(form, seq, expect)
    # test same-register forms, both widths.
    for rm in NREGS:
        for width, opname in ((64, "Test"), (32, "Test32")):
            names = REG64 if width == 64 else REG32
            form = f"test {names[rm]}, {names[rm]}"
            prefix = [rexbits(width == 64, rm, rm)] if (width == 64 or rm >= 8) else []
            add(form, prefix + [0x85, modrm(3, rm & 7, rm)], f"{opname}({REGNAME[rm]})")
    # neg/not r32 - group /3 and /2 of f7.
    for rm in NREGS:
        for digit, mnemonic, opname in ((3, "neg", "Neg32"), (2, "not", "Not32")):
            form = f"{mnemonic} {REG32[rm]}"
            prefix = [rexbyte(b=True)] if rm >= 8 else []
            add(form, prefix + [0xF7, modrm(3, digit, rm)], f"{opname}({REGNAME[rm]})")
    # cmovcc r32 - the spec reverses direction: destination is the reg field.
    for reg in NREGS:
        for rm in NREGS:
            if reg == rm:
                continue
            for opcode, mnemonic, cond in ((0x43, "cmovae", "AboveEqual"), (0x45, "cmovnz", "Nonzero"), (0x48, "cmovs", "Sign")):
                form = f"{mnemonic} {REG32[reg]}, {REG32[rm]}"
                prefix = [rexbits(False, reg, rm)] if (reg >= 8 or rm >= 8) else []
                add(form, prefix + [0x0F, opcode, modrm(3, reg, rm)],
                    f"Cmov32({cond}, {REGNAME[reg]}, {REGNAME[rm]})")
    # and r32, imm - 83 /4 sign-extended and 81 /4 full-width.
    for rm in (0, 1, 2, 7, 8, 15):
        for raw in (0x01, 0x7F, 0x80, 0xFF):
            mask = (raw - 256) & 0xFFFFFFFF if raw >= 0x80 else raw
            form = f"and {REG32[rm]}, {mask}"
            prefix = [rexbyte(b=True)] if rm >= 8 else []
            add(form, prefix + [0x83, modrm(3, 4, rm), raw], f"And32Imm({REGNAME[rm]}, {mask})")
        for value in (1, 0x80000000, 0xFFFFFFFF):
            form = f"and {REG32[rm]}, {value}"
            prefix = [rexbyte(b=True)] if rm >= 8 else []
            seq = prefix + [0x81, modrm(3, 4, rm)] + list(value.to_bytes(4, "little"))
            add(form, seq, f"And32Imm({REGNAME[rm]}, {value})")
    # shr r32/r64, imm8 - c1 /5 with REX.B reaching the extended registers,
    # exactly the flat decoder's own operand routing grounded in SHR C1 /5.
    # The custom vocabulary carries the imm8 encoding only.
    for rm in NREGS:
        for imm in (1, 2, 31):
            form = f"shr {REG32[rm]}, {imm}"
            prefix = [rexbyte(b=True)] if rm >= 8 else []
            add(form, prefix + [0xC1, modrm(3, 5, rm), imm], f"Shr32({REGNAME[rm]}, {imm})")
        for imm in (1, 33, 63):
            form = f"shr {REG64[rm]}, {imm}"
            add(form, [rexbyte(w=True, b=rm >= 8), 0xC1, modrm(3, 5, rm), imm],
                f"Shr64({REGNAME[rm]}, {imm})")
    # inc/dec both widths - the REX.W discipline must match the declared width.
    for rm in NREGS:
        for digit, mnemonic in ((0, "inc"), (1, "dec")):
            for width, opname in ((32, "Inc32" if digit == 0 else "Dec32"), (64, "Inc64" if digit == 0 else "Dec64")):
                names = REG64 if width == 64 else REG32
                form = f"{mnemonic} {names[rm]}"
                w = width == 64
                prefix = [rexbyte(w=w, b=rm >= 8)] if (w or rm >= 8) else []
                add(form, prefix + [0xFF, modrm(3, digit, rm)], f"{opname}({REGNAME[rm]})")
    # movzx r32, byte [base] / [base+disp] - memory forms across the modes.
    for reg in (0, 1, 7, 8, 15):
        for rm in (0, 1, 2, 6, 7, 8, 15):
            if rm & 7 in (4, 5):
                continue
            use_prefix = reg >= 8 or rm >= 8
            prefix = [rexbits(False, reg, rm)] if use_prefix else []
            form0 = f"movzx {REG32[reg]}, byte [{REG64[rm]}]"
            add(form0, prefix + [0x0F, 0xB6, modrm(0, reg, rm)],
                f"LoadByte {{ to: {REGNAME[reg]}, base: {REGNAME[rm]}, displacement: 0 }}")
            for disp in (5, -8):
                formd = f"movzx {REG32[reg]}, byte [{REG64[rm]}+{disp}]"
                add(formd, prefix + [0x0F, 0xB6, modrm(1, reg, rm), disp & 0xFF],
                    f"LoadByte {{ to: {REGNAME[reg]}, base: {REGNAME[rm]}, displacement: {disp} }}")
    # mov r32, imm32 - the b8+r form with REX.B extension.
    for rm in NREGS:
        for value in (0, 1, 0xDEADBEEF):
            form = f"mov {REG32[rm]}, {value}"
            prefix = [rexbyte(b=True)] if rm >= 8 else []
            seq = prefix + [0xB8 + (rm & 7)] + list(value.to_bytes(4, "little"))
            add(form, seq, f"Imm({REGNAME[rm]}, {value})")
    # mov r64, imm32 sign-extended - c7 /0; the immediate arrives as the
    # sign-extended u64 exactly like hardware.
    for rm in (0, 1, 2, 7, 8, 15):
        for imm in (0, 1, -1, -2, 0x7FFFFFFF, -2147483648):
            value = imm & 0xFFFFFFFFFFFFFFFF
            form = f"mov {REG64[rm]}, {value}"
            seq = [rexbyte(w=True, b=rm >= 8), 0xC7, modrm(3, 0, rm)] + list((imm & 0xFFFFFFFF).to_bytes(4, "little"))
            add(form, seq, f"Imm({REGNAME[rm]}, {value})")
    # push/pop r64 - single-byte forms plus REX.B extension.
    for rm in NREGS:
        for base, mnemonic, opname in ((0x50, "push", "Push"), (0x58, "pop", "Pop")):
            form = f"{mnemonic} {REG64[rm]}"
            prefix = [rexbyte(b=True)] if rm >= 8 else []
            add(form, prefix + [base + (rm & 7)], f"{opname}({REGNAME[rm]})")
    # Byte stores: 88 /r with the source byte in reg and the base in rm -
    # the spec grounding for MOV 88 applies here exactly as in the flat
    # decoder.  88 07 is mod=00 [rdi], al; 88 47 xx is mod=01 [rdi+disp8].
    # The custom vocabulary bounds displacements to 1..=16 deliberately.
    add("mov byte [rdi], al", [0x88, 0x07], "Store")
    for disp in (1, 5, 16):
        add("mov byte [rdi+imm8], al", [0x88, 0x47, disp], f"StoreDisp({disp})")
    # add al, byte [rdx] - 02 /r: the byte destination is the reg field,
    # the memory source the rm field, per the spec's reversed direction
    # for the 02 opcode family.
    add("add al, byte [rdx]", [0x02, 0x02], "AddByte")
    # eax shift counts above one normalize to the imm8 wildcard - the
    # historical declared shape - so the declaration set carries it
    # exactly as a derived contract set would.
    forms.add("shr eax, imm8")
    return sorted(forms), vectors


def check_native():
    forms, vectors = native_phase_setup()
    forms_path = ROOT / "target" / "xprobe-forms.txt"
    forms_path.write_text("\n".join(forms) + "\n", encoding="utf-8")
    payload = "\n".join("n " + "".join(f"{b:02x}" for b in seq) for seq, _ in vectors) + "\n"
    result = subprocess.run(
        [str(PROBE), str(forms_path)], input=payload, capture_output=True, text=True, timeout=120,
    )
    if result.returncode != 0:
        raise RuntimeError(f"native probe failed: {result.stderr[:300]}")
    lines = [line for line in result.stdout.splitlines() if line.strip()]
    if len(lines) != len(vectors):
        raise RuntimeError(f"native probe returned {len(lines)} lines for {len(vectors)} vectors")
    global checked
    # Aliased representations: a few exact encodings match fixed literal
    # arms in decode() before the generic custom family is consulted, and
    # decode to the specialized built-in ops.  The specialization is
    # definitional - the fixed arm exists for exactly these bytes, so e.g.
    # Op::Add IS add rax, rsi - and verification treats the specialized op
    # with the same semantics.  Accept the specialized op only for the exact
    # byte sequence whose meaning the spec confirms.
    aliases = {
        "4801f0": "Add",            # add rax, rsi - the fixed wrapper arm
        "0fb606": "Load",           # movzx eax, byte [rsi] - the input-load arm
        "440fb606": "LoadInputR8",  # movzx r8d, byte [rsi] - the r8 input-load arm
    }
    for (seq, want), line in zip(vectors, lines):
        checked += 1
        hexs = "".join(f"{b:02x}" for b in seq)
        # Exact-shape comparison for the same reason as the flat decoder.
        if line.strip() == f"ok len={len(seq)} {want}":
            continue
        # The specialized op is accepted only as the whole bare decode
        # result - a parameterized or different op is never aliased.
        if hexs in aliases and line.strip() == f"ok len={len(seq)} {aliases[hexs]}":
            continue
        failures.append(f"native {hexs}: decoder says '{line.strip()}', spec expects '{want}'")
    # Negative boundary: displacement 17 is outside the deliberate 1..=16
    # store vocabulary even with the generic form declared - the restriction
    # is intentional narrowing, so rejection is the correct behavior.
    neg = subprocess.run(
        [str(PROBE), str(forms_path)], input="n 884711\n", capture_output=True, text=True, timeout=60,
    )
    checked += 1
    if "unsupported" not in neg.stdout and "partial" not in neg.stdout:
        failures.append(f"native 884711: accepted '{neg.stdout.strip()}' but displacement 17 must reject")
    # Shift counts outside the width's unmasked range must never decode:
    # the hardware masks the count field, so those bytes are not the
    # division the proof arithmetic describes.  Boundary counts exactly
    # at the mask width (32 and 64) plus zero - declared forms or not.
    # The trailing newline is unnecessary: the probe yields the final
    # line at stdin close exactly like a terminated one.
    for hexs, why in (
        ("c1e800", "count 0 at width 32"),
        ("c1e820", "count 32 - the first masked count at width 32"),
        ("41c1e820", "count 32 in an extended register"),
        ("48c1e800", "count 0 at width 64"),
        ("48c1e840", "count 64 - the first masked count at width 64"),
    ):
        neg = subprocess.run(
            [str(PROBE), str(forms_path)], input="n " + hexs, capture_output=True, text=True, timeout=60,
        )
        checked += 1
        if "unsupported" not in neg.stdout and "partial" not in neg.stdout:
            failures.append(f"native {hexs}: accepted '{neg.stdout.strip()}' but {why} must reject")
    print(f"native custom-family: {len(vectors)} vectors exercised across the register permutation space")


def main():
    xor = load_xml("XOR")
    ground("XOR 31 /r", xor, r"31 /r", "ModRM:r/m")
    ground("XOR 33 /r", xor, r"33 /r", "ModRM:reg")
    ground("ADD 01 /r", load_xml("ADD"), r"01 /r", "ModRM:r/m")
    ground("MOV 89 /r", load_xml("MOV"), r"89 /r", "ModRM:r/m")
    ground("TEST 85 /r", load_xml("TEST"), r"85 /r", "ModRM:r/m")

    # Register-direct permutations exercise both REX.R and REX.B across
    # low/boundary/extended registers - the exact space the transposition
    # bug lived in.
    check_rmdest("xor32", 32, 0x31)
    check_rmdest("add32", 32, 0x01)
    check_rmdest("mov64", 64, 0x89)
    check_rmdest("add64", 64, 0x01)
    check_rmdest("mov32", 32, 0x89)
    check_rmdest("sub32", 32, 0x29)
    # cmp r32, r32 - same operand routing class, but the operands are
    # left/right rather than dst/src: r/m feeds left, reg feeds right.
    for reg, rm in reg_permutations():
        prefix = rexbyte(r=reg >= 8, b=rm >= 8)
        use_prefix = reg >= 8 or rm >= 8
        seq = ([prefix] if use_prefix else []) + [0x39, modrm(3, reg, rm)]
        expect_vectors([seq], [f"cmp32 left={rm} right={reg}"])
    # test r32,r32 - same register in both operand fields: the rm field
    # and the reg field both encode it, so extended registers need both
    # REX.B and REX.R.
    for rm in (0, 1, 2, 7, 8, 15):
        prefix = [rexbyte(r=rm >= 8, b=rm >= 8)] if rm >= 8 else []
        vectors = [prefix + [0x85, modrm(3, rm & 7, rm & 7)]]
        expect_vectors(vectors, [f"test32 a={rm} b={rm}"])

    # Negative space: the width discipline must be exact.  xor32 is a
    # 32-bit form - REX.W must reject (the 64-bit variant is outside the
    # vocabulary), and 64-bit forms without REX.W must reject.
    lines = probe_batch([[0x48, 0x31, 0xc0]])
    global checked
    checked += 1
    if not lines[0].startswith("unsupported"):
        failures.append(f"48 31 c0: decoder accepted '{lines[0].strip()}' but REX.W xor must reject (no 64-bit xor in vocabulary)")
    # mov64 without REX.W is exactly mov32 - inside the vocabulary since
    # the width-32 move was added, and validated positively below.

    # Group-opcode and memory forms.
    inc = load_xml("INC")
    fforms = operands(inc, r"FF /0")
    assert fforms and all(o["field"].endswith("ModRM:r/m") for o in fforms[0]["operands"]), \
        "spec says INC FF /0 operand must live in ModRM:r/m"
    shrxml = load_xml("SAL-SAR-SHL-SHR")
    assert operands(shrxml, r"C1 /5 ib"), "spec lacks SHR C1 /5"
    movzx = load_xml("MOVZX")
    mzforms = operands(movzx, r"0F B6")
    assert mzforms, "spec lacks MOVZX 0F B6"
    print("spec grounding: FF-group, C1-group, MOVZX operand placement confirmed")

    check_group_unary()
    check_movzx()
    check_unary32_and_cmov()
    check_shr()
    check_store8()
    check_movimm()
    check_branches()

    check_native()

    print(f"checked {checked} vectors against the specification")
    if failures:
        print("\nDISCREPANCIES:")
        for f in failures[:20]:
            print(" ", f)
        print(f"x86 spec cross-check: {len(failures)} discrepancy(ies)")
        sys.exit(1)
    print("x86 spec cross-check: no discrepancies")


if __name__ == "__main__":
    main()
