"""Execute component entries from an RX mapping of the exact Linux ELF."""
import ctypes as C
import json
import mmap
import os
from pathlib import Path
import sys


elf, layout_file, input_file = map(Path, sys.argv[1:])
layout = json.loads(layout_file.read_bytes())["entries"]
libc = C.CDLL(None, use_errno=True)
libc.mmap.restype = C.c_void_p
libc.mmap.argtypes = [C.c_void_p, C.c_size_t, C.c_int, C.c_int, C.c_int, C.c_longlong]
libc.mprotect.argtypes = [C.c_void_p, C.c_size_t, C.c_int]
libc.munmap.argtypes = [C.c_void_p, C.c_size_t]
page = os.sysconf("SC_PAGE_SIZE")
with elf.open("rb") as file:
    size = os.fstat(file.fileno()).st_size
    address = libc.mmap(None, size, mmap.PROT_READ | mmap.PROT_EXEC, mmap.MAP_PRIVATE, file.fileno(), 0)
assert address != C.c_void_p(-1).value
add = (
    C.CFUNCTYPE(C.c_uint64, C.c_uint64, C.c_uint64)(address + layout["add"][0])
    if "add" in layout
    else None
)
copy = (
    C.CFUNCTYPE(None, C.c_void_p, C.c_void_p, C.c_uint64)(address + layout["copy"][0])
    if "copy" in layout
    else None
)
sub = (
    C.CFUNCTYPE(None, C.c_void_p, C.c_void_p, C.c_uint64)(address + layout["sub_span"][0])
    if "sub_span" in layout
    else None
)
sub4 = (
    C.CFUNCTYPE(None, C.c_void_p, C.c_void_p, C.c_uint64)(address + layout["sub4_span"][0])
    if "sub4_span" in layout
    else None
)
avg = (
    C.CFUNCTYPE(None, C.c_void_p, C.c_void_p, C.c_void_p, C.c_uint64)(address + layout["avg_span"][0])
    if "avg_span" in layout
    else None
)
paeth = (
    C.CFUNCTYPE(None, C.c_void_p, C.c_void_p, C.c_void_p, C.c_uint64)(address + layout["paeth_span"][0])
    if "paeth_span" in layout
    else None
)
avg4 = (
    C.CFUNCTYPE(None, C.c_void_p, C.c_void_p, C.c_void_p, C.c_uint64)(address + layout["avg4_span"][0])
    if "avg4_span" in layout
    else None
)
png2 = (
    C.CFUNCTYPE(None, C.c_void_p, C.c_void_p, C.c_uint64)(address + layout["png2_span"][0])
    if "png2_span" in layout
    else None
)
paeth4 = (
    C.CFUNCTYPE(None, C.c_void_p, C.c_void_p, C.c_void_p, C.c_uint64)(address + layout["paeth4_span"][0])
    if "paeth4_span" in layout
    else None
)
crc32 = (
    C.CFUNCTYPE(None, C.c_void_p, C.c_void_p, C.c_uint64)(address + layout["crc32_span"][0])
    if "crc32_span" in layout
    else None
)
crc32_chunk = (
    C.CFUNCTYPE(None, C.c_void_p, C.c_void_p, C.c_uint64)(address + layout["crc32_chunk_span"][0])
    if "crc32_chunk_span" in layout
    else None
)
zlib_stored = (
    C.CFUNCTYPE(None, C.c_void_p, C.c_void_p, C.c_uint64)(address + layout["zlib_stored_span"][0])
    if "zlib_stored_span" in layout
    else None
)
zlib2 = (
    C.CFUNCTYPE(None, C.c_void_p, C.c_void_p, C.c_uint64)(address + layout["zlib2_span"][0])
    if "zlib2_span" in layout
    else None
)
png_idat = (
    C.CFUNCTYPE(None, C.c_void_p, C.c_void_p, C.c_uint64)(address + layout["png_idat_span"][0])
    if "png_idat_span" in layout
    else None
)
png_zlib = (
    C.CFUNCTYPE(None, C.c_void_p, C.c_void_p, C.c_uint64)(address + layout["png_zlib_span"][0])
    if "png_zlib_span" in layout
    else None
)
png_zlib2 = (
    C.CFUNCTYPE(None, C.c_void_p, C.c_void_p, C.c_uint64)(address + layout["png_zlib2_span"][0])
    if "png_zlib2_span" in layout
    else None
)
png_zlib_split = (
    C.CFUNCTYPE(None, C.c_void_p, C.c_void_p, C.c_uint64)(address + layout["png_zlib_split_span"][0])
    if "png_zlib_split_span" in layout
    else None
)
png_zlib3 = (
    C.CFUNCTYPE(None, C.c_void_p, C.c_void_p, C.c_uint64)(address + layout["png_zlib3_span"][0])
    if "png_zlib3_span" in layout
    else None
)
png_zlib4 = (
    C.CFUNCTYPE(None, C.c_void_p, C.c_void_p, C.c_uint64)(address + layout["png_zlib4_span"][0])
    if "png_zlib4_span" in layout
    else None
)
png_image_zlib = (
    C.CFUNCTYPE(None, C.c_void_p, C.c_void_p, C.c_uint64)(address + layout["png_image_zlib_span"][0])
    if "png_image_zlib_span" in layout
    else None
)
png_image_filter1_zlib = (
    C.CFUNCTYPE(None, C.c_void_p, C.c_void_p, C.c_uint64)(address + layout["png_image_filter1_zlib_span"][0])
    if "png_image_filter1_zlib_span" in layout
    else None
)
png_image_filter3_zlib = (
    C.CFUNCTYPE(None, C.c_void_p, C.c_void_p, C.c_uint64)(address + layout["png_image_filter3_zlib_span"][0])
    if "png_image_filter3_zlib_span" in layout
    else None
)
png_image_filter2_rows2_zlib = (
    C.CFUNCTYPE(None, C.c_void_p, C.c_void_p, C.c_uint64)(address + layout["png_image_filter2_rows2_zlib_span"][0])
    if "png_image_filter2_rows2_zlib_span" in layout
    else None
)
png_image_sub_up_rows2_zlib = (
    C.CFUNCTYPE(None, C.c_void_p, C.c_void_p, C.c_uint64)(address + layout["png_image_sub_up_rows2_zlib_span"][0])
    if "png_image_sub_up_rows2_zlib_span" in layout
    else None
)
png_image_sub_avg_rows2_zlib = (
    C.CFUNCTYPE(None, C.c_void_p, C.c_void_p, C.c_uint64)(address + layout["png_image_sub_avg_rows2_zlib_span"][0])
    if "png_image_sub_avg_rows2_zlib_span" in layout
    else None
)
png_image_up_paeth_rows2_zlib = (
    C.CFUNCTYPE(None, C.c_void_p, C.c_void_p, C.c_uint64)(address + layout["png_image_up_paeth_rows2_zlib_span"][0])
    if "png_image_up_paeth_rows2_zlib_span" in layout
    else None
)
png_image_sub_paeth_rows2_zlib = (
    C.CFUNCTYPE(None, C.c_void_p, C.c_void_p, C.c_uint64)(address + layout["png_image_sub_paeth_rows2_zlib_span"][0])
    if "png_image_sub_paeth_rows2_zlib_span" in layout
    else None
)
png_image_up_avg_rows2_zlib = (
    C.CFUNCTYPE(None, C.c_void_p, C.c_void_p, C.c_uint64)(address + layout["png_image_up_avg_rows2_zlib_span"][0])
    if "png_image_up_avg_rows2_zlib_span" in layout
    else None
)
png_image_avg_paeth_rows2_zlib = (
    C.CFUNCTYPE(None, C.c_void_p, C.c_void_p, C.c_uint64)(address + layout["png_image_avg_paeth_rows2_zlib_span"][0])
    if "png_image_avg_paeth_rows2_zlib_span" in layout
    else None
)
png_image_sub_sub_rows2_zlib = (
    C.CFUNCTYPE(None, C.c_void_p, C.c_void_p, C.c_uint64)(address + layout["png_image_sub_sub_rows2_zlib_span"][0])
    if "png_image_sub_sub_rows2_zlib_span" in layout
    else None
)
png_image_avg_avg_rows2_zlib = (
    C.CFUNCTYPE(None, C.c_void_p, C.c_void_p, C.c_uint64)(address + layout["png_image_avg_avg_rows2_zlib_span"][0])
    if "png_image_avg_avg_rows2_zlib_span" in layout
    else None
)
png_image_paeth_paeth_rows2_zlib = (
    C.CFUNCTYPE(None, C.c_void_p, C.c_void_p, C.c_uint64)(address + layout["png_image_paeth_paeth_rows2_zlib_span"][0])
    if "png_image_paeth_paeth_rows2_zlib_span" in layout
    else None
)
png_image_up_sub_rows2_zlib = (
    C.CFUNCTYPE(None, C.c_void_p, C.c_void_p, C.c_uint64)(address + layout["png_image_up_sub_rows2_zlib_span"][0])
    if "png_image_up_sub_rows2_zlib_span" in layout
    else None
)
png_image_avg_sub_rows2_zlib = (
    C.CFUNCTYPE(None, C.c_void_p, C.c_void_p, C.c_uint64)(address + layout["png_image_avg_sub_rows2_zlib_span"][0])
    if "png_image_avg_sub_rows2_zlib_span" in layout
    else None
)
png_image_avg_up_rows2_zlib = (
    C.CFUNCTYPE(None, C.c_void_p, C.c_void_p, C.c_uint64)(address + layout["png_image_avg_up_rows2_zlib_span"][0])
    if "png_image_avg_up_rows2_zlib_span" in layout
    else None
)
png_image_paeth_sub_rows2_zlib = (
    C.CFUNCTYPE(None, C.c_void_p, C.c_void_p, C.c_uint64)(address + layout["png_image_paeth_sub_rows2_zlib_span"][0])
    if "png_image_paeth_sub_rows2_zlib_span" in layout
    else None
)
png_image_paeth_up_rows2_zlib = (
    C.CFUNCTYPE(None, C.c_void_p, C.c_void_p, C.c_uint64)(address + layout["png_image_paeth_up_rows2_zlib_span"][0])
    if "png_image_paeth_up_rows2_zlib_span" in layout
    else None
)
png_image_paeth_avg_rows2_zlib = (
    C.CFUNCTYPE(None, C.c_void_p, C.c_void_p, C.c_uint64)(address + layout["png_image_paeth_avg_rows2_zlib_span"][0])
    if "png_image_paeth_avg_rows2_zlib_span" in layout
    else None
)


# Guarded mappings are sized to the content: enough content pages to hold the
# region, surrounded by guard pages on both sides.  Small inputs occupy exactly
# one content page — the original fixed three-page layout — while inputs past
# a page (the inductive-acceptance lengths up to 1 MiB) get the pages they need
# with the same overrun discipline.
mapping_sizes = {}


def guarded(n, content, end):
    # The end=False layout starts the payload one byte into the first
    # content page — that head byte is part of the required capacity,
    # otherwise an exact-page-multiple payload overflows into the
    # trailing guard during initialization.
    extent = max(n, len(content), 1) + (0 if end else 1)
    content_pages = max(1, (extent + page - 1) // page)
    total = content_pages + 2
    mapping = libc.mmap(None, total * page, 0, mmap.MAP_PRIVATE | mmap.MAP_ANON, -1, 0)
    assert mapping != C.c_void_p(-1).value
    assert libc.mprotect(mapping + page, content_pages * page, mmap.PROT_READ | mmap.PROT_WRITE) == 0
    if end:
        base, width = mapping + (content_pages + 1) * page - n, n
    else:
        base, width = mapping + page + 1, len(content)
    C.memmove(base, bytes(content[:width]), width)
    mapping_sizes[mapping] = total * page
    return mapping, base, width


up = {
    role: C.CFUNCTYPE(None, C.c_void_p, C.c_void_p, C.c_void_p, C.c_uint64)(address + layout[role][0])
    for role in ("up_span", "up_commit") if role in layout
}


def restored(base, width, content):
    return list(C.string_at(base, width)) + content[width:]


# The proof ABI now verifies callee-saved preservation directly: any write
# to rbx/r12-r15 in a custom entry fails verification, since the vocabulary
# carries no save/restore sequence and the entries are plain SysV leaf
# functions.  The generated thunk below is kept as defense in depth — it
# saves and restores the callee-saved set around the call, so even a
# regression in that verification cannot corrupt the interpreter — but the
# guarantee no longer depends on it.
thunks = {}


def custom_thunk(entry_address):
    if entry_address in thunks:
        return thunks[entry_address]
    region = libc.mmap(None, page, 0, mmap.MAP_PRIVATE | mmap.MAP_ANON, -1, 0)
    assert region != C.c_void_p(-1).value
    assert libc.mprotect(region, page, mmap.PROT_READ | mmap.PROT_WRITE | mmap.PROT_EXEC) == 0
    code = (
        bytes([0x53])                          # push rbx
        + bytes([0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57])  # push r12-r15
        + bytes([0x48, 0xB8])                  # mov rax, imm64
        + entry_address.to_bytes(8, "little")
        + bytes([0xFF, 0xD0])                  # call rax
        + bytes([0x41, 0x5F, 0x41, 0x5E, 0x41, 0x5D, 0x41, 0x5C])  # pop r15-r12
        + bytes([0x5B, 0xC3])                  # pop rbx ; ret
    )
    C.memmove(region, code, len(code))
    thunks[entry_address] = region
    return region


def run_buffer(case):
    n = case["len"]
    is_up = case["input"] == "up"
    is_sub4 = case["input"] == "sub4"
    is_crc32 = case["input"] == "crc32"
    is_crc32_chunk = case["input"] == "crc32_chunk"
    is_zlib_stored = case["input"] == "zlib_stored"
    is_zlib2 = case["input"] == "zlib2"
    is_png_idat = case["input"] == "png_idat"
    is_png_zlib = case["input"] == "png_zlib"
    is_png_zlib2 = case["input"] == "png_zlib2"
    is_png_zlib_split = case["input"] == "png_zlib_split"
    is_png_zlib3 = case["input"] == "png_zlib3"
    is_png_zlib4 = case["input"] == "png_zlib4"
    is_png_image_zlib = case["input"] == "png_image_zlib"
    is_png_image_filter1_zlib = case["input"] == "png_image_filter1_zlib"
    is_png_image_filter3_zlib = case["input"] == "png_image_filter3_zlib"
    is_png_image_filter2_rows2_zlib = case["input"] == "png_image_filter2_rows2_zlib"
    is_png_image_sub_up_rows2_zlib = case["input"] == "png_image_sub_up_rows2_zlib"
    is_png_image_sub_avg_rows2_zlib = case["input"] == "png_image_sub_avg_rows2_zlib"
    is_png_image_up_paeth_rows2_zlib = case["input"] == "png_image_up_paeth_rows2_zlib"
    is_png_image_sub_paeth_rows2_zlib = case["input"] == "png_image_sub_paeth_rows2_zlib"
    is_png_image_up_avg_rows2_zlib = case["input"] == "png_image_up_avg_rows2_zlib"
    is_png_image_avg_paeth_rows2_zlib = case["input"] == "png_image_avg_paeth_rows2_zlib"
    is_png_image_sub_sub_rows2_zlib = case["input"] == "png_image_sub_sub_rows2_zlib"
    is_png_image_avg_avg_rows2_zlib = case["input"] == "png_image_avg_avg_rows2_zlib"
    is_png_image_paeth_paeth_rows2_zlib = case["input"] == "png_image_paeth_paeth_rows2_zlib"
    reverse_rows2_inputs = {"png_image_up_sub_rows2_zlib","png_image_avg_sub_rows2_zlib","png_image_avg_up_rows2_zlib","png_image_paeth_sub_rows2_zlib","png_image_paeth_up_rows2_zlib","png_image_paeth_avg_rows2_zlib"}
    is_reverse_rows2 = case["input"] in reverse_rows2_inputs
    is_avg = case["input"] == "avg"
    is_paeth = case["input"] == "paeth"
    is_avg4 = case["input"] == "avg4"
    is_paeth4 = case["input"] == "paeth4"
    is_png2 = case["input"] == "png2"
    is_sub = case["input"] == "sub" or is_sub4
    is_custom = case["input"] == "custom"
    source = case["filtered"] if is_up else case["source"]
    output = case["prior_output"]
    regions = []

    def reserve(key, content, writable):
        width = len(content) if is_custom else (64 if is_png2 else n)
        mapping, base, width = guarded(width, content, case[key] + len(content) >= 65536)
        regions.append(mapping)
        if not writable:
            # Every content page of the input mapping, not only the
            # first — a multi-page input must be read-only throughout,
            # matching the instruction model's region discipline.
            assert libc.mprotect(
                mapping + page, mapping_sizes[mapping] - 2 * page, mmap.PROT_READ
            ) == 0
        return base, width

    try:
        result = {}
        src, src_width = reserve("src", source, False)
        dst, dst_width = reserve("dst", output, True)
        if is_up:
            previous = case["previous"]
            prev, prev_width = reserve("prev", previous, case["commit"])
            fn = up["up_commit" if case["commit"] else "up_span"]
            fn(dst, src, prev, n)
            if n == 0:
                fn(None, None, None, n)
            result["previous"] = restored(prev, prev_width, previous)
        elif is_sub or is_avg or is_paeth or is_avg4 or is_paeth4:
            if is_avg or is_paeth or is_avg4 or is_paeth4:
                previous = case["previous"]
                prev, _ = reserve("prev", previous, False)
                fn = avg if is_avg else (paeth if is_paeth else (avg4 if is_avg4 else paeth4))
                fn(dst, src, prev, n)
                if n == 0:
                    fn(None, None, None, n)
            else:
                fn = sub4 if is_sub4 else sub
                fn(dst, src, n)
                if n == 0:
                    fn(None, None, n)
        elif is_png2:
            png2(dst, src, n)
        elif is_crc32:
            crc32(dst, src, n)
        elif is_crc32_chunk:
            crc32_chunk(dst, src, n)
        elif is_zlib_stored:
            zlib_stored(dst, src, n)
        elif is_zlib2:
            zlib2(dst, src, n)
        elif is_png_idat:
            png_idat(dst, src, n)
        elif is_png_zlib:
            png_zlib(dst, src, n)
        elif is_png_zlib2:
            png_zlib2(dst, src, n)
        elif is_png_zlib_split:
            png_zlib_split(dst, src, n)
        elif is_png_zlib3:
            png_zlib3(dst, src, n)
        elif is_png_zlib4:
            png_zlib4(dst, src, n)
        elif is_png_image_zlib:
            png_image_zlib(dst, src, n)
        elif is_png_image_filter1_zlib:
            png_image_filter1_zlib(dst, src, n)
        elif is_png_image_filter3_zlib:
            png_image_filter3_zlib(dst, src, n)
        elif is_png_image_filter2_rows2_zlib:
            png_image_filter2_rows2_zlib(dst, src, n)
        elif is_png_image_sub_up_rows2_zlib:
            png_image_sub_up_rows2_zlib(dst, src, n)
        elif is_png_image_sub_avg_rows2_zlib:
            png_image_sub_avg_rows2_zlib(dst, src, n)
        elif is_png_image_up_paeth_rows2_zlib:
            png_image_up_paeth_rows2_zlib(dst, src, n)
        elif is_png_image_sub_paeth_rows2_zlib:
            png_image_sub_paeth_rows2_zlib(dst, src, n)
        elif is_png_image_up_avg_rows2_zlib:
            png_image_up_avg_rows2_zlib(dst, src, n)
        elif is_png_image_avg_paeth_rows2_zlib:
            png_image_avg_paeth_rows2_zlib(dst, src, n)
        elif is_png_image_sub_sub_rows2_zlib:
            png_image_sub_sub_rows2_zlib(dst, src, n)
        elif is_png_image_avg_avg_rows2_zlib:
            png_image_avg_avg_rows2_zlib(dst, src, n)
        elif is_png_image_paeth_paeth_rows2_zlib:
            png_image_paeth_paeth_rows2_zlib(dst, src, n)
        elif is_reverse_rows2:
            reverse_dispatch = {"png_image_up_sub_rows2_zlib":png_image_up_sub_rows2_zlib,"png_image_avg_sub_rows2_zlib":png_image_avg_sub_rows2_zlib,"png_image_avg_up_rows2_zlib":png_image_avg_up_rows2_zlib,"png_image_paeth_sub_rows2_zlib":png_image_paeth_sub_rows2_zlib,"png_image_paeth_up_rows2_zlib":png_image_paeth_up_rows2_zlib,"png_image_paeth_avg_rows2_zlib":png_image_paeth_avg_rows2_zlib}
            reverse_dispatch[case["input"]](dst, src, n)
        elif is_custom:
            entry = case["entry"]
            thunk = custom_thunk(address + layout[entry][0])
            if "previous" in case:
                prev, _ = reserve("prev", case["previous"], False)
                fn = C.CFUNCTYPE(None, C.c_void_p, C.c_void_p, C.c_void_p, C.c_uint64)(thunk)
                fn(dst, src, prev, n)
            else:
                fn = C.CFUNCTYPE(None, C.c_void_p, C.c_void_p, C.c_uint64)(thunk)
                fn(dst, src, n)
        else:
            copy(dst, src, n)
            if n == 0:
                copy(None, None, n)
        assert restored(src, src_width, source) == source
        result["output"] = restored(dst, dst_width, output)
        return result
    finally:
        for mapping in regions:
            assert libc.munmap(mapping, mapping_sizes.pop(mapping, 3 * page)) == 0




def run_stream(operations):
    functions = {
        "requirements": C.CFUNCTYPE(C.c_uint32),
        "init": C.CFUNCTYPE(C.c_uint32, C.c_void_p, C.c_uint32, C.c_uint64),
        "reset": C.CFUNCTYPE(C.c_uint32, C.c_void_p),
        "step": C.CFUNCTYPE(C.c_uint32, C.c_void_p, C.c_void_p, C.c_uint32, C.c_void_p, C.c_uint32, C.c_uint32),
    }
    up = {name: prototype(address + layout[f"up_{name}"][0]) for name, prototype in functions.items()}
    packed = up["requirements"]()
    size, alignment = packed & 65535, packed >> 16
    assert (size, alignment) == (88, 8)
    wm, workspace, _ = guarded(size, [0xa5] * size, True)
    assert workspace % alignment == 0
    border = bytes([0x53]) * 16
    C.memmove(workspace - len(border), border, len(border))
    observations = []
    try:
        for op in operations:
            output = None
            if op["op"] == "init":
                bits = up["init"](workspace, op["width"], int(op["max_rows"]))
            elif op["op"] == "reset":
                bits = up["reset"](workspace)
            else:
                bits, output = stream_step(up["step"], workspace, op, border)
            assert C.string_at(workspace - len(border), len(border)) == border
            status = ["ok", "need_input", "need_output", "done", "error"][bits & 15]
            error = [None, "invalid_state", "invalid_argument", "truncated_row", "limit_reached"][(bits >> 4) & 15]
            consumed, written = (bits >> 8) & 255, (bits >> 16) & 255
            assert bits >> 24 == 0 and consumed == written <= len(output or [])
            row = {"status": status, "error": error, "consumed": consumed,
                   "written": written, "workspace": list(C.string_at(workspace, size))}
            if output is not None:
                row["output"] = output
            observations.append(row)
    finally:
        assert libc.munmap(wm, mapping_sizes.pop(wm, 3 * page)) == 0
    return {"workspace_size": size, "workspace_alignment": alignment, "observations": observations}


def stream_step(step, workspace, op, border):
    source, output = op["input"], op["output"]
    regions = []

    def mapped(content):
        if not content:
            return None, None
        mapping, base, _ = guarded(len(content), content, True)
        regions.append(mapping)
        return mapping, base

    try:
        source_map, src = mapped(source)
        _, dst = mapped(output)
        if src is not None:
            assert libc.mprotect(
                source_map + page, mapping_sizes[source_map] - 2 * page, mmap.PROT_READ
            ) == 0
        if dst is not None:
            C.memmove(dst - len(border), border, len(border))
        bits = step(workspace, src, len(source), dst, len(output), op["final_input"])
        if dst is None:
            return bits, []
        assert C.string_at(dst - len(border), len(border)) == border
        return bits, list(C.string_at(dst, len(output)))
    finally:
        for mapping in regions:
            assert libc.munmap(mapping, mapping_sizes.pop(mapping, 3 * page)) == 0


inputs = json.loads(input_file.read_bytes())
if "operations" in inputs:
    outputs = run_stream(inputs["operations"])
else:
    outputs = []
    for case in inputs["cases"]:
        if case["input"] == "add":
            outputs.append({"value": str(add(int(case["a"]), int(case["b"])))})
        else:
            outputs.append(run_buffer(case))
assert libc.munmap(address, size) == 0
print(json.dumps(outputs))
