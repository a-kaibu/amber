import argparse
import json
import platform
import random
import sys
import zlib
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from p0 import ROOT, cli, execute, sidecar, write

EXAMPLES = ROOT / "examples"
LOCK = EXAMPLES / "png-zlib-contract-set.json"
CORPUS = EXAMPLES / "png-zlib-corpus.json"
SOURCE = EXAMPLES / "png-zlib.amber"
SOURCE_LOCK = ROOT / "tests" / "png-zlib.amber.lock"
CAP = 64
EXPECTED_OBLIGATIONS = {"x86-64-linux": 12642, "wasm32-core": 12641}
EXPECTED_BITVECTORS = 995
EXPECTED_ZLIB2_VALID_NODES = 1777
EXPECTED_SPLIT_VALID_NODES = 1812
EXPECTED_ZLIB3_VALID_NODES = 2081
EXPECTED_ZLIB4_VALID_NODES = 1855
EXPECTED_IMAGE_VALID_NODES = 2124
EXPECTED_IMAGE_FILTER1_VALID_NODES = 2124
EXPECTED_IMAGE_FILTER3_VALID_NODES = 2125
EXPECTED_IMAGE_FILTER2_ROWS2_VALID_NODES = 2129
EXPECTED_IMAGE_SUB_UP_ROWS2_VALID_NODES = 2129
EXPECTED_IMAGE_SUB_AVG_ROWS2_VALID_NODES = 2129
EXPECTED_IMAGE_UP_PAETH_ROWS2_VALID_NODES = 2130
EXPECTED_IMAGE_SUB_PAETH_ROWS2_VALID_NODES = 2130
EXPECTED_IMAGE_UP_AVG_ROWS2_VALID_NODES = 2129
EXPECTED_IMAGE_AVG_PAETH_ROWS2_VALID_NODES = 2130
EXPECTED_IMAGE_SUB_SUB_ROWS2_VALID_NODES = 2129
EXPECTED_IMAGE_AVG_AVG_ROWS2_VALID_NODES = 2129
EXPECTED_IMAGE_PAETH_PAETH_ROWS2_VALID_NODES = 2130
EXPECTED_IMAGE_UP_SUB_ROWS2_VALID_NODES = 2129
EXPECTED_IMAGE_AVG_SUB_ROWS2_VALID_NODES = 2129
EXPECTED_IMAGE_AVG_UP_ROWS2_VALID_NODES = 2129
EXPECTED_IMAGE_PAETH_SUB_ROWS2_VALID_NODES = 2130
EXPECTED_IMAGE_PAETH_UP_ROWS2_VALID_NODES = 2130
EXPECTED_IMAGE_PAETH_AVG_ROWS2_VALID_NODES = 2130
EXPECTED_VALID_OPCODES = [1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12]


def cli_replay(*arguments):
    # Fifteen-megabyte PNG/zlib proofs can take more than the shared 20-second
    # subprocess default to replay on Windows, even though the replay itself is
    # deterministic and completes successfully.
    return cli(*arguments, timeout=60)


def checksum(path):
    import hashlib
    return hashlib.sha256(path.read_bytes()).hexdigest()


def png_row(rng, length, mutate=None):
    n = length - 23
    stream_len = 11 + n
    source = list(rng.randbytes(CAP))
    prior = list(rng.randbytes(CAP))
    payload = list(rng.randbytes(n))
    source[:4] = [0, 0, 0, stream_len]
    source[4:8] = [0x49, 0x44, 0x41, 0x54]
    source[8:15] = [0x78, 1, 1, n, 0, 0xff - n, 0xff]
    source[15:15 + n] = payload
    a = 1 + sum(payload)
    b = sum((1 + sum(payload[:index + 1])) for index in range(n))
    source[15 + n:19 + n] = [(b >> 8) & 255, b & 255, (a >> 8) & 255, a & 255]

    def refresh_crc():
        crc = zlib.crc32(bytes(source[4:8 + stream_len])) & 0xffffffff
        source[8 + stream_len:12 + stream_len] = list(crc.to_bytes(4, "big"))

    refresh_crc()
    if mutate is not None:
        if mutate == "length-high":
            source[0] ^= 1
        elif mutate == "length-mid":
            source[1] ^= 1
        elif mutate == "length-low":
            source[3] ^= 1
        elif mutate == "length-relation":
            source[3] = n
        elif mutate == "type-I":
            source[4] ^= 1
        elif mutate == "type-D":
            source[5] ^= 1
        elif mutate == "type-A":
            source[6] ^= 1
        elif mutate == "type-T":
            source[7] ^= 1
        elif mutate == "crc-0":
            source[8 + stream_len] ^= 1
        elif mutate == "crc-1":
            source[9 + stream_len] ^= 1
        elif mutate == "crc-2":
            source[10 + stream_len] ^= 1
        elif mutate == "crc-3":
            source[11 + stream_len] ^= 1
        elif mutate == "zlib-cmf":
            source[8] ^= 1
            refresh_crc()
        elif mutate == "zlib-flg":
            source[9] ^= 1
            refresh_crc()
        elif mutate == "stored-final":
            source[10] ^= 1
            refresh_crc()
        elif mutate == "stored-len":
            source[11] ^= 1
            refresh_crc()
        elif mutate == "stored-nlen":
            source[13] ^= 1
            refresh_crc()
        elif mutate == "adler-0":
            source[15 + n] ^= 1
            refresh_crc()
        elif mutate == "adler-3":
            source[18 + n] ^= 1
            refresh_crc()
        elif mutate == "payload-zlib":
            source[15] ^= 1
            refresh_crc()
        elif mutate == "length-zlib-relation":
            source[11] = (n + 1) & 255
            source[13] = 0xff - source[11]
            refresh_crc()
        else:
            raise AssertionError(mutate)
    return {
        "input": "png_zlib", "len": length, "src": 1024, "dst": 2048,
        "source": source, "prior_output": prior,
    }


def png2_row(rng, length, mutate=None):
    n = length - 36
    stream_len = 24 + n
    source = list(rng.randbytes(CAP))
    prior = list(rng.randbytes(CAP))
    payload = list(rng.randbytes(8 + n))
    source[:4] = [0, 0, 0, stream_len]
    source[4:8] = [0x49, 0x44, 0x41, 0x54]
    source[8:15] = [0x78, 1, 0, 8, 0, 0xf7, 0xff]
    source[15:23] = payload[:8]
    source[23:28] = [1, n, 0, 0xff - n, 0xff]
    source[28:28 + n] = payload[8:]
    a = 1
    b = 0
    for byte in payload:
        a += byte
        b += a
    source[28 + n:32 + n] = [(b >> 8) & 255, b & 255, (a >> 8) & 255, a & 255]
    def refresh_crc():
        crc = zlib.crc32(bytes(source[4:8 + stream_len])) & 0xffffffff
        source[8 + stream_len:12 + stream_len] = list(crc.to_bytes(4, "big"))
    refresh_crc()
    if mutate is not None:
        positions = {
            "length-high": 0, "length-mid": 1, "length-low": 3,
            "type-I": 4, "type-D": 5, "type-A": 6, "type-T": 7,
            "crc-0": 8 + stream_len, "crc-1": 9 + stream_len,
            "crc-2": 10 + stream_len, "crc-3": 11 + stream_len,
            "zlib-cmf": 8, "zlib-flg": 9,
            "first-final": 10, "first-len-low": 11, "first-len-high": 12,
            "first-nlen-low": 13, "first-nlen-high": 14,
            "second-final": 23, "second-len": 24, "second-len-zero": 25,
            "second-nlen-low": 26, "second-nlen-high": 27,
            "adler-0": 28 + n, "adler-1": 29 + n,
            "adler-2": 30 + n, "adler-3": 31 + n,
            "payload-first": 15, "payload-second": 28,
        }
        if mutate == "length-relation":
            source[3] = n
        elif mutate == "length-zlib-relation":
            source[24] = (n + 1) & 255
            source[26] = 0xff - source[24]
        elif mutate in positions:
            if mutate == "payload-second" and n == 0:
                raise AssertionError("payload-second requires a nonempty final block")
            source[positions[mutate]] ^= 1
        else:
            raise AssertionError(mutate)
        if not mutate.startswith("crc-"):
            refresh_crc()
    return {"input":"png_zlib2","len":length,"src":1024,"dst":2048,"source":source,"prior_output":prior}


def pngsplit_row(rng, length, mutate=None):
    n = length - 35
    second_len = 3 + n
    source = list(rng.randbytes(CAP))
    prior = list(rng.randbytes(CAP))
    payload = list(rng.randbytes(n))
    stream = [0x78, 1, 1, n, 0, 0xff - n, 0xff] + payload
    a = 1
    b = 0
    for byte in payload:
        a += byte
        b += a
    stream += [(b >> 8) & 255, b & 255, (a >> 8) & 255, a & 255]
    assert len(stream) == 11 + n
    source[:4] = [0, 0, 0, 8]
    source[4:8] = [0x49, 0x44, 0x41, 0x54]
    source[8:16] = stream[:8]
    source[20:24] = [0, 0, 0, second_len]
    source[24:28] = [0x49, 0x44, 0x41, 0x54]
    source[28:28 + second_len] = stream[8:]

    def refresh_crc1():
        crc = zlib.crc32(bytes(source[4:16])) & 0xffffffff
        source[16:20] = list(crc.to_bytes(4, "big"))

    def refresh_crc2():
        crc = zlib.crc32(bytes(source[24:31 + n])) & 0xffffffff
        source[31 + n:35 + n] = list(crc.to_bytes(4, "big"))

    def refresh_crcs():
        refresh_crc1()
        refresh_crc2()

    refresh_crcs()
    if mutate is not None:
        positions = {
            "length1-high": 0, "length1-mid": 1, "length1-low": 3,
            "type1-I": 4, "type1-D": 5, "type1-A": 6, "type1-T": 7,
            "crc1-0": 16, "crc1-1": 17, "crc1-2": 18, "crc1-3": 19,
            "length2-high": 20, "length2-mid": 21, "length2-low": 23,
            "type2-I": 24, "type2-D": 25, "type2-A": 26, "type2-T": 27,
            "crc2-0": 31 + n, "crc2-1": 32 + n, "crc2-2": 33 + n, "crc2-3": 34 + n,
            "zlib-cmf": 8, "zlib-flg": 9, "stored-final": 10, "stored-len": 11,
            "stored-len-zero": 12, "stored-nlen": 13, "stored-nlen-high": 14,
            "payload-first": 15, "payload-second": 28,
            "adler-0": 27 + n, "adler-1": 28 + n,
            "adler-2": 29 + n, "adler-3": 30 + n,
        }
        if mutate == "length1-relation":
            source[3] = 7
        elif mutate == "length2-relation":
            source[23] = n
        elif mutate == "length-zlib-relation":
            source[11] = (n + 1) & 255
            source[13] = 0xff - source[11]
        elif mutate in positions:
            if mutate == "payload-second" and n < 2:
                raise AssertionError("payload-second requires at least two payload bytes")
            source[positions[mutate]] ^= 1
        else:
            raise AssertionError(mutate)
        if not mutate.startswith("crc"):
            refresh_crcs()
    return {"input":"png_zlib_split","len":length,"src":1024,"dst":2048,"source":source,"prior_output":prior}


def png3_row(rng, length, mutate=None):
    n = length - 47
    source = list(rng.randbytes(CAP)); prior = list(rng.randbytes(CAP)); payload = list(rng.randbytes(n))
    source[:4] = [0,0,0,7]; source[4:8] = [0x49,0x44,0x41,0x54]
    source[8:15] = [0x78,1,1,n,0,0xff-n,0xff]
    source[19:23] = [0,0,0,n]; source[23:27] = [0x49,0x44,0x41,0x54]
    source[27:27+n] = payload
    a=1; b=0
    for byte in payload: a += byte; b += a
    source[31+n:35+n] = [0,0,0,4]; source[35+n:39+n] = [0x49,0x44,0x41,0x54]
    source[39+n:43+n] = [(b>>8)&255,b&255,(a>>8)&255,a&255]
    def refresh():
        source[15:19] = list((zlib.crc32(bytes(source[4:15]))&0xffffffff).to_bytes(4,'big'))
        source[27+n:31+n] = list((zlib.crc32(bytes(source[23:27+n]))&0xffffffff).to_bytes(4,'big'))
        source[43+n:47+n] = list((zlib.crc32(bytes(source[35+n:43+n]))&0xffffffff).to_bytes(4,'big'))
    refresh()
    if mutate is not None:
        positions={"length1-high":0,"type1-I":4,"crc1-0":15,"length2-low":22,"type2-T":26,"crc2-3":30+n,"length3-low":34+n,"type3-A":37+n,"crc3-0":43+n,"zlib-cmf":8,"zlib-flg":9,"stored-final":10,"stored-len":11,"stored-nlen":13,"adler-0":39+n,"adler-3":42+n,"payload":27}
        if mutate == "length1-relation": source[3]=6
        elif mutate == "length2-relation": source[22]=(n+1)&255
        elif mutate == "length3-relation": source[34+n]=3
        elif mutate == "length-zlib-relation": source[11]=(n+1)&255; source[13]=0xff-source[11]
        elif mutate in positions:
            if mutate == "payload" and n == 0: raise AssertionError("payload requires nonzero length")
            source[positions[mutate]] ^= 1
        else: raise AssertionError(mutate)
        if not mutate.startswith("crc"): refresh()
    return {"input":"png_zlib3","len":length,"src":1024,"dst":2048,"source":source,"prior_output":prior}


def png4_row(rng, length, mutate=None):
    n = length - 59
    source = list(rng.randbytes(CAP)); prior = list(rng.randbytes(CAP)); payload = list(rng.randbytes(n))
    source[:4] = [0,0,0,7]; source[4:8] = [0x49,0x44,0x41,0x54]
    source[8:15] = [0x78,1,1,n,0,0xff-n,0xff]
    source[19:23] = [0,0,0,1]; source[23:27] = [0x49,0x44,0x41,0x54]; source[27] = payload[0]
    source[32:36] = [0,0,0,n-1]; source[36:40] = [0x49,0x44,0x41,0x54]
    source[40:39+n] = payload[1:]
    a=1; b=0
    for byte in payload: a += byte; b += a
    source[43+n:47+n] = [0,0,0,4]; source[47+n:51+n] = [0x49,0x44,0x41,0x54]
    source[51+n:55+n] = [(b>>8)&255,b&255,(a>>8)&255,a&255]
    def refresh():
        source[15:19] = list((zlib.crc32(bytes(source[4:15]))&0xffffffff).to_bytes(4,'big'))
        source[28:32] = list((zlib.crc32(bytes(source[23:28]))&0xffffffff).to_bytes(4,'big'))
        source[39+n:43+n] = list((zlib.crc32(bytes(source[36:39+n]))&0xffffffff).to_bytes(4,'big'))
        source[55+n:59+n] = list((zlib.crc32(bytes(source[47+n:55+n]))&0xffffffff).to_bytes(4,'big'))
    refresh()
    if mutate is not None:
        positions={"length1-high":0,"type1-I":4,"crc1-0":15,"length2-low":22,"type2-T":26,"crc2-3":31,"length3-low":35,"type3-A":38,"crc3-0":39+n,"length4-low":46+n,"type4-D":48+n,"crc4-3":58+n,"zlib-cmf":8,"zlib-flg":9,"stored-final":10,"stored-len":11,"stored-nlen":13,"adler-0":51+n,"adler-3":54+n,"payload-first":27,"payload-third":40}
        if mutate == "length1-relation": source[3]=6
        elif mutate == "length2-relation": source[22]=0
        elif mutate == "length3-relation": source[35]=n
        elif mutate == "length4-relation": source[46+n]=3
        elif mutate == "length-zlib-relation": source[11]=(n+1)&255; source[13]=0xff-source[11]
        elif mutate in positions:
            if mutate == "payload-third" and n < 2: raise AssertionError("payload-third requires n >= 2")
            source[positions[mutate]] ^= 1
        else: raise AssertionError(mutate)
        if not mutate.startswith("crc"): refresh()
    return {"input":"png_zlib4","len":length,"src":1024,"dst":2048,"source":source,"prior_output":prior}


def pngimage_row(rng, length, mutate=None):
    n = length - 56
    source = list(rng.randbytes(CAP)); prior = list(rng.randbytes(CAP)); pixels = list(rng.randbytes(n - 1))
    source[:8] = [0x89,0x50,0x4e,0x47,0x0d,0x0a,0x1a,0x0a]
    source[8:12] = [0,0,0,13]; source[12:16] = [0x49,0x48,0x44,0x52]
    source[16:29] = [0,0,0,n-1,0,0,0,1,8,0,0,0,0]
    source[33:37] = [0,0,0,11+n]; source[37:41] = [0x49,0x44,0x41,0x54]
    source[41:48] = [0x78,1,1,n,0,0xff-n,0xff]
    source[48] = 0; source[49:48+n] = pixels
    payload = source[48:48+n]
    a=1; b=0
    for byte in payload: a += byte; b += a
    source[48+n:52+n] = [(b>>8)&255,b&255,(a>>8)&255,a&255]
    def refresh_ihdr():
        source[29:33] = list((zlib.crc32(bytes(source[12:29]))&0xffffffff).to_bytes(4,'big'))
    def refresh_idat():
        source[52+n:56+n] = list((zlib.crc32(bytes(source[37:52+n]))&0xffffffff).to_bytes(4,'big'))
    refresh_ihdr(); refresh_idat()
    if mutate is not None:
        positions={"signature-0":0,"signature-7":7,"ihdr-length-low":11,"ihdr-type-I":12,"ihdr-type-H":13,"ihdr-type-D":14,"ihdr-type-R":15,"width-high":16,"width-low":19,"height-low":23,"bitdepth":24,"color-type":25,"compression":26,"filter-method":27,"interlace":28,"ihdr-crc-0":29,"ihdr-crc-3":32,"idat-length-low":36,"idat-type-I":37,"idat-type-T":40,"idat-crc-0":52+n,"idat-crc-3":55+n,"zlib-cmf":41,"zlib-flg":42,"stored-final":43,"stored-len":44,"stored-nlen":46,"scanline-filter":48,"adler-0":48+n,"adler-3":51+n,"pixel":49}
        if mutate == "ihdr-length-relation": source[11]=12
        elif mutate == "width-relation": source[19]=n
        elif mutate == "idat-length-relation": source[36]=11+n+1
        elif mutate == "length-zlib-relation": source[44]=(n+1)&255; source[46]=0xff-source[44]
        elif mutate in positions:
            if mutate == "pixel" and n < 2: raise AssertionError("pixel requires n >= 2")
            source[positions[mutate]] ^= 1
        else: raise AssertionError(mutate)
        if mutate.startswith(("signature","ihdr-length","ihdr-type","width","height","bitdepth","color-type","compression","filter-method","interlace")):
            refresh_ihdr()
        if not mutate.startswith("ihdr-crc"):
            # Keep the IDAT checksum well-formed except when the checksum itself
            # is the mutation target, so each row isolates the intended check.
            if not mutate.startswith("idat-crc"):
                refresh_idat()
    return {"input":"png_image_zlib","len":length,"src":1024,"dst":2048,"source":source,"prior_output":prior}

def pngimagefilter1_row(rng, length, mutate=None):
    n = length - 56
    source = list(rng.randbytes(CAP)); prior = list(rng.randbytes(CAP)); pixels = list(rng.randbytes(n - 1))
    residuals=[]; left=0
    for pixel in pixels:
        residuals.append((pixel-left)&255); left=pixel
    source[:8] = [0x89,0x50,0x4e,0x47,0x0d,0x0a,0x1a,0x0a]
    source[8:12] = [0,0,0,13]; source[12:16] = [0x49,0x48,0x44,0x52]
    source[16:29] = [0,0,0,n-1,0,0,0,1,8,0,0,0,0]
    source[33:37] = [0,0,0,11+n]; source[37:41] = [0x49,0x44,0x41,0x54]
    source[41:48] = [0x78,1,1,n,0,0xff-n,0xff]
    source[48] = 1; source[49:48+n] = residuals
    payload = source[48:48+n]
    a=1; b=0
    for byte in payload: a += byte; b += a
    source[48+n:52+n] = [(b>>8)&255,b&255,(a>>8)&255,a&255]
    def refresh_ihdr():
        source[29:33] = list((zlib.crc32(bytes(source[12:29]))&0xffffffff).to_bytes(4,'big'))
    def refresh_idat():
        source[52+n:56+n] = list((zlib.crc32(bytes(source[37:52+n]))&0xffffffff).to_bytes(4,'big'))
    refresh_ihdr(); refresh_idat()
    if mutate is not None:
        positions={"signature-0":0,"signature-7":7,"ihdr-length-low":11,"ihdr-type-I":12,"ihdr-type-H":13,"ihdr-type-D":14,"ihdr-type-R":15,"width-high":16,"width-low":19,"height-low":23,"bitdepth":24,"color-type":25,"compression":26,"filter-method":27,"interlace":28,"ihdr-crc-0":29,"ihdr-crc-3":32,"idat-length-low":36,"idat-type-I":37,"idat-type-T":40,"idat-crc-0":52+n,"idat-crc-3":55+n,"zlib-cmf":41,"zlib-flg":42,"stored-final":43,"stored-len":44,"stored-nlen":46,"scanline-filter":48,"adler-0":48+n,"adler-3":51+n,"pixel":49}
        if mutate == "ihdr-length-relation": source[11]=12
        elif mutate == "width-relation": source[19]=n
        elif mutate == "idat-length-relation": source[36]=11+n+1
        elif mutate == "length-zlib-relation": source[44]=(n+1)&255; source[46]=0xff-source[44]
        elif mutate in positions:
            if mutate == "pixel" and n < 2: raise AssertionError("pixel requires n >= 2")
            source[positions[mutate]] ^= 1
        else: raise AssertionError(mutate)
        if mutate.startswith(("signature","ihdr-length","ihdr-type","width","height","bitdepth","color-type","compression","filter-method","interlace")):
            refresh_ihdr()
        if not mutate.startswith(("ihdr-crc","idat-crc")):
            refresh_idat()
    return {"input":"png_image_filter1_zlib","len":length,"src":1024,"dst":2048,"source":source,"prior_output":prior}


def pngimagefilter3_row(rng, length, mutate=None):
    n = length - 56
    source = list(rng.randbytes(CAP)); prior = list(rng.randbytes(CAP)); pixels = list(rng.randbytes(n - 1))
    residuals=[]; left=0
    for pixel in pixels:
        residuals.append((pixel-(left//2))&255); left=pixel
    source[:8] = [0x89,0x50,0x4e,0x47,0x0d,0x0a,0x1a,0x0a]
    source[8:12] = [0,0,0,13]; source[12:16] = [0x49,0x48,0x44,0x52]
    source[16:29] = [0,0,0,n-1,0,0,0,1,8,0,0,0,0]
    source[33:37] = [0,0,0,11+n]; source[37:41] = [0x49,0x44,0x41,0x54]
    source[41:48] = [0x78,1,1,n,0,0xff-n,0xff]
    source[48] = 3; source[49:48+n] = residuals
    payload = source[48:48+n]
    a=1; b=0
    for byte in payload: a += byte; b += a
    source[48+n:52+n] = [(b>>8)&255,b&255,(a>>8)&255,a&255]
    def refresh_ihdr():
        source[29:33] = list((zlib.crc32(bytes(source[12:29]))&0xffffffff).to_bytes(4,'big'))
    def refresh_idat():
        source[52+n:56+n] = list((zlib.crc32(bytes(source[37:52+n]))&0xffffffff).to_bytes(4,'big'))
    refresh_ihdr(); refresh_idat()
    if mutate is not None:
        positions={"signature-0":0,"signature-7":7,"ihdr-length-low":11,"ihdr-type-I":12,"ihdr-type-H":13,"ihdr-type-D":14,"ihdr-type-R":15,"width-high":16,"width-low":19,"height-low":23,"bitdepth":24,"color-type":25,"compression":26,"filter-method":27,"interlace":28,"ihdr-crc-0":29,"ihdr-crc-3":32,"idat-length-low":36,"idat-type-I":37,"idat-type-T":40,"idat-crc-0":52+n,"idat-crc-3":55+n,"zlib-cmf":41,"zlib-flg":42,"stored-final":43,"stored-len":44,"stored-nlen":46,"scanline-filter":48,"adler-0":48+n,"adler-3":51+n,"pixel":49}
        if mutate == "ihdr-length-relation": source[11]=12
        elif mutate == "width-relation": source[19]=n
        elif mutate == "idat-length-relation": source[36]=11+n+1
        elif mutate == "length-zlib-relation": source[44]=(n+1)&255; source[46]=0xff-source[44]
        elif mutate in positions:
            if mutate == "pixel" and n < 2: raise AssertionError("pixel requires n >= 2")
            source[positions[mutate]] ^= 1
        else: raise AssertionError(mutate)
        if mutate.startswith(("signature","ihdr-length","ihdr-type","width","height","bitdepth","color-type","compression","filter-method","interlace")):
            refresh_ihdr()
        if not mutate.startswith(("ihdr-crc","idat-crc")):
            refresh_idat()
    return {"input":"png_image_filter3_zlib","len":length,"src":1024,"dst":2048,"source":source,"prior_output":prior}


def pngimagefilter2rows2_row(rng, length, mutate=None):
    n = length - 56
    source = list(rng.randbytes(CAP)); prior = list(rng.randbytes(CAP)); width=(n-2)//2; pixels = list(rng.randbytes(2*width))
    residuals=[]
    for pixel in pixels[:width]:
        residuals.append(pixel)
    for index in range(width):
        residuals.append((pixels[width+index]-pixels[index])&255)
    source[:8] = [0x89,0x50,0x4e,0x47,0x0d,0x0a,0x1a,0x0a]
    source[8:12] = [0,0,0,13]; source[12:16] = [0x49,0x48,0x44,0x52]
    source[16:29] = [0,0,0,width,0,0,0,2,8,0,0,0,0]
    source[33:37] = [0,0,0,11+n]; source[37:41] = [0x49,0x44,0x41,0x54]
    source[41:48] = [0x78,1,1,n,0,0xff-n,0xff]
    source[48] = 2; source[49:49+width] = residuals[:width]; source[49+width] = 2; source[50+width:48+n] = residuals[width:] + [0] * (n - (2 * width + 2))
    payload = source[48:48+n]
    a=1; b=0
    for byte in payload: a += byte; b += a
    source[48+n:52+n] = [(b>>8)&255,b&255,(a>>8)&255,a&255]
    def refresh_ihdr():
        source[29:33] = list((zlib.crc32(bytes(source[12:29]))&0xffffffff).to_bytes(4,'big'))
    def refresh_idat():
        source[52+n:56+n] = list((zlib.crc32(bytes(source[37:52+n]))&0xffffffff).to_bytes(4,'big'))
    refresh_ihdr(); refresh_idat()
    if mutate is not None:
        positions={"signature-0":0,"signature-7":7,"ihdr-length-low":11,"ihdr-type-I":12,"ihdr-type-H":13,"ihdr-type-D":14,"ihdr-type-R":15,"width-high":16,"width-low":19,"height-low":23,"bitdepth":24,"color-type":25,"compression":26,"filter-method":27,"interlace":28,"ihdr-crc-0":29,"ihdr-crc-3":32,"idat-length-low":36,"idat-type-I":37,"idat-type-T":40,"idat-crc-0":52+n,"idat-crc-3":55+n,"zlib-cmf":41,"zlib-flg":42,"stored-final":43,"stored-len":44,"stored-nlen":46,"scanline-filter":48,"row1-filter":49+width,"adler-0":48+n,"adler-3":51+n,"pixel":49}
        if mutate == "ihdr-length-relation": source[11]=12
        elif mutate == "width-relation": source[19]=n
        elif mutate == "idat-length-relation": source[36]=11+n+1
        elif mutate == "length-zlib-relation": source[44]=(n+1)&255; source[46]=0xff-source[44]
        elif mutate in positions:
            if mutate == "pixel" and n < 2: raise AssertionError("pixel requires n >= 2")
            source[positions[mutate]] ^= 1
        else: raise AssertionError(mutate)
        if mutate.startswith(("signature","ihdr-length","ihdr-type","width","height","bitdepth","color-type","compression","filter-method","interlace")):
            refresh_ihdr()
        if not mutate.startswith(("ihdr-crc","idat-crc")):
            refresh_idat()
    return {"input":"png_image_filter2_rows2_zlib","len":length,"src":1024,"dst":2048,"source":source,"prior_output":prior}



def pngimagesubuprows2_row(rng, length, mutate=None):
    n = length - 56
    source = list(rng.randbytes(CAP)); prior = list(rng.randbytes(CAP)); width=(n-2)//2; pixels = list(rng.randbytes(2*width))
    residuals=[]
    left=0
    for pixel in pixels[:width]:
        residuals.append((pixel-left)&255); left=pixel
    for index in range(width):
        residuals.append((pixels[width+index]-pixels[index])&255)
    source[:8] = [0x89,0x50,0x4e,0x47,0x0d,0x0a,0x1a,0x0a]
    source[8:12] = [0,0,0,13]; source[12:16] = [0x49,0x48,0x44,0x52]
    source[16:29] = [0,0,0,width,0,0,0,2,8,0,0,0,0]
    source[33:37] = [0,0,0,11+n]; source[37:41] = [0x49,0x44,0x41,0x54]
    source[41:48] = [0x78,1,1,n,0,0xff-n,0xff]
    source[48] = 1; source[49:49+width] = residuals[:width]; source[49+width] = 2; source[50+width:48+n] = residuals[width:] + [0] * (n - (2 * width + 2))
    payload = source[48:48+n]
    a=1; b=0
    for byte in payload: a += byte; b += a
    source[48+n:52+n] = [(b>>8)&255,b&255,(a>>8)&255,a&255]
    def refresh_ihdr():
        source[29:33] = list((zlib.crc32(bytes(source[12:29]))&0xffffffff).to_bytes(4,'big'))
    def refresh_idat():
        source[52+n:56+n] = list((zlib.crc32(bytes(source[37:52+n]))&0xffffffff).to_bytes(4,'big'))
    refresh_ihdr(); refresh_idat()
    if mutate is not None:
        positions={"signature-0":0,"signature-7":7,"ihdr-length-low":11,"ihdr-type-I":12,"ihdr-type-H":13,"ihdr-type-D":14,"ihdr-type-R":15,"width-high":16,"width-low":19,"height-low":23,"bitdepth":24,"color-type":25,"compression":26,"filter-method":27,"interlace":28,"ihdr-crc-0":29,"ihdr-crc-3":32,"idat-length-low":36,"idat-type-I":37,"idat-type-T":40,"idat-crc-0":52+n,"idat-crc-3":55+n,"zlib-cmf":41,"zlib-flg":42,"stored-final":43,"stored-len":44,"stored-nlen":46,"scanline-filter":48,"row1-filter":49+width,"adler-0":48+n,"adler-3":51+n,"pixel":49}
        if mutate == "ihdr-length-relation": source[11]=12
        elif mutate == "width-relation": source[19]=n
        elif mutate == "idat-length-relation": source[36]=11+n+1
        elif mutate == "length-zlib-relation": source[44]=(n+1)&255; source[46]=0xff-source[44]
        elif mutate in positions:
            if mutate == "pixel" and n < 2: raise AssertionError("pixel requires n >= 2")
            source[positions[mutate]] ^= 1
        else: raise AssertionError(mutate)
        if mutate.startswith(("signature","ihdr-length","ihdr-type","width","height","bitdepth","color-type","compression","filter-method","interlace")):
            refresh_ihdr()
        if not mutate.startswith(("ihdr-crc","idat-crc")):
            refresh_idat()
    return {"input":"png_image_sub_up_rows2_zlib","len":length,"src":1024,"dst":2048,"source":source,"prior_output":prior}



def pngimagesubavgrows2_row(rng, length, mutate=None):
    n = length - 56
    source = list(rng.randbytes(CAP)); prior = list(rng.randbytes(CAP)); width=(n-2)//2; pixels = list(rng.randbytes(2*width))
    residuals=[]
    left=0
    for pixel in pixels[:width]:
        residuals.append((pixel-left)&255); left=pixel
    left=0
    for index in range(width):
        predictor=(left+pixels[index])//2
        residuals.append((pixels[width+index]-predictor)&255)
        left=pixels[width+index]
    source[:8] = [0x89,0x50,0x4e,0x47,0x0d,0x0a,0x1a,0x0a]
    source[8:12] = [0,0,0,13]; source[12:16] = [0x49,0x48,0x44,0x52]
    source[16:29] = [0,0,0,width,0,0,0,2,8,0,0,0,0]
    source[33:37] = [0,0,0,11+n]; source[37:41] = [0x49,0x44,0x41,0x54]
    source[41:48] = [0x78,1,1,n,0,0xff-n,0xff]
    source[48] = 1; source[49:49+width] = residuals[:width]; source[49+width] = 3; source[50+width:48+n] = residuals[width:] + [0] * (n - (2 * width + 2))
    payload = source[48:48+n]
    a=1; b=0
    for byte in payload: a += byte; b += a
    source[48+n:52+n] = [(b>>8)&255,b&255,(a>>8)&255,a&255]
    def refresh_ihdr():
        source[29:33] = list((zlib.crc32(bytes(source[12:29]))&0xffffffff).to_bytes(4,'big'))
    def refresh_idat():
        source[52+n:56+n] = list((zlib.crc32(bytes(source[37:52+n]))&0xffffffff).to_bytes(4,'big'))
    refresh_ihdr(); refresh_idat()
    if mutate is not None:
        positions={"signature-0":0,"signature-7":7,"ihdr-length-low":11,"ihdr-type-I":12,"ihdr-type-H":13,"ihdr-type-D":14,"ihdr-type-R":15,"width-high":16,"width-low":19,"height-low":23,"bitdepth":24,"color-type":25,"compression":26,"filter-method":27,"interlace":28,"ihdr-crc-0":29,"ihdr-crc-3":32,"idat-length-low":36,"idat-type-I":37,"idat-type-T":40,"idat-crc-0":52+n,"idat-crc-3":55+n,"zlib-cmf":41,"zlib-flg":42,"stored-final":43,"stored-len":44,"stored-nlen":46,"scanline-filter":48,"row1-filter":49+width,"adler-0":48+n,"adler-3":51+n,"pixel":49}
        if mutate == "ihdr-length-relation": source[11]=12
        elif mutate == "width-relation": source[19]=n
        elif mutate == "idat-length-relation": source[36]=11+n+1
        elif mutate == "length-zlib-relation": source[44]=(n+1)&255; source[46]=0xff-source[44]
        elif mutate in positions:
            if mutate == "pixel" and n < 2: raise AssertionError("pixel requires n >= 2")
            source[positions[mutate]] ^= 1
        else: raise AssertionError(mutate)
        if mutate.startswith(("signature","ihdr-length","ihdr-type","width","height","bitdepth","color-type","compression","filter-method","interlace")):
            refresh_ihdr()
        if not mutate.startswith(("ihdr-crc","idat-crc")):
            refresh_idat()
    return {"input":"png_image_sub_avg_rows2_zlib","len":length,"src":1024,"dst":2048,"source":source,"prior_output":prior}



def pngimageuppaethrows2_row(rng, length, mutate=None):
    n = length - 56
    source = list(rng.randbytes(CAP)); prior = list(rng.randbytes(CAP)); width=(n-2)//2; pixels = list(rng.randbytes(2*width))
    def paeth(a,b,c):
        p=a+b-c; pa=abs(p-a); pb=abs(p-b); pc=abs(p-c)
        return a if pa<=pb and pa<=pc else (b if pb<=pc else c)
    residuals=list(pixels[:width])
    left=0
    for index in range(width):
        predictor=paeth(left,pixels[index],pixels[index-1] if index else 0)
        residuals.append((pixels[width+index]-predictor)&255)
        left=pixels[width+index]
    source[:8] = [0x89,0x50,0x4e,0x47,0x0d,0x0a,0x1a,0x0a]
    source[8:12] = [0,0,0,13]; source[12:16] = [0x49,0x48,0x44,0x52]
    source[16:29] = [0,0,0,width,0,0,0,2,8,0,0,0,0]
    source[33:37] = [0,0,0,11+n]; source[37:41] = [0x49,0x44,0x41,0x54]
    source[41:48] = [0x78,1,1,n,0,0xff-n,0xff]
    source[48] = 2; source[49:49+width] = residuals[:width]; source[49+width] = 4; source[50+width:48+n] = residuals[width:] + [0] * (n - (2 * width + 2))
    payload = source[48:48+n]
    a=1; b=0
    for byte in payload: a += byte; b += a
    source[48+n:52+n] = [(b>>8)&255,b&255,(a>>8)&255,a&255]
    def refresh_ihdr():
        source[29:33] = list((zlib.crc32(bytes(source[12:29]))&0xffffffff).to_bytes(4,'big'))
    def refresh_idat():
        source[52+n:56+n] = list((zlib.crc32(bytes(source[37:52+n]))&0xffffffff).to_bytes(4,'big'))
    refresh_ihdr(); refresh_idat()
    if mutate is not None:
        positions={"signature-0":0,"signature-7":7,"ihdr-length-low":11,"ihdr-type-I":12,"ihdr-type-H":13,"ihdr-type-D":14,"ihdr-type-R":15,"width-high":16,"width-low":19,"height-low":23,"bitdepth":24,"color-type":25,"compression":26,"filter-method":27,"interlace":28,"ihdr-crc-0":29,"ihdr-crc-3":32,"idat-length-low":36,"idat-type-I":37,"idat-type-T":40,"idat-crc-0":52+n,"idat-crc-3":55+n,"zlib-cmf":41,"zlib-flg":42,"stored-final":43,"stored-len":44,"stored-nlen":46,"scanline-filter":48,"row1-filter":49+width,"adler-0":48+n,"adler-3":51+n,"pixel":49}
        if mutate == "ihdr-length-relation": source[11]=12
        elif mutate == "width-relation": source[19]=n
        elif mutate == "idat-length-relation": source[36]=11+n+1
        elif mutate == "length-zlib-relation": source[44]=(n+1)&255; source[46]=0xff-source[44]
        elif mutate in positions:
            if mutate == "pixel" and n < 2: raise AssertionError("pixel requires n >= 2")
            source[positions[mutate]] ^= 1
        else: raise AssertionError(mutate)
        if mutate.startswith(("signature","ihdr-length","ihdr-type","width","height","bitdepth","color-type","compression","filter-method","interlace")):
            refresh_ihdr()
        if not mutate.startswith(("ihdr-crc","idat-crc")):
            refresh_idat()
    return {"input":"png_image_up_paeth_rows2_zlib","len":length,"src":1024,"dst":2048,"source":source,"prior_output":prior}



def pngimagesubpaethrows2_row(rng, length, mutate=None):
    n = length - 56
    source = list(rng.randbytes(CAP)); prior = list(rng.randbytes(CAP)); width=(n-2)//2; pixels = list(rng.randbytes(2*width))
    def paeth(a,b,c):
        p=a+b-c; pa=abs(p-a); pb=abs(p-b); pc=abs(p-c)
        return a if pa<=pb and pa<=pc else (b if pb<=pc else c)
    residuals=[]
    left=0
    for pixel in pixels[:width]:
        residuals.append((pixel-left)&255); left=pixel
    left=0
    for index in range(width):
        predictor=paeth(left,pixels[index],pixels[index-1] if index else 0)
        residuals.append((pixels[width+index]-predictor)&255)
        left=pixels[width+index]
    source[:8] = [0x89,0x50,0x4e,0x47,0x0d,0x0a,0x1a,0x0a]
    source[8:12] = [0,0,0,13]; source[12:16] = [0x49,0x48,0x44,0x52]
    source[16:29] = [0,0,0,width,0,0,0,2,8,0,0,0,0]
    source[33:37] = [0,0,0,11+n]; source[37:41] = [0x49,0x44,0x41,0x54]
    source[41:48] = [0x78,1,1,n,0,0xff-n,0xff]
    source[48] = 1; source[49:49+width] = residuals[:width]; source[49+width] = 4; source[50+width:48+n] = residuals[width:] + [0] * (n - (2 * width + 2))
    payload = source[48:48+n]
    a=1; b=0
    for byte in payload: a += byte; b += a
    source[48+n:52+n] = [(b>>8)&255,b&255,(a>>8)&255,a&255]
    def refresh_ihdr():
        source[29:33] = list((zlib.crc32(bytes(source[12:29]))&0xffffffff).to_bytes(4,'big'))
    def refresh_idat():
        source[52+n:56+n] = list((zlib.crc32(bytes(source[37:52+n]))&0xffffffff).to_bytes(4,'big'))
    refresh_ihdr(); refresh_idat()
    if mutate is not None:
        positions={"signature-0":0,"signature-7":7,"ihdr-length-low":11,"ihdr-type-I":12,"ihdr-type-H":13,"ihdr-type-D":14,"ihdr-type-R":15,"width-high":16,"width-low":19,"height-low":23,"bitdepth":24,"color-type":25,"compression":26,"filter-method":27,"interlace":28,"ihdr-crc-0":29,"ihdr-crc-3":32,"idat-length-low":36,"idat-type-I":37,"idat-type-T":40,"idat-crc-0":52+n,"idat-crc-3":55+n,"zlib-cmf":41,"zlib-flg":42,"stored-final":43,"stored-len":44,"stored-nlen":46,"scanline-filter":48,"row1-filter":49+width,"adler-0":48+n,"adler-3":51+n,"pixel":49}
        if mutate == "ihdr-length-relation": source[11]=12
        elif mutate == "width-relation": source[19]=n
        elif mutate == "idat-length-relation": source[36]=11+n+1
        elif mutate == "length-zlib-relation": source[44]=(n+1)&255; source[46]=0xff-source[44]
        elif mutate in positions:
            if mutate == "pixel" and n < 2: raise AssertionError("pixel requires n >= 2")
            source[positions[mutate]] ^= 1
        else: raise AssertionError(mutate)
        if mutate.startswith(("signature","ihdr-length","ihdr-type","width","height","bitdepth","color-type","compression","filter-method","interlace")):
            refresh_ihdr()
        if not mutate.startswith(("ihdr-crc","idat-crc")):
            refresh_idat()
    return {"input":"png_image_sub_paeth_rows2_zlib","len":length,"src":1024,"dst":2048,"source":source,"prior_output":prior}



def pngimageupavgrows2_row(rng, length, mutate=None):
    n = length - 56
    source = list(rng.randbytes(CAP)); prior = list(rng.randbytes(CAP)); width=(n-2)//2; pixels = list(rng.randbytes(2*width))
    residuals=list(pixels[:width])
    left=0
    for index in range(width):
        predictor=(left+pixels[index])//2
        residuals.append((pixels[width+index]-predictor)&255)
        left=pixels[width+index]
    source[:8] = [0x89,0x50,0x4e,0x47,0x0d,0x0a,0x1a,0x0a]
    source[8:12] = [0,0,0,13]; source[12:16] = [0x49,0x48,0x44,0x52]
    source[16:29] = [0,0,0,width,0,0,0,2,8,0,0,0,0]
    source[33:37] = [0,0,0,11+n]; source[37:41] = [0x49,0x44,0x41,0x54]
    source[41:48] = [0x78,1,1,n,0,0xff-n,0xff]
    source[48] = 2; source[49:49+width] = residuals[:width]; source[49+width] = 3; source[50+width:48+n] = residuals[width:] + [0] * (n - (2 * width + 2))
    payload = source[48:48+n]
    a=1; b=0
    for byte in payload: a += byte; b += a
    source[48+n:52+n] = [(b>>8)&255,b&255,(a>>8)&255,a&255]
    def refresh_ihdr():
        source[29:33] = list((zlib.crc32(bytes(source[12:29]))&0xffffffff).to_bytes(4,'big'))
    def refresh_idat():
        source[52+n:56+n] = list((zlib.crc32(bytes(source[37:52+n]))&0xffffffff).to_bytes(4,'big'))
    refresh_ihdr(); refresh_idat()
    if mutate is not None:
        positions={"signature-0":0,"signature-7":7,"ihdr-length-low":11,"ihdr-type-I":12,"ihdr-type-H":13,"ihdr-type-D":14,"ihdr-type-R":15,"width-high":16,"width-low":19,"height-low":23,"bitdepth":24,"color-type":25,"compression":26,"filter-method":27,"interlace":28,"ihdr-crc-0":29,"ihdr-crc-3":32,"idat-length-low":36,"idat-type-I":37,"idat-type-T":40,"idat-crc-0":52+n,"idat-crc-3":55+n,"zlib-cmf":41,"zlib-flg":42,"stored-final":43,"stored-len":44,"stored-nlen":46,"scanline-filter":48,"row1-filter":49+width,"adler-0":48+n,"adler-3":51+n,"pixel":49}
        if mutate == "ihdr-length-relation": source[11]=12
        elif mutate == "width-relation": source[19]=n
        elif mutate == "idat-length-relation": source[36]=11+n+1
        elif mutate == "length-zlib-relation": source[44]=(n+1)&255; source[46]=0xff-source[44]
        elif mutate in positions:
            if mutate == "pixel" and n < 2: raise AssertionError("pixel requires n >= 2")
            source[positions[mutate]] ^= 1
        else: raise AssertionError(mutate)
        if mutate.startswith(("signature","ihdr-length","ihdr-type","width","height","bitdepth","color-type","compression","filter-method","interlace")):
            refresh_ihdr()
        if not mutate.startswith(("ihdr-crc","idat-crc")):
            refresh_idat()
    return {"input":"png_image_up_avg_rows2_zlib","len":length,"src":1024,"dst":2048,"source":source,"prior_output":prior}



def pngimageavgpaethrows2_row(rng, length, mutate=None):
    n = length - 56
    source = list(rng.randbytes(CAP)); prior = list(rng.randbytes(CAP)); width=(n-2)//2; pixels = list(rng.randbytes(2*width))
    def paeth(a,b,c):
        p=a+b-c; pa=abs(p-a); pb=abs(p-b); pc=abs(p-c)
        return a if pa<=pb and pa<=pc else (b if pb<=pc else c)
    residuals=[pixels[0]]
    for index in range(1,width):
        residuals.append((pixels[index]-(pixels[index-1]//2))&255)
    left=0
    for index in range(width):
        predictor=paeth(left,pixels[index],pixels[index-1] if index else 0)
        residuals.append((pixels[width+index]-predictor)&255)
        left=pixels[width+index]
    source[:8] = [0x89,0x50,0x4e,0x47,0x0d,0x0a,0x1a,0x0a]
    source[8:12] = [0,0,0,13]; source[12:16] = [0x49,0x48,0x44,0x52]
    source[16:29] = [0,0,0,width,0,0,0,2,8,0,0,0,0]
    source[33:37] = [0,0,0,11+n]; source[37:41] = [0x49,0x44,0x41,0x54]
    source[41:48] = [0x78,1,1,n,0,0xff-n,0xff]
    source[48] = 3; source[49:49+width] = residuals[:width]; source[49+width] = 4; source[50+width:48+n] = residuals[width:] + [0] * (n - (2 * width + 2))
    payload = source[48:48+n]
    a=1; b=0
    for byte in payload: a += byte; b += a
    source[48+n:52+n] = [(b>>8)&255,b&255,(a>>8)&255,a&255]
    def refresh_ihdr():
        source[29:33] = list((zlib.crc32(bytes(source[12:29]))&0xffffffff).to_bytes(4,'big'))
    def refresh_idat():
        source[52+n:56+n] = list((zlib.crc32(bytes(source[37:52+n]))&0xffffffff).to_bytes(4,'big'))
    refresh_ihdr(); refresh_idat()
    if mutate is not None:
        positions={"signature-0":0,"signature-7":7,"ihdr-length-low":11,"ihdr-type-I":12,"ihdr-type-H":13,"ihdr-type-D":14,"ihdr-type-R":15,"width-high":16,"width-low":19,"height-low":23,"bitdepth":24,"color-type":25,"compression":26,"filter-method":27,"interlace":28,"ihdr-crc-0":29,"ihdr-crc-3":32,"idat-length-low":36,"idat-type-I":37,"idat-type-T":40,"idat-crc-0":52+n,"idat-crc-3":55+n,"zlib-cmf":41,"zlib-flg":42,"stored-final":43,"stored-len":44,"stored-nlen":46,"scanline-filter":48,"row1-filter":49+width,"adler-0":48+n,"adler-3":51+n,"pixel":49}
        if mutate == "ihdr-length-relation": source[11]=12
        elif mutate == "width-relation": source[19]=n
        elif mutate == "idat-length-relation": source[36]=11+n+1
        elif mutate == "length-zlib-relation": source[44]=(n+1)&255; source[46]=0xff-source[44]
        elif mutate in positions:
            if mutate == "pixel" and n < 2: raise AssertionError("pixel requires n >= 2")
            source[positions[mutate]] ^= 1
        else: raise AssertionError(mutate)
        if mutate.startswith(("signature","ihdr-length","ihdr-type","width","height","bitdepth","color-type","compression","filter-method","interlace")):
            refresh_ihdr()
        if not mutate.startswith(("ihdr-crc","idat-crc")):
            refresh_idat()
    return {"input":"png_image_avg_paeth_rows2_zlib","len":length,"src":1024,"dst":2048,"source":source,"prior_output":prior}



def pngimagesubsubrows2_row(rng, length, mutate=None):
    n = length - 56
    source = list(rng.randbytes(CAP)); prior = list(rng.randbytes(CAP)); width=(n-2)//2; pixels = list(rng.randbytes(2*width))
    residuals=[]
    left=0
    for pixel in pixels[:width]:
        residuals.append((pixel-left)&255); left=pixel
    left=0
    for index in range(width):
        residuals.append((pixels[width+index]-left)&255); left=pixels[width+index]
    source[:8] = [0x89,0x50,0x4e,0x47,0x0d,0x0a,0x1a,0x0a]
    source[8:12] = [0,0,0,13]; source[12:16] = [0x49,0x48,0x44,0x52]
    source[16:29] = [0,0,0,width,0,0,0,2,8,0,0,0,0]
    source[33:37] = [0,0,0,11+n]; source[37:41] = [0x49,0x44,0x41,0x54]
    source[41:48] = [0x78,1,1,n,0,0xff-n,0xff]
    source[48] = 1; source[49:49+width] = residuals[:width]; source[49+width] = 1; source[50+width:48+n] = residuals[width:] + [0] * (n - (2 * width + 2))
    payload = source[48:48+n]
    a=1; b=0
    for byte in payload: a += byte; b += a
    source[48+n:52+n] = [(b>>8)&255,b&255,(a>>8)&255,a&255]
    def refresh_ihdr():
        source[29:33] = list((zlib.crc32(bytes(source[12:29]))&0xffffffff).to_bytes(4,'big'))
    def refresh_idat():
        source[52+n:56+n] = list((zlib.crc32(bytes(source[37:52+n]))&0xffffffff).to_bytes(4,'big'))
    refresh_ihdr(); refresh_idat()
    if mutate is not None:
        positions={"signature-0":0,"signature-7":7,"ihdr-length-low":11,"ihdr-type-I":12,"ihdr-type-H":13,"ihdr-type-D":14,"ihdr-type-R":15,"width-high":16,"width-low":19,"height-low":23,"bitdepth":24,"color-type":25,"compression":26,"filter-method":27,"interlace":28,"ihdr-crc-0":29,"ihdr-crc-3":32,"idat-length-low":36,"idat-type-I":37,"idat-type-T":40,"idat-crc-0":52+n,"idat-crc-3":55+n,"zlib-cmf":41,"zlib-flg":42,"stored-final":43,"stored-len":44,"stored-nlen":46,"scanline-filter":48,"row1-filter":49+width,"adler-0":48+n,"adler-3":51+n,"pixel":49}
        if mutate == "ihdr-length-relation": source[11]=12
        elif mutate == "width-relation": source[19]=n
        elif mutate == "idat-length-relation": source[36]=11+n+1
        elif mutate == "length-zlib-relation": source[44]=(n+1)&255; source[46]=0xff-source[44]
        elif mutate in positions:
            if mutate == "pixel" and n < 2: raise AssertionError("pixel requires n >= 2")
            source[positions[mutate]] ^= 1
        else: raise AssertionError(mutate)
        if mutate.startswith(("signature","ihdr-length","ihdr-type","width","height","bitdepth","color-type","compression","filter-method","interlace")):
            refresh_ihdr()
        if not mutate.startswith(("ihdr-crc","idat-crc")):
            refresh_idat()
    return {"input":"png_image_sub_sub_rows2_zlib","len":length,"src":1024,"dst":2048,"source":source,"prior_output":prior}


def pngimageavgavgrows2_row(rng, length, mutate=None):
    n = length - 56
    source = list(rng.randbytes(CAP)); prior = list(rng.randbytes(CAP)); width=(n-2)//2; pixels = list(rng.randbytes(2*width))
    row0=list(pixels[:width])
    residuals=[pixels[0]]
    for index in range(1,width):
        residuals.append((pixels[index]-(pixels[index-1]//2))&255)
    left=0
    for index in range(width):
        predictor=(left+row0[index])//2
        residuals.append((pixels[width+index]-predictor)&255); left=pixels[width+index]
    source[:8] = [0x89,0x50,0x4e,0x47,0x0d,0x0a,0x1a,0x0a]
    source[8:12] = [0,0,0,13]; source[12:16] = [0x49,0x48,0x44,0x52]
    source[16:29] = [0,0,0,width,0,0,0,2,8,0,0,0,0]
    source[33:37] = [0,0,0,11+n]; source[37:41] = [0x49,0x44,0x41,0x54]
    source[41:48] = [0x78,1,1,n,0,0xff-n,0xff]
    source[48] = 3; source[49:49+width] = residuals[:width]; source[49+width] = 3; source[50+width:48+n] = residuals[width:] + [0] * (n - (2 * width + 2))
    payload = source[48:48+n]
    a=1; b=0
    for byte in payload: a += byte; b += a
    source[48+n:52+n] = [(b>>8)&255,b&255,(a>>8)&255,a&255]
    def refresh_ihdr():
        source[29:33] = list((zlib.crc32(bytes(source[12:29]))&0xffffffff).to_bytes(4,'big'))
    def refresh_idat():
        source[52+n:56+n] = list((zlib.crc32(bytes(source[37:52+n]))&0xffffffff).to_bytes(4,'big'))
    refresh_ihdr(); refresh_idat()
    if mutate is not None:
        positions={"signature-0":0,"signature-7":7,"ihdr-length-low":11,"ihdr-type-I":12,"ihdr-type-H":13,"ihdr-type-D":14,"ihdr-type-R":15,"width-high":16,"width-low":19,"height-low":23,"bitdepth":24,"color-type":25,"compression":26,"filter-method":27,"interlace":28,"ihdr-crc-0":29,"ihdr-crc-3":32,"idat-length-low":36,"idat-type-I":37,"idat-type-T":40,"idat-crc-0":52+n,"idat-crc-3":55+n,"zlib-cmf":41,"zlib-flg":42,"stored-final":43,"stored-len":44,"stored-nlen":46,"scanline-filter":48,"row1-filter":49+width,"adler-0":48+n,"adler-3":51+n,"pixel":49}
        if mutate == "ihdr-length-relation": source[11]=12
        elif mutate == "width-relation": source[19]=n
        elif mutate == "idat-length-relation": source[36]=11+n+1
        elif mutate == "length-zlib-relation": source[44]=(n+1)&255; source[46]=0xff-source[44]
        elif mutate in positions:
            if mutate == "pixel" and n < 2: raise AssertionError("pixel requires n >= 2")
            source[positions[mutate]] ^= 1
        else: raise AssertionError(mutate)
        if mutate.startswith(("signature","ihdr-length","ihdr-type","width","height","bitdepth","color-type","compression","filter-method","interlace")):
            refresh_ihdr()
        if not mutate.startswith(("ihdr-crc","idat-crc")):
            refresh_idat()
    return {"input":"png_image_avg_avg_rows2_zlib","len":length,"src":1024,"dst":2048,"source":source,"prior_output":prior}



def pngimagepaethpaethrows2_row(rng, length, mutate=None):
    n = length - 56
    source = list(rng.randbytes(CAP)); prior = list(rng.randbytes(CAP)); width=(n-2)//2; pixels = list(rng.randbytes(2*width))
    def paeth(a,b,c):
        p=a+b-c; pa=abs(p-a); pb=abs(p-b); pc=abs(p-c)
        return a if pa<=pb and pa<=pc else (b if pb<=pc else c)
    residuals=[]
    left=0
    for pixel in pixels[:width]:
        residuals.append((pixel-left)&255); left=pixel
    left=0
    for index in range(width):
        predictor=paeth(left,pixels[index],pixels[index-1] if index else 0)
        residuals.append((pixels[width+index]-predictor)&255)
        left=pixels[width+index]
    source[:8] = [0x89,0x50,0x4e,0x47,0x0d,0x0a,0x1a,0x0a]
    source[8:12] = [0,0,0,13]; source[12:16] = [0x49,0x48,0x44,0x52]
    source[16:29] = [0,0,0,width,0,0,0,2,8,0,0,0,0]
    source[33:37] = [0,0,0,11+n]; source[37:41] = [0x49,0x44,0x41,0x54]
    source[41:48] = [0x78,1,1,n,0,0xff-n,0xff]
    source[48] = 4; source[49:49+width] = residuals[:width]; source[49+width] = 4; source[50+width:48+n] = residuals[width:] + [0] * (n - (2 * width + 2))
    payload = source[48:48+n]
    a=1; b=0
    for byte in payload: a += byte; b += a
    source[48+n:52+n] = [(b>>8)&255,b&255,(a>>8)&255,a&255]
    def refresh_ihdr():
        source[29:33] = list((zlib.crc32(bytes(source[12:29]))&0xffffffff).to_bytes(4,'big'))
    def refresh_idat():
        source[52+n:56+n] = list((zlib.crc32(bytes(source[37:52+n]))&0xffffffff).to_bytes(4,'big'))
    refresh_ihdr(); refresh_idat()
    if mutate is not None:
        positions={"signature-0":0,"signature-7":7,"ihdr-length-low":11,"ihdr-type-I":12,"ihdr-type-H":13,"ihdr-type-D":14,"ihdr-type-R":15,"width-high":16,"width-low":19,"height-low":23,"bitdepth":24,"color-type":25,"compression":26,"filter-method":27,"interlace":28,"ihdr-crc-0":29,"ihdr-crc-3":32,"idat-length-low":36,"idat-type-I":37,"idat-type-T":40,"idat-crc-0":52+n,"idat-crc-3":55+n,"zlib-cmf":41,"zlib-flg":42,"stored-final":43,"stored-len":44,"stored-nlen":46,"scanline-filter":48,"row1-filter":49+width,"adler-0":48+n,"adler-3":51+n,"pixel":49}
        if mutate == "ihdr-length-relation": source[11]=12
        elif mutate == "width-relation": source[19]=n
        elif mutate == "idat-length-relation": source[36]=11+n+1
        elif mutate == "length-zlib-relation": source[44]=(n+1)&255; source[46]=0xff-source[44]
        elif mutate in positions:
            if mutate == "pixel" and n < 2: raise AssertionError("pixel requires n >= 2")
            source[positions[mutate]] ^= 1
        else: raise AssertionError(mutate)
        if mutate.startswith(("signature","ihdr-length","ihdr-type","width","height","bitdepth","color-type","compression","filter-method","interlace")):
            refresh_ihdr()
        if not mutate.startswith(("ihdr-crc","idat-crc")):
            refresh_idat()
    return {"input":"png_image_paeth_paeth_rows2_zlib","len":length,"src":1024,"dst":2048,"source":source,"prior_output":prior}

def pngreverserows2_row(rng, length, row0type, row1type, name, mutate=None):
    n = length - 56
    source = list(rng.randbytes(CAP)); prior = list(rng.randbytes(CAP)); width=(n-2)//2; pixels = list(rng.randbytes(2*width))
    def encode_row(filter_type, row, above):
        out=[]
        for index in range(len(row)):
            left=row[index-1] if index else 0
            up=above[index]
            upleft=above[index-1] if index else 0
            if filter_type==1: pred=left
            elif filter_type==2: pred=up
            elif filter_type==3: pred=(left+up)//2
            else:
                a,b,c=left,up,upleft
                pa,pb,pc=abs(b-c),abs(a-c),abs(a+b-2*c)
                pred=a if pa<=pb and pa<=pc else (b if pb<=pc else c)
            out.append((row[index]-pred)&255)
        return out
    row0=pixels[:width]; row1=pixels[width:]
    residuals=encode_row(row0type,row0,[0]*width)+encode_row(row1type,row1,row0)
    source[:8] = [0x89,0x50,0x4e,0x47,0x0d,0x0a,0x1a,0x0a]
    source[8:12] = [0,0,0,13]; source[12:16] = [0x49,0x48,0x44,0x52]
    source[16:29] = [0,0,0,width,0,0,0,2,8,0,0,0,0]
    source[33:37] = [0,0,0,11+n]; source[37:41] = [0x49,0x44,0x41,0x54]
    source[41:48] = [0x78,1,1,n,0,0xff-n,0xff]
    source[48] = row0type; source[49:49+width] = residuals[:width]; source[49+width] = row1type; source[50+width:48+n] = residuals[width:] + [0] * (n - (2 * width + 2))
    payload = source[48:48+n]
    a=1; b=0
    for byte in payload: a += byte; b += a
    source[48+n:52+n] = [(b>>8)&255,b&255,(a>>8)&255,a&255]
    def refresh_ihdr():
        source[29:33] = list((zlib.crc32(bytes(source[12:29]))&0xffffffff).to_bytes(4,'big'))
    def refresh_idat():
        source[52+n:56+n] = list((zlib.crc32(bytes(source[37:52+n]))&0xffffffff).to_bytes(4,'big'))
    refresh_ihdr(); refresh_idat()
    if mutate is not None:
        positions={"signature-0":0,"signature-7":7,"ihdr-length-low":11,"ihdr-type-I":12,"ihdr-type-H":13,"ihdr-type-D":14,"ihdr-type-R":15,"width-high":16,"width-low":19,"height-low":23,"bitdepth":24,"color-type":25,"compression":26,"filter-method":27,"interlace":28,"ihdr-crc-0":29,"ihdr-crc-3":32,"idat-length-low":36,"idat-type-I":37,"idat-type-T":40,"idat-crc-0":52+n,"idat-crc-3":55+n,"zlib-cmf":41,"zlib-flg":42,"stored-final":43,"stored-len":44,"stored-nlen":46,"scanline-filter":48,"row1-filter":49+width,"adler-0":48+n,"adler-3":51+n,"pixel":49}
        if mutate == "ihdr-length-relation": source[11]=12
        elif mutate == "width-relation": source[19]=n
        elif mutate == "idat-length-relation": source[36]=11+n+1
        elif mutate == "length-zlib-relation": source[44]=(n+1)&255; source[46]=0xff-source[44]
        elif mutate in positions:
            if mutate == "pixel" and n < 2: raise AssertionError("pixel requires n >= 2")
            source[positions[mutate]] ^= 1
        else: raise AssertionError(mutate)
        if mutate.startswith(("signature","ihdr-length","ihdr-type","width","height","bitdepth","color-type","compression","filter-method","interlace")):
            refresh_ihdr()
        if mutate.startswith(("idat-length","idat-type","zlib","stored","scanline","row1","adler","pixel","length-zlib")):
            refresh_idat()
    return {"input":name,"len":length,"src":1024,"dst":2048,"source":source,"prior_output":prior}

REVERSE_ROWS2_TYPES={"png_image_up_sub_rows2_zlib":(2,1),"png_image_avg_sub_rows2_zlib":(3,1),"png_image_avg_up_rows2_zlib":(3,2),"png_image_paeth_sub_rows2_zlib":(4,1),"png_image_paeth_up_rows2_zlib":(4,2),"png_image_paeth_avg_rows2_zlib":(4,3)}


def cases():
    corpus = json.loads(CORPUS.read_bytes())
    rng = random.Random(corpus["seed"])
    rows = [
        {"input": "add", "a": "0", "b": "0"},
        {"input": "add", "a": "255", "b": "2"},
        {"input": "add", "a": str((1 << 64) - 1), "b": "1"},
    ]
    for n in (0, CAP):
        rows.append({
            "input": "copy", "len": n, "src": 1024, "dst": 2048,
            "source": list(rng.randbytes(CAP)), "prior_output": list(rng.randbytes(CAP)),
        })
    for length in corpus["lengths"]:
        rows.append(png_row(rng, length))
    for _ in range(corpus["random_cases"]):
        rows.append(png_row(rng, rng.randrange(23, 40)))
    for spec in corpus["invalid_cases"]:
        rows.append(png_row(rng, spec["len"], spec["mutation"]))
    for length in corpus["lengths2"]:
        rows.append(png2_row(rng, length))
    for _ in range(corpus["random2_cases"]):
        rows.append(png2_row(rng, rng.randrange(36, 45)))
    for spec in corpus["invalid2_cases"]:
        rows.append(png2_row(rng, spec["len"], spec["mutation"]))
    for length in corpus["lengths_split"]:
        rows.append(pngsplit_row(rng, length))
    for _ in range(corpus["random_split_cases"]):
        rows.append(pngsplit_row(rng, rng.randrange(36, 52)))
    for spec in corpus["invalid_split_cases"]:
        rows.append(pngsplit_row(rng, spec["len"], spec["mutation"]))
    for length in corpus["lengths3"]:
        rows.append(png3_row(rng, length))
    for _ in range(corpus["random3_cases"]):
        rows.append(png3_row(rng, rng.randrange(47, 64)))
    for spec in corpus["invalid3_cases"]:
        rows.append(png3_row(rng, spec["len"], spec["mutation"]))
    for length in corpus["lengths4"]:
        rows.append(png4_row(rng, length))
    for _ in range(corpus["random4_cases"]):
        rows.append(png4_row(rng, rng.randrange(60, 65)))
    for spec in corpus["invalid4_cases"]:
        rows.append(png4_row(rng, spec["len"], spec["mutation"]))
    for length in corpus["lengths_image"]:
        rows.append(pngimage_row(rng, length))
    for _ in range(corpus["random_image_cases"]):
        rows.append(pngimage_row(rng, rng.randrange(58, 65)))
    for spec in corpus["invalid_image_cases"]:
        rows.append(pngimage_row(rng, spec["len"], spec["mutation"]))
    for length in corpus["lengths_image_filter1"]:
        rows.append(pngimagefilter1_row(rng, length))
    for _ in range(corpus["random_image_filter1_cases"]):
        rows.append(pngimagefilter1_row(rng, rng.randrange(58, 65)))
    for spec in corpus["invalid_image_filter1_cases"]:
        rows.append(pngimagefilter1_row(rng, spec["len"], spec["mutation"]))
    for length in corpus["lengths_image_filter3"]:
        rows.append(pngimagefilter3_row(rng, length))
    for _ in range(corpus["random_image_filter3_cases"]):
        rows.append(pngimagefilter3_row(rng, rng.randrange(58, 65)))
    for spec in corpus["invalid_image_filter3_cases"]:
        rows.append(pngimagefilter3_row(rng, spec["len"], spec["mutation"]))
    for length in corpus["lengths_image_filter2_rows2"]:
        rows.append(pngimagefilter2rows2_row(rng, length))
    for _ in range(corpus["random_image_filter2_rows2_cases"]):
        rows.append(pngimagefilter2rows2_row(rng, rng.randrange(60, 65)))
    for spec in corpus["invalid_image_filter2_rows2_cases"]:
        rows.append(pngimagefilter2rows2_row(rng, spec["len"], spec["mutation"]))
    for length in corpus["lengths_image_sub_up_rows2"]:
        rows.append(pngimagesubuprows2_row(rng, length))
    for _ in range(corpus["random_image_sub_up_rows2_cases"]):
        rows.append(pngimagesubuprows2_row(rng, rng.randrange(60, 65)))
    for spec in corpus["invalid_image_sub_up_rows2_cases"]:
        rows.append(pngimagesubuprows2_row(rng, spec["len"], spec["mutation"]))
    for length in corpus["lengths_image_sub_avg_rows2"]:
        rows.append(pngimagesubavgrows2_row(rng, length))
    for _ in range(corpus["random_image_sub_avg_rows2_cases"]):
        rows.append(pngimagesubavgrows2_row(rng, rng.randrange(60, 65)))
    for spec in corpus["invalid_image_sub_avg_rows2_cases"]:
        rows.append(pngimagesubavgrows2_row(rng, spec["len"], spec["mutation"]))
    for length in corpus["lengths_image_up_paeth_rows2"]:
        rows.append(pngimageuppaethrows2_row(rng, length))
    for _ in range(corpus["random_image_up_paeth_rows2_cases"]):
        rows.append(pngimageuppaethrows2_row(rng, rng.randrange(60, 65)))
    for spec in corpus["invalid_image_up_paeth_rows2_cases"]:
        rows.append(pngimageuppaethrows2_row(rng, spec["len"], spec["mutation"]))
    for length in corpus["lengths_image_sub_paeth_rows2"]:
        rows.append(pngimagesubpaethrows2_row(rng, length))
    for _ in range(corpus["random_image_sub_paeth_rows2_cases"]):
        rows.append(pngimagesubpaethrows2_row(rng, rng.randrange(60, 65)))
    for spec in corpus["invalid_image_sub_paeth_rows2_cases"]:
        rows.append(pngimagesubpaethrows2_row(rng, spec["len"], spec["mutation"]))
    for length in corpus["lengths_image_up_avg_rows2"]:
        rows.append(pngimageupavgrows2_row(rng, length))
    for _ in range(corpus["random_image_up_avg_rows2_cases"]):
        rows.append(pngimageupavgrows2_row(rng, rng.randrange(60, 65)))
    for spec in corpus["invalid_image_up_avg_rows2_cases"]:
        rows.append(pngimageupavgrows2_row(rng, spec["len"], spec["mutation"]))
    for length in corpus["lengths_image_avg_paeth_rows2"]:
        rows.append(pngimageavgpaethrows2_row(rng, length))
    for _ in range(corpus["random_image_avg_paeth_rows2_cases"]):
        rows.append(pngimageavgpaethrows2_row(rng, rng.randrange(60, 65)))
    for spec in corpus["invalid_image_avg_paeth_rows2_cases"]:
        rows.append(pngimageavgpaethrows2_row(rng, spec["len"], spec["mutation"]))
    for length in corpus["lengths_image_sub_sub_rows2"]:
        rows.append(pngimagesubsubrows2_row(rng, length))
    for _ in range(corpus["random_image_sub_sub_rows2_cases"]):
        rows.append(pngimagesubsubrows2_row(rng, rng.randrange(60, 65)))
    for spec in corpus["invalid_image_sub_sub_rows2_cases"]:
        rows.append(pngimagesubsubrows2_row(rng, spec["len"], spec["mutation"]))
    for length in corpus["lengths_image_avg_avg_rows2"]:
        rows.append(pngimageavgavgrows2_row(rng, length))
    for _ in range(corpus["random_image_avg_avg_rows2_cases"]):
        rows.append(pngimageavgavgrows2_row(rng, rng.randrange(60, 65)))
    for spec in corpus["invalid_image_avg_avg_rows2_cases"]:
        rows.append(pngimageavgavgrows2_row(rng, spec["len"], spec["mutation"]))
    for length in corpus["lengths_image_paeth_paeth_rows2"]:
        rows.append(pngimagepaethpaethrows2_row(rng, length))
    for _ in range(corpus["random_image_paeth_paeth_rows2_cases"]):
        rows.append(pngimagepaethpaethrows2_row(rng, rng.randrange(60, 65)))
    for spec in corpus["invalid_image_paeth_paeth_rows2_cases"]:
        rows.append(pngimagepaethpaethrows2_row(rng, spec["len"], spec["mutation"]))
    for name,(t0,t1) in REVERSE_ROWS2_TYPES.items():
        key=name[len("png_image_"):-len("_zlib")]
        for length in corpus["lengths_image_"+key]:
            rows.append(pngreverserows2_row(rng, length, t0, t1, name))
        for _ in range(corpus["random_image_"+key+"_cases"]):
            rows.append(pngreverserows2_row(rng, rng.randrange(60, 65), t0, t1, name))
        for spec in corpus["invalid_image_"+key+"_cases"]:
            rows.append(pngreverserows2_row(rng, spec["len"], t0, t1, name, spec["mutation"]))
    assert len(rows) == corpus["case_count"]
    return rows


def oracle(row):
    if row["input"] == "add":
        return {"value": str((int(row["a"]) + int(row["b"])) % (1 << 64))}
    if row["input"] == "copy":
        return {"output": row["source"][:row["len"]] + row["prior_output"][row["len"]:]}
    if row["input"] == "png_image_filter2_rows2_zlib":
        n = row["len"] - 56; width=(n-2)//2; source = row["source"]
        ihdr_crc = zlib.crc32(bytes(source[12:29])) & 0xffffffff
        idat_crc = zlib.crc32(bytes(source[37:52+n])) & 0xffffffff
        payload = source[48:48+n]; a=1; b=0
        for byte in payload: a += byte; b += a
        adler=[(b>>8)&255,b&255,(a>>8)&255,a&255]
        valid=(n%2==0
            and source[:8]==[0x89,0x50,0x4e,0x47,0x0d,0x0a,0x1a,0x0a]
            and source[8:12]==[0,0,0,13] and source[12:16]==[0x49,0x48,0x44,0x52]
            and source[16:29]==[0,0,0,width,0,0,0,2,8,0,0,0,0]
            and source[29:33]==list(ihdr_crc.to_bytes(4,'big'))
            and source[33:37]==[0,0,0,11+n] and source[37:41]==[0x49,0x44,0x41,0x54]
            and source[41:48]==[0x78,1,1,n,0,0xff-n,0xff]
            and source[48]==2 and source[49+width]==2
            and source[48+n:52+n]==adler
            and source[52+n:56+n]==list(idat_crc.to_bytes(4,'big')))
        row0=list(source[49:49+width])
        row1=[(source[50+width+index]+row0[index])&255 for index in range(width)]
        reconstructed=row0+row1
        prefix=(reconstructed+[0]*(16-2*width)) if valid else [0]*16
        return {"output":prefix+[1 if valid else 0]+row["prior_output"][17:]}
    if row["input"] == "png_image_sub_up_rows2_zlib":
        n = row["len"] - 56; width=(n-2)//2; source = row["source"]
        ihdr_crc = zlib.crc32(bytes(source[12:29])) & 0xffffffff
        idat_crc = zlib.crc32(bytes(source[37:52+n])) & 0xffffffff
        payload = source[48:48+n]; a=1; b=0
        for byte in payload: a += byte; b += a
        adler=[(b>>8)&255,b&255,(a>>8)&255,a&255]
        valid=(n%2==0
            and source[:8]==[0x89,0x50,0x4e,0x47,0x0d,0x0a,0x1a,0x0a]
            and source[8:12]==[0,0,0,13] and source[12:16]==[0x49,0x48,0x44,0x52]
            and source[16:29]==[0,0,0,width,0,0,0,2,8,0,0,0,0]
            and source[29:33]==list(ihdr_crc.to_bytes(4,'big'))
            and source[33:37]==[0,0,0,11+n] and source[37:41]==[0x49,0x44,0x41,0x54]
            and source[41:48]==[0x78,1,1,n,0,0xff-n,0xff]
            and source[48]==1 and source[49+width]==2
            and source[48+n:52+n]==adler
            and source[52+n:56+n]==list(idat_crc.to_bytes(4,'big')))
        row0=[]
        for index in range(width):
            row0.append((source[49+index]+(row0[index-1] if index else 0))&255)
        row1=[(source[50+width+index]+row0[index])&255 for index in range(width)]
        reconstructed=row0+row1
        prefix=(reconstructed+[0]*(16-2*width)) if valid else [0]*16
        return {"output":prefix+[1 if valid else 0]+row["prior_output"][17:]}
    if row["input"] == "png_image_sub_sub_rows2_zlib":
        n = row["len"] - 56; width=(n-2)//2; source = row["source"]
        ihdr_crc = zlib.crc32(bytes(source[12:29])) & 0xffffffff
        idat_crc = zlib.crc32(bytes(source[37:52+n])) & 0xffffffff
        payload = source[48:48+n]; a=1; b=0
        for byte in payload: a += byte; b += a
        adler=[(b>>8)&255,b&255,(a>>8)&255,a&255]
        valid=(n%2==0
            and source[:8]==[0x89,0x50,0x4e,0x47,0x0d,0x0a,0x1a,0x0a]
            and source[8:12]==[0,0,0,13] and source[12:16]==[0x49,0x48,0x44,0x52]
            and source[16:29]==[0,0,0,width,0,0,0,2,8,0,0,0,0]
            and source[29:33]==list(ihdr_crc.to_bytes(4,'big'))
            and source[33:37]==[0,0,0,11+n] and source[37:41]==[0x49,0x44,0x41,0x54]
            and source[41:48]==[0x78,1,1,n,0,0xff-n,0xff]
            and source[48]==1 and source[49+width]==1
            and source[48+n:52+n]==adler
            and source[52+n:56+n]==list(idat_crc.to_bytes(4,'big')))
        row0=[]
        for index in range(width):
            row0.append((source[49+index]+(row0[index-1] if index else 0))&255)
        row1=[]
        for index in range(width):
            row1.append((source[50+width+index]+(row1[index-1] if index else 0))&255)
        reconstructed=row0+row1
        prefix=(reconstructed+[0]*(16-2*width)) if valid else [0]*16
        return {"output":prefix+[1 if valid else 0]+row["prior_output"][17:]}
    if row["input"] == "png_image_avg_avg_rows2_zlib":
        n = row["len"] - 56; width=(n-2)//2; source = row["source"]
        ihdr_crc = zlib.crc32(bytes(source[12:29])) & 0xffffffff
        idat_crc = zlib.crc32(bytes(source[37:52+n])) & 0xffffffff
        payload = source[48:48+n]; a=1; b=0
        for byte in payload: a += byte; b += a
        adler=[(b>>8)&255,b&255,(a>>8)&255,a&255]
        valid=(n%2==0
            and source[:8]==[0x89,0x50,0x4e,0x47,0x0d,0x0a,0x1a,0x0a]
            and source[8:12]==[0,0,0,13] and source[12:16]==[0x49,0x48,0x44,0x52]
            and source[16:29]==[0,0,0,width,0,0,0,2,8,0,0,0,0]
            and source[29:33]==list(ihdr_crc.to_bytes(4,'big'))
            and source[33:37]==[0,0,0,11+n] and source[37:41]==[0x49,0x44,0x41,0x54]
            and source[41:48]==[0x78,1,1,n,0,0xff-n,0xff]
            and source[48]==3 and source[49+width]==3
            and source[48+n:52+n]==adler
            and source[52+n:56+n]==list(idat_crc.to_bytes(4,'big')))
        row0=[]
        for index in range(width):
            row0.append((source[49+index]+((row0[index-1]//2) if index else 0))&255)
        row1=[]
        for index in range(width):
            left=row1[index-1] if index else 0
            predictor=(left+row0[index])//2
            row1.append((source[50+width+index]+predictor)&255)
        reconstructed=row0+row1
        prefix=(reconstructed+[0]*(16-2*width)) if valid else [0]*16
        return {"output":prefix+[1 if valid else 0]+row["prior_output"][17:]}
    if row["input"] == "png_image_sub_avg_rows2_zlib":
        n = row["len"] - 56; width=(n-2)//2; source = row["source"]
        ihdr_crc = zlib.crc32(bytes(source[12:29])) & 0xffffffff
        idat_crc = zlib.crc32(bytes(source[37:52+n])) & 0xffffffff
        payload = source[48:48+n]; a=1; b=0
        for byte in payload: a += byte; b += a
        adler=[(b>>8)&255,b&255,(a>>8)&255,a&255]
        valid=(n%2==0
            and source[:8]==[0x89,0x50,0x4e,0x47,0x0d,0x0a,0x1a,0x0a]
            and source[8:12]==[0,0,0,13] and source[12:16]==[0x49,0x48,0x44,0x52]
            and source[16:29]==[0,0,0,width,0,0,0,2,8,0,0,0,0]
            and source[29:33]==list(ihdr_crc.to_bytes(4,'big'))
            and source[33:37]==[0,0,0,11+n] and source[37:41]==[0x49,0x44,0x41,0x54]
            and source[41:48]==[0x78,1,1,n,0,0xff-n,0xff]
            and source[48]==1 and source[49+width]==3
            and source[48+n:52+n]==adler
            and source[52+n:56+n]==list(idat_crc.to_bytes(4,'big')))
        row0=[]
        for index in range(width):
            row0.append((source[49+index]+(row0[index-1] if index else 0))&255)
        row1=[]
        left=0
        for index in range(width):
            predictor=(left+row0[index])//2
            row1.append((source[50+width+index]+predictor)&255)
            left=row1[index]
        reconstructed=row0+row1
        prefix=(reconstructed+[0]*(16-2*width)) if valid else [0]*16
        return {"output":prefix+[1 if valid else 0]+row["prior_output"][17:]}
    if row["input"] == "png_image_up_paeth_rows2_zlib":
        n = row["len"] - 56; width=(n-2)//2; source = row["source"]
        ihdr_crc = zlib.crc32(bytes(source[12:29])) & 0xffffffff
        idat_crc = zlib.crc32(bytes(source[37:52+n])) & 0xffffffff
        payload = source[48:48+n]; a=1; b=0
        for byte in payload: a += byte; b += a
        adler=[(b>>8)&255,b&255,(a>>8)&255,a&255]
        valid=(n%2==0
            and source[:8]==[0x89,0x50,0x4e,0x47,0x0d,0x0a,0x1a,0x0a]
            and source[8:12]==[0,0,0,13] and source[12:16]==[0x49,0x48,0x44,0x52]
            and source[16:29]==[0,0,0,width,0,0,0,2,8,0,0,0,0]
            and source[29:33]==list(ihdr_crc.to_bytes(4,'big'))
            and source[33:37]==[0,0,0,11+n] and source[37:41]==[0x49,0x44,0x41,0x54]
            and source[41:48]==[0x78,1,1,n,0,0xff-n,0xff]
            and source[48]==2 and source[49+width]==4
            and source[48+n:52+n]==adler
            and source[52+n:56+n]==list(idat_crc.to_bytes(4,'big')))
        def paeth(a,b,c):
            p=a+b-c; pa=abs(p-a); pb=abs(p-b); pc=abs(p-c)
            return a if pa<=pb and pa<=pc else (b if pb<=pc else c)
        row0=list(source[49:49+width])
        row1=[]; left=0
        for index in range(width):
            predictor=paeth(left,row0[index],row0[index-1] if index else 0)
            row1.append((source[50+width+index]+predictor)&255)
            left=row1[index]
        reconstructed=row0+row1
        prefix=(reconstructed+[0]*(16-2*width)) if valid else [0]*16
        return {"output":prefix+[1 if valid else 0]+row["prior_output"][17:]}
    if row["input"] == "png_image_sub_paeth_rows2_zlib":
        n = row["len"] - 56; width=(n-2)//2; source = row["source"]
        ihdr_crc = zlib.crc32(bytes(source[12:29])) & 0xffffffff
        idat_crc = zlib.crc32(bytes(source[37:52+n])) & 0xffffffff
        payload = source[48:48+n]; a=1; b=0
        for byte in payload: a += byte; b += a
        adler=[(b>>8)&255,b&255,(a>>8)&255,a&255]
        valid=(n%2==0
            and source[:8]==[0x89,0x50,0x4e,0x47,0x0d,0x0a,0x1a,0x0a]
            and source[8:12]==[0,0,0,13] and source[12:16]==[0x49,0x48,0x44,0x52]
            and source[16:29]==[0,0,0,width,0,0,0,2,8,0,0,0,0]
            and source[29:33]==list(ihdr_crc.to_bytes(4,'big'))
            and source[33:37]==[0,0,0,11+n] and source[37:41]==[0x49,0x44,0x41,0x54]
            and source[41:48]==[0x78,1,1,n,0,0xff-n,0xff]
            and source[48]==1 and source[49+width]==4
            and source[48+n:52+n]==adler
            and source[52+n:56+n]==list(idat_crc.to_bytes(4,'big')))
        def paeth(a,b,c):
            p=a+b-c; pa=abs(p-a); pb=abs(p-b); pc=abs(p-c)
            return a if pa<=pb and pa<=pc else (b if pb<=pc else c)
        row0=[]
        for index in range(width):
            row0.append((source[49+index]+(row0[index-1] if index else 0))&255)
        row1=[]; left=0
        for index in range(width):
            predictor=paeth(left,row0[index],row0[index-1] if index else 0)
            row1.append((source[50+width+index]+predictor)&255)
            left=row1[index]
        reconstructed=row0+row1
        prefix=(reconstructed+[0]*(16-2*width)) if valid else [0]*16
        return {"output":prefix+[1 if valid else 0]+row["prior_output"][17:]}
    if row["input"] in REVERSE_ROWS2_TYPES:
        row0type, row1type = REVERSE_ROWS2_TYPES[row["input"]]
        n = row["len"] - 56; width=(n-2)//2; source = row["source"]
        ihdr_crc = zlib.crc32(bytes(source[12:29])) & 0xffffffff
        idat_crc = zlib.crc32(bytes(source[37:52+n])) & 0xffffffff
        payload = source[48:48+n]; a=1; b=0
        for byte in payload: a += byte; b += a
        adler=[(b>>8)&255,b&255,(a>>8)&255,a&255]
        valid=(n%2==0
            and source[:8]==[0x89,0x50,0x4e,0x47,0x0d,0x0a,0x1a,0x0a]
            and source[8:12]==[0,0,0,13] and source[12:16]==[0x49,0x48,0x44,0x52]
            and source[16:29]==[0,0,0,width,0,0,0,2,8,0,0,0,0]
            and source[29:33]==list(ihdr_crc.to_bytes(4,'big'))
            and source[33:37]==[0,0,0,11+n] and source[37:41]==[0x49,0x44,0x41,0x54]
            and source[41:48]==[0x78,1,1,n,0,0xff-n,0xff]
            and source[48]==row0type and source[49+width]==row1type
            and source[48+n:52+n]==adler
            and source[52+n:56+n]==list(idat_crc.to_bytes(4,'big')))
        def reconstruct_row(filter_type, residuals, above):
            out=[]
            for index in range(len(residuals)):
                left=out[index-1] if index else 0
                up=above[index]
                upleft=above[index-1] if index else 0
                if filter_type==1: pred=left
                elif filter_type==2: pred=up
                elif filter_type==3: pred=(left+up)//2
                else:
                    aa,bb,cc=left,up,upleft
                    pa,pb,pc=abs(bb-cc),abs(aa-cc),abs(aa+bb-2*cc)
                    pred=aa if pa<=pb and pa<=pc else (bb if pb<=pc else cc)
                out.append((residuals[index]+pred)&255)
            return out
        row0=reconstruct_row(row0type,[source[49+index] for index in range(width)],[0]*width)
        row1=reconstruct_row(row1type,[source[50+width+index] for index in range(width)],row0)
        reconstructed=row0+row1
        prefix=(reconstructed+[0]*(16-2*width)) if valid else [0]*16
        return {"output":prefix+[1 if valid else 0]+row["prior_output"][17:]}
    if row["input"] == "png_image_paeth_paeth_rows2_zlib":
        n = row["len"] - 56; width=(n-2)//2; source = row["source"]
        ihdr_crc = zlib.crc32(bytes(source[12:29])) & 0xffffffff
        idat_crc = zlib.crc32(bytes(source[37:52+n])) & 0xffffffff
        payload = source[48:48+n]; a=1; b=0
        for byte in payload: a += byte; b += a
        adler=[(b>>8)&255,b&255,(a>>8)&255,a&255]
        valid=(n%2==0
            and source[:8]==[0x89,0x50,0x4e,0x47,0x0d,0x0a,0x1a,0x0a]
            and source[8:12]==[0,0,0,13] and source[12:16]==[0x49,0x48,0x44,0x52]
            and source[16:29]==[0,0,0,width,0,0,0,2,8,0,0,0,0]
            and source[29:33]==list(ihdr_crc.to_bytes(4,'big'))
            and source[33:37]==[0,0,0,11+n] and source[37:41]==[0x49,0x44,0x41,0x54]
            and source[41:48]==[0x78,1,1,n,0,0xff-n,0xff]
            and source[48]==4 and source[49+width]==4
            and source[48+n:52+n]==adler
            and source[52+n:56+n]==list(idat_crc.to_bytes(4,'big')))
        def paeth(a,b,c):
            p=a+b-c; pa=abs(p-a); pb=abs(p-b); pc=abs(p-c)
            return a if pa<=pb and pa<=pc else (b if pb<=pc else c)
        row0=[]
        for index in range(width):
            row0.append((source[49+index]+(row0[index-1] if index else 0))&255)
        row1=[]; left=0
        for index in range(width):
            predictor=paeth(left,row0[index],row0[index-1] if index else 0)
            row1.append((source[50+width+index]+predictor)&255)
            left=row1[index]
        reconstructed=row0+row1
        prefix=(reconstructed+[0]*(16-2*width)) if valid else [0]*16
        return {"output":prefix+[1 if valid else 0]+row["prior_output"][17:]}
    if row["input"] == "png_image_avg_paeth_rows2_zlib":
        n = row["len"] - 56; width=(n-2)//2; source = row["source"]
        ihdr_crc = zlib.crc32(bytes(source[12:29])) & 0xffffffff
        idat_crc = zlib.crc32(bytes(source[37:52+n])) & 0xffffffff
        payload = source[48:48+n]; a=1; b=0
        for byte in payload: a += byte; b += a
        adler=[(b>>8)&255,b&255,(a>>8)&255,a&255]
        valid=(n%2==0
            and source[:8]==[0x89,0x50,0x4e,0x47,0x0d,0x0a,0x1a,0x0a]
            and source[8:12]==[0,0,0,13] and source[12:16]==[0x49,0x48,0x44,0x52]
            and source[16:29]==[0,0,0,width,0,0,0,2,8,0,0,0,0]
            and source[29:33]==list(ihdr_crc.to_bytes(4,'big'))
            and source[33:37]==[0,0,0,11+n] and source[37:41]==[0x49,0x44,0x41,0x54]
            and source[41:48]==[0x78,1,1,n,0,0xff-n,0xff]
            and source[48]==3 and source[49+width]==4
            and source[48+n:52+n]==adler
            and source[52+n:56+n]==list(idat_crc.to_bytes(4,'big')))
        def paeth(a,b,c):
            p=a+b-c; pa=abs(p-a); pb=abs(p-b); pc=abs(p-c)
            return a if pa<=pb and pa<=pc else (b if pb<=pc else c)
        row0=[]
        for index in range(width):
            row0.append((source[49+index]+((row0[index-1]//2) if index else 0))&255)
        row1=[]; left=0
        for index in range(width):
            predictor=paeth(left,row0[index],row0[index-1] if index else 0)
            row1.append((source[50+width+index]+predictor)&255)
            left=row1[index]
        reconstructed=row0+row1
        prefix=(reconstructed+[0]*(16-2*width)) if valid else [0]*16
        return {"output":prefix+[1 if valid else 0]+row["prior_output"][17:]}
    if row["input"] == "png_image_up_avg_rows2_zlib":
        n = row["len"] - 56; width=(n-2)//2; source = row["source"]
        ihdr_crc = zlib.crc32(bytes(source[12:29])) & 0xffffffff
        idat_crc = zlib.crc32(bytes(source[37:52+n])) & 0xffffffff
        payload = source[48:48+n]; a=1; b=0
        for byte in payload: a += byte; b += a
        adler=[(b>>8)&255,b&255,(a>>8)&255,a&255]
        valid=(n%2==0
            and source[:8]==[0x89,0x50,0x4e,0x47,0x0d,0x0a,0x1a,0x0a]
            and source[8:12]==[0,0,0,13] and source[12:16]==[0x49,0x48,0x44,0x52]
            and source[16:29]==[0,0,0,width,0,0,0,2,8,0,0,0,0]
            and source[29:33]==list(ihdr_crc.to_bytes(4,'big'))
            and source[33:37]==[0,0,0,11+n] and source[37:41]==[0x49,0x44,0x41,0x54]
            and source[41:48]==[0x78,1,1,n,0,0xff-n,0xff]
            and source[48]==2 and source[49+width]==3
            and source[48+n:52+n]==adler
            and source[52+n:56+n]==list(idat_crc.to_bytes(4,'big')))
        row0=list(source[49:49+width])
        row1=[]
        left=0
        for index in range(width):
            predictor=(left+row0[index])//2
            row1.append((source[50+width+index]+predictor)&255)
            left=row1[index]
        reconstructed=row0+row1
        prefix=(reconstructed+[0]*(16-2*width)) if valid else [0]*16
        return {"output":prefix+[1 if valid else 0]+row["prior_output"][17:]}
    if row["input"] == "png_image_filter3_zlib":
        n = row["len"] - 56; source = row["source"]
        ihdr_crc = zlib.crc32(bytes(source[12:29])) & 0xffffffff
        idat_crc = zlib.crc32(bytes(source[37:52+n])) & 0xffffffff
        payload = source[48:48+n]; a=1; b=0
        for byte in payload: a += byte; b += a
        adler=[(b>>8)&255,b&255,(a>>8)&255,a&255]
        valid=(source[:8]==[0x89,0x50,0x4e,0x47,0x0d,0x0a,0x1a,0x0a]
            and source[8:12]==[0,0,0,13] and source[12:16]==[0x49,0x48,0x44,0x52]
            and source[16:29]==[0,0,0,n-1,0,0,0,1,8,0,0,0,0]
            and source[29:33]==list(ihdr_crc.to_bytes(4,'big'))
            and source[33:37]==[0,0,0,11+n] and source[37:41]==[0x49,0x44,0x41,0x54]
            and source[41:48]==[0x78,1,1,n,0,0xff-n,0xff]
            and source[48]==3
            and source[48+n:52+n]==adler
            and source[52+n:56+n]==list(idat_crc.to_bytes(4,'big')))
        reconstructed=[]; left=0
        for residual in source[49:48+n]:
            left=(residual+(left//2))&255; reconstructed.append(left)
        prefix=(reconstructed+[0]*(17-n)) if valid else [0]*16
        return {"output":prefix+[1 if valid else 0]+row["prior_output"][17:]}
    if row["input"] == "png_image_filter1_zlib":
        n = row["len"] - 56; source = row["source"]
        ihdr_crc = zlib.crc32(bytes(source[12:29])) & 0xffffffff
        idat_crc = zlib.crc32(bytes(source[37:52+n])) & 0xffffffff
        payload = source[48:48+n]; a=1; b=0
        for byte in payload: a += byte; b += a
        adler=[(b>>8)&255,b&255,(a>>8)&255,a&255]
        valid=(source[:8]==[0x89,0x50,0x4e,0x47,0x0d,0x0a,0x1a,0x0a]
            and source[8:12]==[0,0,0,13] and source[12:16]==[0x49,0x48,0x44,0x52]
            and source[16:29]==[0,0,0,n-1,0,0,0,1,8,0,0,0,0]
            and source[29:33]==list(ihdr_crc.to_bytes(4,'big'))
            and source[33:37]==[0,0,0,11+n] and source[37:41]==[0x49,0x44,0x41,0x54]
            and source[41:48]==[0x78,1,1,n,0,0xff-n,0xff]
            and source[48]==1
            and source[48+n:52+n]==adler
            and source[52+n:56+n]==list(idat_crc.to_bytes(4,'big')))
        reconstructed=[]; left=0
        for residual in source[49:48+n]:
            left=(residual+left)&255; reconstructed.append(left)
        prefix=(reconstructed+[0]*(17-n)) if valid else [0]*16
        return {"output":prefix+[1 if valid else 0]+row["prior_output"][17:]}
    if row["input"] == "png_image_zlib":
        n = row["len"] - 56; source = row["source"]
        ihdr_crc = zlib.crc32(bytes(source[12:29])) & 0xffffffff
        idat_crc = zlib.crc32(bytes(source[37:52+n])) & 0xffffffff
        payload = source[48:48+n]; a=1; b=0
        for byte in payload: a += byte; b += a
        adler=[(b>>8)&255,b&255,(a>>8)&255,a&255]
        valid=(source[:8]==[0x89,0x50,0x4e,0x47,0x0d,0x0a,0x1a,0x0a]
            and source[8:12]==[0,0,0,13] and source[12:16]==[0x49,0x48,0x44,0x52]
            and source[16:29]==[0,0,0,n-1,0,0,0,1,8,0,0,0,0]
            and source[29:33]==list(ihdr_crc.to_bytes(4,'big'))
            and source[33:37]==[0,0,0,11+n] and source[37:41]==[0x49,0x44,0x41,0x54]
            and source[41:48]==[0x78,1,1,n,0,0xff-n,0xff]
            and source[48]==0
            and source[48+n:52+n]==adler
            and source[52+n:56+n]==list(idat_crc.to_bytes(4,'big')))
        prefix=(payload+[0]*(16-n)) if valid else [0]*16
        return {"output":prefix+[1 if valid else 0]+row["prior_output"][17:]}
    if row["input"] == "png_zlib4":
        n = row["len"] - 59; source = row["source"]
        crc1 = zlib.crc32(bytes(source[4:15])) & 0xffffffff
        crc2 = zlib.crc32(bytes(source[23:28])) & 0xffffffff
        crc3 = zlib.crc32(bytes(source[36:39+n])) & 0xffffffff
        crc4 = zlib.crc32(bytes(source[47+n:55+n])) & 0xffffffff
        payload = [source[27]] + source[40:39+n]; a=1; b=0
        for byte in payload: a += byte; b += a
        adler=[(b>>8)&255,b&255,(a>>8)&255,a&255]
        valid=(source[:4]==[0,0,0,7] and source[4:8]==[0x49,0x44,0x41,0x54]
            and source[15:19]==list(crc1.to_bytes(4,'big'))
            and source[19:23]==[0,0,0,1] and source[23:27]==[0x49,0x44,0x41,0x54]
            and source[28:32]==list(crc2.to_bytes(4,'big'))
            and source[32:36]==[0,0,0,n-1] and source[36:40]==[0x49,0x44,0x41,0x54]
            and source[39+n:43+n]==list(crc3.to_bytes(4,'big'))
            and source[43+n:47+n]==[0,0,0,4] and source[47+n:51+n]==[0x49,0x44,0x41,0x54]
            and source[51+n:55+n]==adler and source[55+n:59+n]==list(crc4.to_bytes(4,'big'))
            and source[8:15]==[0x78,1,1,n,0,0xff-n,0xff])
        prefix=(payload+[0]*(16-n)) if valid else [0]*16
        return {"output":prefix+[1 if valid else 0]+row["prior_output"][17:]}
    if row["input"] == "png_zlib3":
        n = row["len"] - 47; source = row["source"]
        crc1 = zlib.crc32(bytes(source[4:15])) & 0xffffffff
        crc2 = zlib.crc32(bytes(source[23:27+n])) & 0xffffffff
        crc3 = zlib.crc32(bytes(source[35+n:43+n])) & 0xffffffff
        payload = source[27:27+n]; a=1; b=0
        for byte in payload: a += byte; b += a
        adler=[(b>>8)&255,b&255,(a>>8)&255,a&255]
        valid=(source[:4]==[0,0,0,7] and source[4:8]==[0x49,0x44,0x41,0x54]
            and source[15:19]==list(crc1.to_bytes(4,'big'))
            and source[19:23]==[0,0,0,n] and source[23:27]==[0x49,0x44,0x41,0x54]
            and source[27+n:31+n]==list(crc2.to_bytes(4,'big'))
            and source[31+n:35+n]==[0,0,0,4] and source[35+n:39+n]==[0x49,0x44,0x41,0x54]
            and source[39+n:43+n]==adler and source[43+n:47+n]==list(crc3.to_bytes(4,'big'))
            and source[8:15]==[0x78,1,1,n,0,0xff-n,0xff])
        prefix=(payload+[0]*(16-n)) if valid else [0]*16
        return {"output":prefix+[1 if valid else 0]+row["prior_output"][17:]}
    if row["input"] == "png_zlib_split":
        n = row["len"] - 35
        second_len = 3 + n
        source = row["source"]
        crc1 = zlib.crc32(bytes(source[4:16])) & 0xffffffff
        crc2 = zlib.crc32(bytes(source[24:31 + n])) & 0xffffffff
        payload = [source[15]] + source[28:28 + n - 1]
        a = 1
        b = 0
        for byte in payload:
            a += byte
            b += a
        adler = [(b >> 8) & 255, b & 255, (a >> 8) & 255, a & 255]
        valid = (source[:4] == [0,0,0,8] and source[4:8] == [0x49,0x44,0x41,0x54]
            and source[16:20] == list(crc1.to_bytes(4,"big"))
            and source[20:24] == [0,0,0,second_len] and source[24:28] == [0x49,0x44,0x41,0x54]
            and source[31+n:35+n] == list(crc2.to_bytes(4,"big"))
            and source[8:15] == [0x78,1,1,n,0,0xff-n,0xff]
            and source[27+n:31+n] == adler)
        prefix = (payload + [0] * (16-n)) if valid else [0] * 16
        return {"output": prefix + [1 if valid else 0] + row["prior_output"][17:]}
    if row["input"] == "png_zlib2":
        n = row["len"] - 36
        stream_len = 24 + n
        source = row["source"]
        crc = zlib.crc32(bytes(source[4:8 + stream_len])) & 0xffffffff
        payload = source[15:23] + source[28:28 + n]
        a = 1
        b = 0
        for byte in payload:
            a += byte
            b += a
        adler = [(b >> 8) & 255, b & 255, (a >> 8) & 255, a & 255]
        valid = (source[:4] == [0,0,0,stream_len] and source[4:8] == [0x49,0x44,0x41,0x54]
            and source[8:15] == [0x78,1,0,8,0,0xf7,0xff]
            and source[23:28] == [1,n,0,0xff-n,0xff]
            and source[28+n:32+n] == adler
            and source[8+stream_len:12+stream_len] == list(crc.to_bytes(4,"big")))
        prefix = (payload + [0] * (8-n)) if valid else [0] * 16
        return {"output": prefix + [1 if valid else 0] + row["prior_output"][17:]}
    n = row["len"] - 23
    stream_len = 11 + n
    source = row["source"]
    crc = zlib.crc32(bytes(source[4:8 + stream_len])) & 0xffffffff
    a = 1
    b = 0
    for byte in source[15:15 + n]:
        a += byte
        b += a
    adler = [(b >> 8) & 255, b & 255, (a >> 8) & 255, a & 255]
    valid = (
        source[:4] == [0, 0, 0, stream_len]
        and source[4:8] == [0x49, 0x44, 0x41, 0x54]
        and source[8:15] == [0x78, 1, 1, n, 0, 0xff - n, 0xff]
        and source[15 + n:19 + n] == adler
        and source[8 + stream_len:12 + stream_len] == list(crc.to_bytes(4, "big"))
    )
    prefix = (source[15:15 + n] + [0] * (16 - n)) if valid else [0] * 16
    return {"output": prefix + [1 if valid else 0] + row["prior_output"][17:]}


def receipt(path, layout, target, tag, runner, environment, count):
    write(sidecar(path, f".{tag}.json"), {
        "schema": "amber-machine-test-v3",
        "model_release": json.loads(sidecar(path, ".proof.json").read_bytes())["binding"]["model_release"],
        "artifact": checksum(path), "layout": checksum(layout), "target": target,
        "expected_contract_set": checksum(LOCK),
        "runner": runner, "environment": environment,
        "corpus": checksum(CORPUS), "test": "passed", "cases": count,
    })


def change_first(source, destination, before, after):
    data = source.read_bytes()
    assert len(before) == len(after) and before in data
    destination.write_bytes(data.replace(before, after, 1))


def change_last(source, destination, before, after):
    data = source.read_bytes()
    assert len(before) == len(after)
    at = data.rfind(before)
    assert at >= 0
    destination.write_bytes(data[:at] + after + data[at + len(before):])


def change_nth(source, destination, before, after, index):
    data = source.read_bytes()
    assert len(before) == len(after)
    positions = []
    at = 0
    while True:
        found = data.find(before, at)
        if found < 0:
            break
        positions.append(found)
        at = found + 1
    assert index < len(positions)
    at = positions[index]
    destination.write_bytes(data[:at] + after + data[at + len(before):])


def positive(tool, prover, node, work):
    assert SOURCE.read_bytes() == SOURCE_LOCK.read_bytes()
    artifacts = work / "artifacts"
    artifacts.mkdir(exist_ok=True)
    rows = cases()
    expected = [oracle(row) for row in rows]
    inputs = work / "runtime-inputs.json"
    write(inputs, {"cases": rows})
    linux = sys.platform.startswith("linux") and platform.machine() in ("x86_64", "AMD64")
    details = []
    for target, artifact in [("x86-64-linux", artifacts / "png-zlib.elf"), ("wasm32-core", artifacts / "png-zlib.wasm")]:
        assert cli(tool, "build", SOURCE, target, artifact)["proof"] == "unknown"
        layout = sidecar(artifact, ".layout.json")
        proof = sidecar(artifact, ".proof.json")
        verify = cli(tool, "verify", artifact, layout, LOCK, prover, proof, timeout=120)
        assert verify["proof"] == "verified"
        want_obligations = EXPECTED_OBLIGATIONS[target]
        assert verify["detail"]["obligations"] == want_obligations
        audit = cli(tool, "audit", artifact, layout, LOCK, proof, timeout=120)
        assert audit["proof"] == "verified" and audit["detail"]["obligations"] == want_obligations
        evidence = json.loads(proof.read_bytes())
        assert evidence["schema"] == "amber-machine-proof-v19"
        assert evidence["evidence_format"] == "amber-machine-evidence-v19"
        assert len(evidence["bitvectors"]) == EXPECTED_BITVECTORS
        assert evidence["bitvectors"][0] == {"width": 8, "nodes": [[0, 0]]}
        steps = [row for row in evidence["obligations"] if row["entry"] == "png_zlib_span"]
        assert len(steps) == 17 * 64
        steps2 = [row for row in evidence["obligations"] if row["entry"] == "png_zlib2_span"]
        assert len(steps2) == 9 * 64
        assert steps[0]["obligation"] == "png_zlib_span.length-23.bv-byte-0"
        assert steps[-1]["obligation"] == "png_zlib_span.length-39.bv-byte-63"
        valid_step = next(row for row in steps2 if row["obligation"] == "png_zlib2_span.length-44.bv-byte-16")
        valid_dag = evidence["bitvectors"][valid_step["rule"]["bitvector"]]
        assert valid_dag["width"] == 8 and len(valid_dag["nodes"]) == EXPECTED_ZLIB2_VALID_NODES
        assert sorted({node[0] for node in valid_dag["nodes"]}) == EXPECTED_VALID_OPCODES
        split_steps = [row for row in evidence["obligations"] if row["entry"] == "png_zlib_split_span"]
        assert len(split_steps) == 16 * 64
        assert split_steps[0]["obligation"] == "png_zlib_split_span.length-36.bv-byte-0"
        assert split_steps[-1]["obligation"] == "png_zlib_split_span.length-51.bv-byte-63"
        split_valid_step = next(row for row in split_steps if row["obligation"] == "png_zlib_split_span.length-51.bv-byte-16")
        split_valid_dag = evidence["bitvectors"][split_valid_step["rule"]["bitvector"]]
        assert split_valid_dag["width"] == 8 and len(split_valid_dag["nodes"]) == EXPECTED_SPLIT_VALID_NODES
        assert sorted({node[0] for node in split_valid_dag["nodes"]}) == EXPECTED_VALID_OPCODES
        steps3 = [row for row in evidence["obligations"] if row["entry"] == "png_zlib3_span"]
        assert len(steps3) == 17 * 64
        assert steps3[0]["obligation"] == "png_zlib3_span.length-47.bv-byte-0"
        assert steps3[-1]["obligation"] == "png_zlib3_span.length-63.bv-byte-63"
        valid3_step = next(row for row in steps3 if row["obligation"] == "png_zlib3_span.length-63.bv-byte-16")
        valid3_dag = evidence["bitvectors"][valid3_step["rule"]["bitvector"]]
        assert valid3_dag["width"] == 8 and len(valid3_dag["nodes"]) == EXPECTED_ZLIB3_VALID_NODES
        assert sorted({node[0] for node in valid3_dag["nodes"]}) == EXPECTED_VALID_OPCODES
        steps4 = [row for row in evidence["obligations"] if row["entry"] == "png_zlib4_span"]
        assert len(steps4) == 5 * 64
        assert steps4[0]["obligation"] == "png_zlib4_span.length-60.bv-byte-0"
        assert steps4[-1]["obligation"] == "png_zlib4_span.length-64.bv-byte-63"
        valid4_step = next(row for row in steps4 if row["obligation"] == "png_zlib4_span.length-64.bv-byte-16")
        valid4_dag = evidence["bitvectors"][valid4_step["rule"]["bitvector"]]
        assert valid4_dag["width"] == 8 and len(valid4_dag["nodes"]) == EXPECTED_ZLIB4_VALID_NODES
        assert sorted({node[0] for node in valid4_dag["nodes"]}) == EXPECTED_VALID_OPCODES
        steps_image = [row for row in evidence["obligations"] if row["entry"] == "png_image_zlib_span"]
        assert len(steps_image) == 7 * 64
        assert steps_image[0]["obligation"] == "png_image_zlib_span.length-58.bv-byte-0"
        assert steps_image[-1]["obligation"] == "png_image_zlib_span.length-64.bv-byte-63"
        valid_image_step = next(row for row in steps_image if row["obligation"] == "png_image_zlib_span.length-64.bv-byte-16")
        valid_image_dag = evidence["bitvectors"][valid_image_step["rule"]["bitvector"]]
        assert valid_image_dag["width"] == 8 and len(valid_image_dag["nodes"]) == EXPECTED_IMAGE_VALID_NODES
        assert sorted({node[0] for node in valid_image_dag["nodes"]}) == EXPECTED_VALID_OPCODES
        steps_filter1 = [row for row in evidence["obligations"] if row["entry"] == "png_image_filter1_zlib_span"]
        assert len(steps_filter1) == 7 * 64
        assert steps_filter1[0]["obligation"] == "png_image_filter1_zlib_span.length-58.bv-byte-0"
        assert steps_filter1[-1]["obligation"] == "png_image_filter1_zlib_span.length-64.bv-byte-63"
        valid_filter1_step = next(row for row in steps_filter1 if row["obligation"] == "png_image_filter1_zlib_span.length-64.bv-byte-16")
        valid_filter1_dag = evidence["bitvectors"][valid_filter1_step["rule"]["bitvector"]]
        assert valid_filter1_dag["width"] == 8 and len(valid_filter1_dag["nodes"]) == EXPECTED_IMAGE_FILTER1_VALID_NODES
        assert sorted({node[0] for node in valid_filter1_dag["nodes"]}) == EXPECTED_VALID_OPCODES
        steps_filter3 = [row for row in evidence["obligations"] if row["entry"] == "png_image_filter3_zlib_span"]
        assert len(steps_filter3) == 7 * 64
        assert steps_filter3[0]["obligation"] == "png_image_filter3_zlib_span.length-58.bv-byte-0"
        assert steps_filter3[-1]["obligation"] == "png_image_filter3_zlib_span.length-64.bv-byte-63"
        valid_filter3_step = next(row for row in steps_filter3 if row["obligation"] == "png_image_filter3_zlib_span.length-64.bv-byte-16")
        valid_filter3_dag = evidence["bitvectors"][valid_filter3_step["rule"]["bitvector"]]
        assert valid_filter3_dag["width"] == 8 and len(valid_filter3_dag["nodes"]) == EXPECTED_IMAGE_FILTER3_VALID_NODES
        assert sorted({node[0] for node in valid_filter3_dag["nodes"]}) == EXPECTED_VALID_OPCODES
        steps_filter2_rows2 = [row for row in evidence["obligations"] if row["entry"] == "png_image_filter2_rows2_zlib_span"]
        assert len(steps_filter2_rows2) == 5 * 64
        assert steps_filter2_rows2[0]["obligation"] == "png_image_filter2_rows2_zlib_span.length-60.bv-byte-0"
        assert steps_filter2_rows2[-1]["obligation"] == "png_image_filter2_rows2_zlib_span.length-64.bv-byte-63"
        valid_filter2_rows2_step = next(row for row in steps_filter2_rows2 if row["obligation"] == "png_image_filter2_rows2_zlib_span.length-64.bv-byte-16")
        valid_filter2_rows2_dag = evidence["bitvectors"][valid_filter2_rows2_step["rule"]["bitvector"]]
        assert valid_filter2_rows2_dag["width"] == 8 and len(valid_filter2_rows2_dag["nodes"]) == EXPECTED_IMAGE_FILTER2_ROWS2_VALID_NODES
        assert sorted({node[0] for node in valid_filter2_rows2_dag["nodes"]}) == EXPECTED_VALID_OPCODES
        steps_sub_up_rows2 = [row for row in evidence["obligations"] if row["entry"] == "png_image_sub_up_rows2_zlib_span"]
        assert len(steps_sub_up_rows2) == 5 * 64
        assert steps_sub_up_rows2[0]["obligation"] == "png_image_sub_up_rows2_zlib_span.length-60.bv-byte-0"
        assert steps_sub_up_rows2[-1]["obligation"] == "png_image_sub_up_rows2_zlib_span.length-64.bv-byte-63"
        valid_sub_up_rows2_step = next(row for row in steps_sub_up_rows2 if row["obligation"] == "png_image_sub_up_rows2_zlib_span.length-64.bv-byte-16")
        valid_sub_up_rows2_dag = evidence["bitvectors"][valid_sub_up_rows2_step["rule"]["bitvector"]]
        assert valid_sub_up_rows2_dag["width"] == 8 and len(valid_sub_up_rows2_dag["nodes"]) == EXPECTED_IMAGE_SUB_UP_ROWS2_VALID_NODES
        assert sorted({node[0] for node in valid_sub_up_rows2_dag["nodes"]}) == EXPECTED_VALID_OPCODES
        steps_sub_avg_rows2 = [row for row in evidence["obligations"] if row["entry"] == "png_image_sub_avg_rows2_zlib_span"]
        assert len(steps_sub_avg_rows2) == 5 * 64
        assert steps_sub_avg_rows2[0]["obligation"] == "png_image_sub_avg_rows2_zlib_span.length-60.bv-byte-0"
        assert steps_sub_avg_rows2[-1]["obligation"] == "png_image_sub_avg_rows2_zlib_span.length-64.bv-byte-63"
        valid_sub_avg_rows2_step = next(row for row in steps_sub_avg_rows2 if row["obligation"] == "png_image_sub_avg_rows2_zlib_span.length-64.bv-byte-16")
        valid_sub_avg_rows2_dag = evidence["bitvectors"][valid_sub_avg_rows2_step["rule"]["bitvector"]]
        assert valid_sub_avg_rows2_dag["width"] == 8 and len(valid_sub_avg_rows2_dag["nodes"]) == EXPECTED_IMAGE_SUB_AVG_ROWS2_VALID_NODES
        assert sorted({node[0] for node in valid_sub_avg_rows2_dag["nodes"]}) == EXPECTED_VALID_OPCODES
        steps_up_paeth_rows2 = [row for row in evidence["obligations"] if row["entry"] == "png_image_up_paeth_rows2_zlib_span"]
        assert len(steps_up_paeth_rows2) == 5 * 64
        assert steps_up_paeth_rows2[0]["obligation"] == "png_image_up_paeth_rows2_zlib_span.length-60.bv-byte-0"
        assert steps_up_paeth_rows2[-1]["obligation"] == "png_image_up_paeth_rows2_zlib_span.length-64.bv-byte-63"
        valid_up_paeth_rows2_step = next(row for row in steps_up_paeth_rows2 if row["obligation"] == "png_image_up_paeth_rows2_zlib_span.length-64.bv-byte-16")
        valid_up_paeth_rows2_dag = evidence["bitvectors"][valid_up_paeth_rows2_step["rule"]["bitvector"]]
        assert valid_up_paeth_rows2_dag["width"] == 8 and len(valid_up_paeth_rows2_dag["nodes"]) == EXPECTED_IMAGE_UP_PAETH_ROWS2_VALID_NODES
        assert sorted({node[0] for node in valid_up_paeth_rows2_dag["nodes"]}) == EXPECTED_VALID_OPCODES
        steps_sub_paeth_rows2 = [row for row in evidence["obligations"] if row["entry"] == "png_image_sub_paeth_rows2_zlib_span"]
        assert len(steps_sub_paeth_rows2) == 5 * 64
        assert steps_sub_paeth_rows2[0]["obligation"] == "png_image_sub_paeth_rows2_zlib_span.length-60.bv-byte-0"
        assert steps_sub_paeth_rows2[-1]["obligation"] == "png_image_sub_paeth_rows2_zlib_span.length-64.bv-byte-63"
        valid_sub_paeth_rows2_step = next(row for row in steps_sub_paeth_rows2 if row["obligation"] == "png_image_sub_paeth_rows2_zlib_span.length-64.bv-byte-16")
        valid_sub_paeth_rows2_dag = evidence["bitvectors"][valid_sub_paeth_rows2_step["rule"]["bitvector"]]
        assert valid_sub_paeth_rows2_dag["width"] == 8 and len(valid_sub_paeth_rows2_dag["nodes"]) == EXPECTED_IMAGE_SUB_PAETH_ROWS2_VALID_NODES
        assert sorted({node[0] for node in valid_sub_paeth_rows2_dag["nodes"]}) == EXPECTED_VALID_OPCODES
        steps_up_avg_rows2 = [row for row in evidence["obligations"] if row["entry"] == "png_image_up_avg_rows2_zlib_span"]
        assert len(steps_up_avg_rows2) == 5 * 64
        assert steps_up_avg_rows2[0]["obligation"] == "png_image_up_avg_rows2_zlib_span.length-60.bv-byte-0"
        assert steps_up_avg_rows2[-1]["obligation"] == "png_image_up_avg_rows2_zlib_span.length-64.bv-byte-63"
        valid_up_avg_rows2_step = next(row for row in steps_up_avg_rows2 if row["obligation"] == "png_image_up_avg_rows2_zlib_span.length-64.bv-byte-16")
        valid_up_avg_rows2_dag = evidence["bitvectors"][valid_up_avg_rows2_step["rule"]["bitvector"]]
        assert valid_up_avg_rows2_dag["width"] == 8 and len(valid_up_avg_rows2_dag["nodes"]) == EXPECTED_IMAGE_UP_AVG_ROWS2_VALID_NODES
        assert sorted({node[0] for node in valid_up_avg_rows2_dag["nodes"]}) == EXPECTED_VALID_OPCODES
        steps_avg_paeth_rows2 = [row for row in evidence["obligations"] if row["entry"] == "png_image_avg_paeth_rows2_zlib_span"]
        assert len(steps_avg_paeth_rows2) == 5 * 64
        assert steps_avg_paeth_rows2[0]["obligation"] == "png_image_avg_paeth_rows2_zlib_span.length-60.bv-byte-0"
        assert steps_avg_paeth_rows2[-1]["obligation"] == "png_image_avg_paeth_rows2_zlib_span.length-64.bv-byte-63"
        valid_avg_paeth_rows2_step = next(row for row in steps_avg_paeth_rows2 if row["obligation"] == "png_image_avg_paeth_rows2_zlib_span.length-64.bv-byte-16")
        valid_avg_paeth_rows2_dag = evidence["bitvectors"][valid_avg_paeth_rows2_step["rule"]["bitvector"]]
        assert valid_avg_paeth_rows2_dag["width"] == 8 and len(valid_avg_paeth_rows2_dag["nodes"]) == EXPECTED_IMAGE_AVG_PAETH_ROWS2_VALID_NODES
        assert sorted({node[0] for node in valid_avg_paeth_rows2_dag["nodes"]}) == EXPECTED_VALID_OPCODES
        steps_sub_sub_rows2 = [row for row in evidence["obligations"] if row["entry"] == "png_image_sub_sub_rows2_zlib_span"]
        assert len(steps_sub_sub_rows2) == 5 * 64
        assert steps_sub_sub_rows2[0]["obligation"] == "png_image_sub_sub_rows2_zlib_span.length-60.bv-byte-0"
        assert steps_sub_sub_rows2[-1]["obligation"] == "png_image_sub_sub_rows2_zlib_span.length-64.bv-byte-63"
        valid_sub_sub_rows2_step = next(row for row in steps_sub_sub_rows2 if row["obligation"] == "png_image_sub_sub_rows2_zlib_span.length-64.bv-byte-16")
        valid_sub_sub_rows2_dag = evidence["bitvectors"][valid_sub_sub_rows2_step["rule"]["bitvector"]]
        assert valid_sub_sub_rows2_dag["width"] == 8 and len(valid_sub_sub_rows2_dag["nodes"]) == EXPECTED_IMAGE_SUB_SUB_ROWS2_VALID_NODES
        assert sorted({node[0] for node in valid_sub_sub_rows2_dag["nodes"]}) == EXPECTED_VALID_OPCODES
        steps_avg_avg_rows2 = [row for row in evidence["obligations"] if row["entry"] == "png_image_avg_avg_rows2_zlib_span"]
        assert len(steps_avg_avg_rows2) == 5 * 64
        assert steps_avg_avg_rows2[0]["obligation"] == "png_image_avg_avg_rows2_zlib_span.length-60.bv-byte-0"
        assert steps_avg_avg_rows2[-1]["obligation"] == "png_image_avg_avg_rows2_zlib_span.length-64.bv-byte-63"
        valid_avg_avg_rows2_step = next(row for row in steps_avg_avg_rows2 if row["obligation"] == "png_image_avg_avg_rows2_zlib_span.length-64.bv-byte-16")
        valid_avg_avg_rows2_dag = evidence["bitvectors"][valid_avg_avg_rows2_step["rule"]["bitvector"]]
        assert valid_avg_avg_rows2_dag["width"] == 8 and len(valid_avg_avg_rows2_dag["nodes"]) == EXPECTED_IMAGE_AVG_AVG_ROWS2_VALID_NODES
        assert sorted({node[0] for node in valid_avg_avg_rows2_dag["nodes"]}) == EXPECTED_VALID_OPCODES
        steps_paeth_paeth_rows2 = [row for row in evidence["obligations"] if row["entry"] == "png_image_paeth_paeth_rows2_zlib_span"]
        assert len(steps_paeth_paeth_rows2) == 5 * 64
        assert steps_paeth_paeth_rows2[0]["obligation"] == "png_image_paeth_paeth_rows2_zlib_span.length-60.bv-byte-0"
        assert steps_paeth_paeth_rows2[-1]["obligation"] == "png_image_paeth_paeth_rows2_zlib_span.length-64.bv-byte-63"
        valid_paeth_paeth_rows2_step = next(row for row in steps_paeth_paeth_rows2 if row["obligation"] == "png_image_paeth_paeth_rows2_zlib_span.length-64.bv-byte-16")
        valid_paeth_paeth_rows2_dag = evidence["bitvectors"][valid_paeth_paeth_rows2_step["rule"]["bitvector"]]
        assert valid_paeth_paeth_rows2_dag["width"] == 8 and len(valid_paeth_paeth_rows2_dag["nodes"]) == EXPECTED_IMAGE_PAETH_PAETH_ROWS2_VALID_NODES
        assert sorted({node[0] for node in valid_paeth_paeth_rows2_dag["nodes"]}) == EXPECTED_VALID_OPCODES
        for reverse_role in ["up_sub","avg_sub","avg_up","paeth_sub","paeth_up","paeth_avg"]:
            reverse_entry = "png_image_" + reverse_role + "_rows2_zlib_span"
            steps_reverse = [row for row in evidence["obligations"] if row["entry"] == reverse_entry]
            assert len(steps_reverse) == 5 * 64
            assert steps_reverse[0]["obligation"] == reverse_entry + ".length-60.bv-byte-0"
            assert steps_reverse[-1]["obligation"] == reverse_entry + ".length-64.bv-byte-63"
            valid_reverse_step = next(row for row in steps_reverse if row["obligation"] == reverse_entry + ".length-64.bv-byte-16")
            valid_reverse_dag = evidence["bitvectors"][valid_reverse_step["rule"]["bitvector"]]
            expected_nodes = globals()["EXPECTED_IMAGE_" + reverse_role.upper() + "_ROWS2_VALID_NODES"]
            assert valid_reverse_dag["width"] == 8 and len(valid_reverse_dag["nodes"]) == expected_nodes
            assert sorted({node[0] for node in valid_reverse_dag["nodes"]}) == EXPECTED_VALID_OPCODES
        for row, answer in zip(rows, expected, strict=True):
            case = work / "model-input.json"
            model_row = {k: v for k, v in row.items() if k not in ("src", "dst")}
            if row["input"] == "add":
                model_row["a"] = int(model_row["a"])
                model_row["b"] = int(model_row["b"])
            write(case, model_row)
            assert cli(tool, "model", artifact, layout, LOCK, case)["detail"] == answer
        receipt(artifact, layout, target, "model", "amber-model", platform.platform(), len(rows))
        engine = "not_run"
        if target == "wasm32-core":
            engine_rows = json.loads(execute([node, ROOT / "tests/wasm-runner.mjs", artifact, inputs], timeout=120))
            assert engine_rows == expected
            info = execute([node, "--version"]).decode().strip()
            receipt(artifact, layout, target, "engine", "node-webassembly", info, len(rows))
            engine = "passed"
        elif linux:
            engine_rows = json.loads(execute([sys.executable, ROOT / "tests/linux-runner.py", artifact, layout, inputs], timeout=120))
            assert engine_rows == expected
            execute([artifact], expected=1)
            receipt(artifact, layout, target, "engine", "linux-x86-64", platform.platform(), len(rows))
            engine = "passed"
        details.append({
            "target": target, "verify": verify["detail"], "audit": audit["detail"],
            "proof_size": proof.stat().st_size, "engine": engine,
        })
    write(work / "measurements-and-status.json", details)
    gate = cli(tool, "gate", artifacts, LOCK, CORPUS, code=(0 if linux else 1), timeout=300)
    assert gate["test"] == ("passed" if linux else "not_run")
    return artifacts, linux


def _negative_verify(tool, prover, work, results, mutant, original, status, name):
    outcome = cli(tool, "verify", mutant, sidecar(original, ".layout.json"), LOCK, prover,
                  work / f"{name}.proof.json", code=1, timeout=60)
    assert outcome["proof"] == status, outcome
    results[name] = outcome["diagnostic"]
    return outcome


def _negative_s0(tool, prover, node, work, artifacts, results):
    elf = artifacts / "png-zlib.elf"
    wasm = artifacts / "png-zlib.wasm"

    def verify(mutant, original, status, name):
        return _negative_verify(tool, prover, work, results, mutant, original, status, name)

    # Changing the ASCII type constant refutes the validity flag with a replayable witness.
    for suffix, artifact, before, after in [
        ("elf", elf, bytes.fromhex("ba49000000"), bytes.fromhex("ba4a000000")),
        ("wasm", wasm, bytes.fromhex("41c900"), bytes.fromhex("41ca00")),
    ]:
        mutant = work / f"n01-type.{suffix}"
        change_first(artifact, mutant, before, after)
        outcome = verify(mutant, artifact, "refuted", f"N01-type-{suffix}")
        assert outcome["diagnostic"]["obligation"].endswith("bv-byte-16")
        replay = cli_replay(tool, "replay", mutant, sidecar(artifact, ".layout.json"), LOCK,
                     Path(outcome["detail"]["replay"]))
        assert replay["detail"]["model_replayed"]
        assert replay["detail"]["input"]["input"] == "png_zlib"

    # Forcing validity to zero must not expose payload bytes for a valid chunk.
    for suffix, artifact, before, after in [
        ("elf", elf, bytes.fromhex("41bb01000000"), bytes.fromhex("41bb00000000")),
        ("wasm", wasm, bytes.fromhex("41012108"), bytes.fromhex("41002108")),
    ]:
        mutant = work / f"n02-validity-zero.{suffix}"
        change_first(artifact, mutant, before, after)
        outcome = verify(mutant, artifact, "refuted", f"N02-validity-zero-{suffix}")
        replay = cli_replay(tool, "replay", mutant, sidecar(artifact, ".layout.json"), LOCK,
                     Path(outcome["detail"]["replay"]))
        assert replay["detail"]["model_replayed"]
        assert replay["detail"]["input"]["input"] == "png_zlib"

    # Corrupting one CRC polynomial step breaks the supplied-CRC relation even
    # though the artifact remains internally branchless and initialized.
    for suffix, artifact, before, after in [
        ("elf", elf, bytes.fromhex("81e12083b8ed"), bytes.fromhex("81e12183b8ed")),
        ("wasm", wasm, bytes.fromhex("41a086e2ed7e"), bytes.fromhex("41a186e2ed7e")),
    ]:
        mutant = work / f"n03-crc-polynomial.{suffix}"
        change_first(artifact, mutant, before, after)
        outcome = verify(mutant, artifact, "refuted", f"N03-crc-polynomial-{suffix}")
        assert outcome["diagnostic"]["obligation"].endswith("bv-byte-16")

    # Treating the IDAT length as the payload length rather than the enclosed
    # zlib stream length breaks the outer length relation for every input.
    length_wasm = work / "n04-length-relation.wasm"
    change_first(wasm, length_wasm, bytes.fromhex("20012d000321052003210e"), bytes.fromhex("20012d000321054100210e"))
    outcome = verify(length_wasm, wasm, "refuted", "N04-length-relation-wasm")
    assert outcome["diagnostic"]["obligation"].endswith("bv-byte-16")

    # The zlib header is part of the composed validity conjunction, not an
    # unchecked payload prefix.
    for suffix, artifact, before, after in [
        ("elf", elf, bytes.fromhex("ba78000000"), bytes.fromhex("ba79000000")),
        ("wasm", wasm, bytes.fromhex("41f800"), bytes.fromhex("41f900")),
    ]:
        mutant = work / f"n05-zlib-cmf.{suffix}"
        change_first(artifact, mutant, before, after)
        outcome = verify(mutant, artifact, "refuted", f"N05-zlib-cmf-{suffix}")
        assert outcome["diagnostic"]["obligation"].endswith("bv-byte-16")

    # Comparing the Adler high byte with the wrong transient scratch byte
    # breaks the Adler trailer relation while leaving the CRC relation intact.
    adler_elf = work / "n06-adler-order.elf"
    change_first(elf, adler_elf, bytes.fromhex("450fb6110fb65701"), bytes.fromhex("450fb6110fb65702"))
    outcome = verify(adler_elf, elf, "refuted", "N06-adler-order-elf")
    assert outcome["diagnostic"]["obligation"].endswith("bv-byte-16")
    adler_wasm = work / "n06-adler-order.wasm"
    change_nth(wasm, adler_wasm, bytes.fromhex("20002d0001"), bytes.fromhex("20002d0002"), 1)
    outcome = verify(adler_wasm, wasm, "refuted", "N06-adler-order-wasm")
    assert outcome["diagnostic"]["obligation"].endswith("bv-byte-16")

    # Moving the final supplied-CRC comparison one byte forward reads at len, outside input 0..len.
    for suffix, artifact, before, after in [
        ("elf", elf, bytes.fromhex("450fb65103"), bytes.fromhex("450fb65104")),
        ("wasm", wasm, bytes.fromhex("200b2d0003"), bytes.fromhex("200b2d0004")),
    ]:
        mutant = work / f"n07-read-past-len.{suffix}"
        change_first(artifact, mutant, before, after)
        verify(mutant, artifact, "refuted", f"N07-read-past-len-{suffix}")

    # The scratch CRC byte must be initialized before the big-endian comparison reads it.
    for suffix, artifact, before, after in [
        ("elf", elf, bytes.fromhex("884703"), bytes.fromhex("884702")),
        ("wasm", wasm, bytes.fromhex("3a0003"), bytes.fromhex("3a0002")),
    ]:
        mutant = work / f"n08-uninitialized-scratch.{suffix}"
        change_first(artifact, mutant, before, after)
        outcome = verify(mutant, artifact, "refuted", f"N08-uninitialized-scratch-{suffix}")
        assert outcome["diagnostic"]["obligation"] == "initialization"

    # Byte 17 and bytes after it are preservation obligations, not output slots.
    for suffix, artifact, before, after in [
        ("elf", elf, bytes.fromhex("884710"), bytes.fromhex("884711")),
        ("wasm", wasm, bytes.fromhex("3a0010"), bytes.fromhex("3a0011")),
    ]:
        mutant = work / f"n09-output17.{suffix}"
        change_first(artifact, mutant, before, after)
        verify(mutant, artifact, "refuted", f"N09-output17-{suffix}")

    # Input-dependent control flow is not a substitute for dataflow selection.
    branched_source = work / "branched.amber"
    text = SOURCE.read_text(encoding="utf-8")
    selected = """      local.get 12
      local.get 11
      i32.load8_u 0
      local.set 5
      local.get 5
      i32.const 0
      local.get 8
      select
      i32.store8 0
"""
    branched = """      local.get 8
      if
        local.get 12
        local.get 11
        i32.load8_u 0
        i32.store8 0
      end
"""
    assert text.count(selected) >= 1
    branched_source.write_bytes(text.replace(selected, branched, 1).encode())
    branch_wasm = work / "n10-branch.wasm"
    assert cli(tool, "build", branched_source, "wasm32-core", branch_wasm)["proof"] == "unknown"
    verify(branch_wasm, wasm, "unsupported", "N10-branch-on-validity")

    # The two-block composition has its own role/domain and replay input. Mutate
    # inside png_zlib2 rather than relying on incidental byte-pattern overlap
    # with the single-block implementation.
    for suffix, artifact, before, after in [
        ("elf", elf, bytes.fromhex("ba49000000"), bytes.fromhex("ba4a000000")),
        ("wasm", wasm, bytes.fromhex("41c900"), bytes.fromhex("41ca00")),
    ]:
        mutant = work / f"n13-zlib2-type.{suffix}"
        change_nth(artifact, mutant, before, after, 1)
        outcome = verify(mutant, artifact, "refuted", f"N13-zlib2-type-{suffix}")
        assert outcome["diagnostic"]["entry"] == "png_zlib2_span"
        assert outcome["diagnostic"]["obligation"].startswith("png_zlib2_span.length-")
        replay = cli_replay(tool, "replay", mutant, sidecar(artifact, ".layout.json"), LOCK,
                     Path(outcome["detail"]["replay"]))
        assert replay["detail"]["model_replayed"]
        assert replay["detail"]["input"]["input"] == "png_zlib2"



def _negative_s1(tool, prover, node, work, artifacts, results):
    elf = artifacts / "png-zlib.elf"
    wasm = artifacts / "png-zlib.wasm"

    def verify(mutant, original, status, name):
        return _negative_verify(tool, prover, work, results, mutant, original, status, name)

    # The non-final block NLEN byte is unique to the two-block x86 body.
    first_nlen = work / "n14-zlib2-first-nlen.elf"
    change_first(elf, first_nlen, bytes.fromhex("baf7000000"), bytes.fromhex("baf8000000"))
    outcome = verify(first_nlen, elf, "refuted", "N14-zlib2-first-nlen-elf")
    assert outcome["diagnostic"]["entry"] == "png_zlib2_span"
    replay = cli_replay(tool, "replay", first_nlen, sidecar(elf, ".layout.json"), LOCK,
                 Path(outcome["detail"]["replay"]))
    assert replay["detail"]["model_replayed"]
    assert replay["detail"]["input"]["input"] == "png_zlib2"

    # The second stored block's final-bit equality is part of validation. In
    # the Wasm body the load at inner offset 15 followed by constant 1 is
    # unique, so changing that constant cannot hit the single-block role.
    second_final = work / "n15-zlib2-second-final.wasm"
    change_first(wasm, second_final,
                 bytes.fromhex("20012d000f21054101"), bytes.fromhex("20012d000f21054100"))
    outcome = verify(second_final, wasm, "refuted", "N15-zlib2-second-final-wasm")
    assert outcome["diagnostic"]["entry"] == "png_zlib2_span"
    assert outcome["diagnostic"]["obligation"].startswith("png_zlib2_span.length-")
    replay = cli_replay(tool, "replay", second_final, sidecar(wasm, ".layout.json"), LOCK,
                 Path(outcome["detail"]["replay"]))
    assert replay["detail"]["model_replayed"]
    assert replay["detail"]["input"]["input"] == "png_zlib2"

    # The split-chunk composition has its own role/domain and replay input. The
    # third type-constant occurrence is the first envelope equality inside
    # png_zlib_split_span (single, two-block, then split).
    for suffix, artifact, before, after in [
        ("elf", elf, bytes.fromhex("ba49000000"), bytes.fromhex("ba4a000000")),
        ("wasm", wasm, bytes.fromhex("41c900"), bytes.fromhex("41ca00")),
    ]:
        mutant = work / f"n16-split-type.{suffix}"
        change_nth(artifact, mutant, before, after, 2)
        outcome = verify(mutant, artifact, "refuted", f"N16-split-type-{suffix}")
        assert outcome["diagnostic"]["entry"] == "png_zlib_split_span"
        assert outcome["diagnostic"]["obligation"].startswith("png_zlib_split_span.length-")
        replay = cli_replay(tool, "replay", mutant, sidecar(artifact, ".layout.json"), LOCK,
                     Path(outcome["detail"]["replay"]))
        assert replay["detail"]["model_replayed"]
        assert replay["detail"]["input"]["input"] == "png_zlib_split"

    # The split zlib CMF equality is the third occurrence of that immediate.
    split_cmf = work / "n17-split-zlib-cmf.wasm"
    change_nth(wasm, split_cmf, bytes.fromhex("41f800"), bytes.fromhex("41f900"), 2)
    outcome = verify(split_cmf, wasm, "refuted", "N17-split-zlib-cmf-wasm")
    assert outcome["diagnostic"]["entry"] == "png_zlib_split_span"
    replay = cli_replay(tool, "replay", split_cmf, sidecar(wasm, ".layout.json"), LOCK,
                 Path(outcome["detail"]["replay"]))
    assert replay["detail"]["model_replayed"]
    assert replay["detail"]["input"]["input"] == "png_zlib_split"

    # The exact local declaration is part of the validated module shape. A body
    # that uses locals while declaring none must not be type-checked against a
    # logically assumed local frame that the bytes do not declare.
    missing_locals = work / "n18-split-missing-locals.wasm"
    change_first(wasm, missing_locals, bytes.fromhex("010c7f200241236b"), bytes.fromhex("01007f200241236b"))
    outcome = verify(missing_locals, wasm, "unsupported", "N18-split-missing-locals")
    assert "locals" in outcome["diagnostic"]["message"]

    # The three-chunk composition has its own role/domain and replay input. In
    # the Wasm encoding the first type-constant occurrence inside png_zlib3 is
    # the fifth overall (single, two-block, two split envelopes, then zlib3).
    type3 = work / "n19-zlib3-type.wasm"
    change_nth(wasm, type3, bytes.fromhex("41c900"), bytes.fromhex("41ca00"), 4)
    outcome = verify(type3, wasm, "refuted", "N19-zlib3-type-wasm")
    assert outcome["diagnostic"]["entry"] == "png_zlib3_span"
    assert outcome["diagnostic"]["obligation"].startswith("png_zlib3_span.length-")
    replay = cli_replay(tool, "replay", type3, sidecar(wasm, ".layout.json"), LOCK,
                 Path(outcome["detail"]["replay"]))
    assert replay["detail"]["model_replayed"]
    assert replay["detail"]["input"]["input"] == "png_zlib3"

    # The three-chunk zlib CMF equality is the fourth occurrence of that
    # immediate (single, two-block, split, then zlib3).
    cmf3 = work / "n20-zlib3-cmf.wasm"
    change_nth(wasm, cmf3, bytes.fromhex("41f800"), bytes.fromhex("41f900"), 3)
    outcome = verify(cmf3, wasm, "refuted", "N20-zlib3-cmf-wasm")
    assert outcome["diagnostic"]["entry"] == "png_zlib3_span"
    replay = cli_replay(tool, "replay", cmf3, sidecar(wasm, ".layout.json"), LOCK,
                 Path(outcome["detail"]["replay"]))
    assert replay["detail"]["model_replayed"]
    assert replay["detail"]["input"]["input"] == "png_zlib3"

    # Four-IDAT mutations must refute the new role and replay with png_zlib4 inputs.
    type4 = work / "n21-zlib4-type.wasm"
    change_nth(wasm, type4, bytes.fromhex("41c900"), bytes.fromhex("41ca00"), 7)
    outcome = verify(type4, wasm, "refuted", "N21-zlib4-type-wasm")
    assert outcome["diagnostic"]["entry"] == "png_zlib4_span"
    replay = cli_replay(tool, "replay", type4, sidecar(wasm, ".layout.json"), LOCK,
                 Path(outcome["detail"]["replay"]))
    assert replay["detail"]["model_replayed"]
    assert replay["detail"]["input"]["input"] == "png_zlib4"
    cmf4 = work / "n22-zlib4-cmf.wasm"
    change_nth(wasm, cmf4, bytes.fromhex("41f800"), bytes.fromhex("41f900"), 4)
    outcome = verify(cmf4, wasm, "refuted", "N22-zlib4-cmf-wasm")
    assert outcome["diagnostic"]["entry"] == "png_zlib4_span"
    replay = cli_replay(tool, "replay", cmf4, sidecar(wasm, ".layout.json"), LOCK,
                 Path(outcome["detail"]["replay"]))
    assert replay["detail"]["model_replayed"]
    assert replay["detail"]["input"]["input"] == "png_zlib4"



def _negative_s2(tool, prover, node, work, artifacts, results):
    elf = artifacts / "png-zlib.elf"
    wasm = artifacts / "png-zlib.wasm"

    def verify(mutant, original, status, name):
        return _negative_verify(tool, prover, work, results, mutant, original, status, name)

    # The fixed-image container is the final role. Its copy loop reads the
    # scanline through a zero-offset load; moving that load by one byte makes
    # even a valid scanline copy the first pixel into byte 0. The final
    # zero-offset load occurrence is inside png_image_zlib_span.
    image_copy_load = work / "n23-image-copy-load.wasm"
    change_nth(wasm, image_copy_load, bytes.fromhex("2d0000"), bytes.fromhex("2d0001"), 77)
    outcome = verify(image_copy_load, wasm, "refuted", "N23-image-copy-load-wasm")
    assert outcome["diagnostic"]["entry"] == "png_image_zlib_span"
    assert outcome["diagnostic"]["obligation"] == "png_image_zlib_span.length-58.bv-byte-0"
    replay = cli_replay(tool, "replay", image_copy_load, sidecar(wasm, ".layout.json"), LOCK,
                 Path(outcome["detail"]["replay"]))
    assert replay["detail"]["model_replayed"]
    assert replay["detail"]["input"]["input"] == "png_image_zlib"

    # Advancing the copy input cursor by zero rather than one leaves byte 0
    # correct but duplicates it into byte 1. This reaches the image role's
    # nonlinear byte obligations rather than merely its memory-shape checks.
    image_copy_advance = work / "n24-image-copy-advance.wasm"
    change_nth(wasm, image_copy_advance,
               bytes.fromhex("200b41016a210b"), bytes.fromhex("200b41006a210b"), 26)
    outcome = verify(image_copy_advance, wasm, "refuted", "N24-image-copy-advance-wasm")
    assert outcome["diagnostic"]["entry"] == "png_image_zlib_span"
    assert outcome["diagnostic"]["obligation"] == "png_image_zlib_span.length-58.bv-byte-1"
    replay = cli_replay(tool, "replay", image_copy_advance, sidecar(wasm, ".layout.json"), LOCK,
                 Path(outcome["detail"]["replay"]))
    assert replay["detail"]["model_replayed"]
    assert replay["detail"]["model_replayed"]
    assert replay["detail"]["input"]["input"] == "png_image_zlib"

    # The Sub-filtered image has its own nonlinear reconstruction obligations.
    # The same copy-loop mutations are indexed inside the final filter1 body.
    filter1_copy_load = work / "n25-filter1-copy-load.wasm"
    change_nth(wasm, filter1_copy_load, bytes.fromhex("2d0000"), bytes.fromhex("2d0001"), 89)
    outcome = verify(filter1_copy_load, wasm, "refuted", "N25-filter1-copy-load-wasm")
    assert outcome["diagnostic"]["entry"] == "png_image_filter1_zlib_span"
    assert outcome["diagnostic"]["obligation"] == "png_image_filter1_zlib_span.length-58.bv-byte-0"
    replay = cli_replay(tool, "replay", filter1_copy_load, sidecar(wasm, ".layout.json"), LOCK,
                 Path(outcome["detail"]["replay"]))
    assert replay["detail"]["model_replayed"]
    assert replay["detail"]["input"]["input"] == "png_image_filter1_zlib"

    filter1_copy_advance = work / "n26-filter1-copy-advance.wasm"
    change_nth(wasm, filter1_copy_advance,
               bytes.fromhex("200b41016a210b"), bytes.fromhex("200b41006a210b"), 30)
    outcome = verify(filter1_copy_advance, wasm, "refuted", "N26-filter1-copy-advance-wasm")
    assert outcome["diagnostic"]["entry"] == "png_image_filter1_zlib_span"
    assert outcome["diagnostic"]["obligation"] == "png_image_filter1_zlib_span.length-59.bv-byte-1"
    replay = cli_replay(tool, "replay", filter1_copy_advance, sidecar(wasm, ".layout.json"), LOCK,
                 Path(outcome["detail"]["replay"]))
    assert replay["detail"]["model_replayed"]
    assert replay["detail"]["input"]["input"] == "png_image_filter1_zlib"

    # Average-filter mutations must refute the single-row role and replay with
    # its own input type. The first small-constant-three equality is the
    # scanline filter check in png_image_filter3_zlib_span; a later occurrence
    # is the row1 check in the Sub-Average role.
    filter3_type = work / "n27-filter3-type.wasm"
    change_nth(wasm, filter3_type, bytes.fromhex("4103210e"), bytes.fromhex("4101210e"), 0)
    outcome = verify(filter3_type, wasm, "refuted", "N27-filter3-type-wasm")
    assert outcome["diagnostic"]["entry"] == "png_image_filter3_zlib_span"
    replay = cli_replay(tool, "replay", filter3_type, sidecar(wasm, ".layout.json"), LOCK,
                 Path(outcome["detail"]["replay"]))
    assert replay["detail"]["model_replayed"]
    assert replay["detail"]["input"]["input"] == "png_image_filter3_zlib"

    # The x86 recurrence halves the previous reconstruction in edx. Shifting
    # eax instead leaves the predictor unshifted and changes later pixels.
    filter3_shift = work / "n28-filter3-shift.elf"
    change_first(elf, filter3_shift, bytes.fromhex("d1ea"), bytes.fromhex("d1e8"))
    outcome = verify(filter3_shift, elf, "refuted", "N28-filter3-shift-elf")
    assert outcome["diagnostic"]["entry"] == "png_image_filter3_zlib_span"
    replay = cli_replay(tool, "replay", filter3_shift, sidecar(elf, ".layout.json"), LOCK,
                 Path(outcome["detail"]["replay"]))
    assert replay["detail"]["model_replayed"]
    assert replay["detail"]["input"]["input"] == "png_image_filter3_zlib"

    # The second row's Up-filter equality is a distinct nonlinear validation
    # obligation in the two-row role. Changing its expected type rejects valid
    # inputs and must replay with the two-row input type.
    filter2_rows2_type = work / "n29-filter2-rows2-type.wasm"
    change_first(wasm, filter2_rows2_type,
                 bytes.fromhex("2d000021054102210e"), bytes.fromhex("2d000021054101210e"))
    outcome = verify(filter2_rows2_type, wasm, "refuted", "N29-filter2-rows2-type-wasm")
    assert outcome["diagnostic"]["entry"] == "png_image_filter2_rows2_zlib_span"
    replay = cli_replay(tool, "replay", filter2_rows2_type, sidecar(wasm, ".layout.json"), LOCK,
                 Path(outcome["detail"]["replay"]))
    assert replay["detail"]["model_replayed"]
    assert replay["detail"]["input"]["input"] == "png_image_filter2_rows2_zlib"

    # The x86 row1 loop advances r10 through row0 residuals. Incrementing the
    # row1 cursor a second time instead leaves the above byte fixed and skips a
    # residual, changing row1 reconstruction for lengths with width at least 2.
    filter2_rows2_above = work / "n30-filter2-rows2-above.elf"
    change_first(elf, filter2_rows2_above, bytes.fromhex("49ffc2"), bytes.fromhex("49ffc1"))
    outcome = verify(filter2_rows2_above, elf, "refuted", "N30-filter2-rows2-above-elf")
    assert outcome["diagnostic"]["entry"] == "png_image_filter2_rows2_zlib_span"
    replay = cli_replay(tool, "replay", filter2_rows2_above, sidecar(elf, ".layout.json"), LOCK,
                 Path(outcome["detail"]["replay"]))
    assert replay["detail"]["model_replayed"]
    assert replay["detail"]["input"]["input"] == "png_image_filter2_rows2_zlib"



def _negative_s3(tool, prover, node, work, artifacts, results):
    elf = artifacts / "png-zlib.elf"
    wasm = artifacts / "png-zlib.wasm"

    def verify(mutant, original, status, name):
        return _negative_verify(tool, prover, work, results, mutant, original, status, name)

    # The mixed Sub/Up row contract has the same distinct row1 type equality.
    # The same comparison shape also occurs in the filter2, Average/Up and
    # Paeth/Up entries, in that order; the Sub/Up row1 check is occurrence
    # index 1 in the combined module.
    sub_up_type = work / "n31-sub-up-type.wasm"
    change_nth(wasm, sub_up_type,
               bytes.fromhex("2d000021054102210e"), bytes.fromhex("2d000021054101210e"), 1)
    outcome = verify(sub_up_type, wasm, "refuted", "N31-sub-up-type-wasm")
    assert outcome["diagnostic"]["entry"] == "png_image_sub_up_rows2_zlib_span"
    replay = cli_replay(tool, "replay", sub_up_type, sidecar(wasm, ".layout.json"), LOCK,
                 Path(outcome["detail"]["replay"]))
    assert replay["detail"]["model_replayed"]
    assert replay["detail"]["input"]["input"] == "png_image_sub_up_rows2_zlib"

    # In the mixed role the row1 loop uses r10 as the row0 residual cursor.
    # Advancing the row1 residual cursor a second time instead freezes the
    # above input and skips row1 residuals for widths at least two.  The target
    # is the final inc-r10 inside the Sub/Up entry (global occurrence 9); later
    # occurrences belong to the Sub/Average entry.
    sub_up_above = work / "n32-sub-up-above.elf"
    change_nth(elf, sub_up_above, bytes.fromhex("49ffc2"), bytes.fromhex("48ffc6"), 9)
    outcome = verify(sub_up_above, elf, "refuted", "N32-sub-up-above-elf")
    assert outcome["diagnostic"]["entry"] == "png_image_sub_up_rows2_zlib_span"
    replay = cli_replay(tool, "replay", sub_up_above, sidecar(elf, ".layout.json"), LOCK,
                 Path(outcome["detail"]["replay"]))
    assert replay["detail"]["model_replayed"]
    assert replay["detail"]["input"]["input"] == "png_image_sub_up_rows2_zlib"

    # The mixed Sub/Average row contract requires PNG Average type 3 on row1.
    # The later Up/Average role has the same row1 comparison, so target the
    # first occurrence rather than relying on this role to be final.
    sub_avg_type = work / "n33-sub-avg-type.wasm"
    change_first(wasm, sub_avg_type,
                bytes.fromhex("2d000021054103210e"), bytes.fromhex("2d000021054102210e"))
    outcome = verify(sub_avg_type, wasm, "refuted", "N33-sub-avg-type-wasm")
    assert outcome["diagnostic"]["entry"] == "png_image_sub_avg_rows2_zlib_span"
    replay = cli_replay(tool, "replay", sub_avg_type, sidecar(wasm, ".layout.json"), LOCK,
                 Path(outcome["detail"]["replay"]))
    assert replay["detail"]["model_replayed"]
    assert replay["detail"]["input"]["input"] == "png_image_sub_avg_rows2_zlib"

    # The row1 Average loop shifts the left-plus-above sum before adding the
    # residual.  Shifting the residual scratch instead changes reconstruction
    # for widths at least two while preserving all envelope validation.  The
    # short shift encoding also occurs in the later Up/Paeth width derivation,
    # so target the unique surrounding row1 recurrence bytes.
    sub_avg_shift = work / "n34-sub-avg-shift.elf"
    change_first(elf, sub_avg_shift,
                 bytes.fromhex("0fb60701c2d1ea0fb606"), bytes.fromhex("0fb60701c2d1e80fb606"))
    outcome = verify(sub_avg_shift, elf, "refuted", "N34-sub-avg-shift-elf")
    assert outcome["diagnostic"]["entry"] == "png_image_sub_avg_rows2_zlib_span"
    replay = cli_replay(tool, "replay", sub_avg_shift, sidecar(elf, ".layout.json"), LOCK,
                 Path(outcome["detail"]["replay"]))
    assert replay["detail"]["model_replayed"]
    assert replay["detail"]["input"]["input"] == "png_image_sub_avg_rows2_zlib"

    # The final mixed row contract requires PNG Paeth type 4 on row1. The
    # type-4 comparison inside the final Up/Paeth entry is unique in the
    # combined module, so changing it must reject valid inputs and replay with
    # the Up/Paeth input type.
    up_paeth_type = work / "n35-up-paeth-type.wasm"
    change_first(wasm, up_paeth_type,
                 bytes.fromhex("2d000021054104210e"), bytes.fromhex("2d000021054102210e"))
    outcome = verify(up_paeth_type, wasm, "refuted", "N35-up-paeth-type-wasm")
    assert outcome["diagnostic"]["entry"] == "png_image_up_paeth_rows2_zlib_span"
    assert outcome["diagnostic"]["obligation"] == "png_image_up_paeth_rows2_zlib_span.length-60.bv-byte-0"
    replay = cli_replay(tool, "replay", up_paeth_type, sidecar(wasm, ".layout.json"), LOCK,
                 Path(outcome["detail"]["replay"]))
    assert replay["detail"]["model_replayed"]
    assert replay["detail"]["input"]["input"] == "png_image_up_paeth_rows2_zlib"

    # The peeled first row1 byte advances rdx to the next row1 residual before
    # the unrolled Paeth iterations. Advancing the row0 cursor instead keeps
    # the residual fixed and corrupts reconstruction for widths at least two.
    up_paeth_residual = work / "n36-up-paeth-residual.elf"
    change_first(elf, up_paeth_residual,
                 bytes.fromhex("4401c8880748ffc24c89c1"), bytes.fromhex("4401c8880748ffc64c89c1"))
    outcome = verify(up_paeth_residual, elf, "refuted", "N36-up-paeth-residual-elf")
    assert outcome["diagnostic"]["entry"] == "png_image_up_paeth_rows2_zlib_span"
    assert outcome["diagnostic"]["obligation"] == "png_image_up_paeth_rows2_zlib_span.length-62.bv-byte-3"
    replay = cli_replay(tool, "replay", up_paeth_residual, sidecar(elf, ".layout.json"), LOCK,
                 Path(outcome["detail"]["replay"]))
    assert replay["detail"]["model_replayed"]
    assert replay["detail"]["input"]["input"] == "png_image_up_paeth_rows2_zlib"

    # The mixed Sub/Paeth row contract requires PNG Sub type 1 on row0. The
    # same comparison shape occurs in the filter1, Sub/Up, Sub/Average and
    # Sub/Sub implementations as well; the Sub/Paeth occurrence is the fourth
    # one (index 3) in the combined module.
    sub_paeth_type = work / "n37-sub-paeth-type.wasm"
    change_nth(wasm, sub_paeth_type,
               bytes.fromhex("2d000721054101210e"), bytes.fromhex("2d000721054102210e"), 3)
    outcome = verify(sub_paeth_type, wasm, "refuted", "N37-sub-paeth-type-wasm")
    assert outcome["diagnostic"]["entry"] == "png_image_sub_paeth_rows2_zlib_span"
    assert outcome["diagnostic"]["obligation"] == "png_image_sub_paeth_rows2_zlib_span.length-60.bv-byte-0"
    replay = cli_replay(tool, "replay", sub_paeth_type, sidecar(wasm, ".layout.json"), LOCK,
                 Path(outcome["detail"]["replay"]))
    assert replay["detail"]["model_replayed"]
    assert replay["detail"]["input"]["input"] == "png_image_sub_paeth_rows2_zlib"

    # Row0 Sub reconstruction adds the prior reconstructed byte read from
    # output scratch. Doubling the residual instead breaks the recurrence.
    sub_paeth_recurrence = work / "n38-sub-paeth-recurrence.elf"
    change_first(elf, sub_paeth_recurrence,
                 bytes.fromhex("0fb6470801c289d0884709"), bytes.fromhex("0fb6470801d289d0884709"))
    outcome = verify(sub_paeth_recurrence, elf, "refuted", "N38-sub-paeth-recurrence-elf")
    assert outcome["diagnostic"]["entry"] == "png_image_sub_paeth_rows2_zlib_span"
    assert outcome["diagnostic"]["obligation"] == "png_image_sub_paeth_rows2_zlib_span.length-62.bv-byte-1"
    replay = cli_replay(tool, "replay", sub_paeth_recurrence, sidecar(elf, ".layout.json"), LOCK,
                 Path(outcome["detail"]["replay"]))
    assert replay["detail"]["model_replayed"]
    assert replay["detail"]["input"]["input"] == "png_image_sub_paeth_rows2_zlib"



def _negative_s4(tool, prover, node, work, artifacts, results):
    elf = artifacts / "png-zlib.elf"
    wasm = artifacts / "png-zlib.wasm"

    def verify(mutant, original, status, name):
        return _negative_verify(tool, prover, work, results, mutant, original, status, name)

    # The final mixed row contract requires PNG Up type 2 on row0.  The same
    # comparison shape occurs in the filter2, Up/Paeth, Up/Average and
    # reverse Up/Sub entries in that order, so the Up/Average implementation
    # is occurrence index 2.  Changing it to type 1 rejects valid inputs at
    # the first output byte obligation.
    up_avg_type = work / "n39-up-avg-type.wasm"
    change_nth(wasm, up_avg_type,
               bytes.fromhex("2d000721054102210e"), bytes.fromhex("2d000721054101210e"), 2)
    outcome = verify(up_avg_type, wasm, "refuted", "N39-up-avg-type-wasm")
    assert outcome["diagnostic"]["entry"] == "png_image_up_avg_rows2_zlib_span"
    assert outcome["diagnostic"]["obligation"] == "png_image_up_avg_rows2_zlib_span.length-60.bv-byte-0"
    replay = cli_replay(tool, "replay", up_avg_type, sidecar(wasm, ".layout.json"), LOCK,
                 Path(outcome["detail"]["replay"]))
    assert replay["detail"]["model_replayed"]
    assert replay["detail"]["input"]["input"] == "png_image_up_avg_rows2_zlib"

    # The row1 Average loop shifts the left-plus-above sum before adding the
    # residual.  Shifting the residual scratch instead changes reconstruction
    # for widths at least two.  The same recurrence bytes occur in the earlier
    # Sub/Average implementation, so target the final occurrence.
    up_avg_shift = work / "n40-up-avg-shift.elf"
    change_nth(elf, up_avg_shift,
                bytes.fromhex("0fb60701c2d1ea0fb606"), bytes.fromhex("0fb60701c2d1e80fb606"), 1)
    outcome = verify(up_avg_shift, elf, "refuted", "N40-up-avg-shift-elf")
    assert outcome["diagnostic"]["entry"] == "png_image_up_avg_rows2_zlib_span"
    assert outcome["diagnostic"]["obligation"] == "png_image_up_avg_rows2_zlib_span.length-62.bv-byte-3"
    replay = cli_replay(tool, "replay", up_avg_shift, sidecar(elf, ".layout.json"), LOCK,
                 Path(outcome["detail"]["replay"]))
    assert replay["detail"]["model_replayed"]
    assert replay["detail"]["input"]["input"] == "png_image_up_avg_rows2_zlib"

    # The final mixed row contract requires PNG Average type 3 on row0.  The
    # same comparison shape occurs in the earlier Sub/Average row1 check, so
    # the last occurrence is the final Avg/Paeth implementation.  Changing it
    # to type 1 rejects valid inputs at the first output byte obligation.
    avg_paeth_type = work / "n41-avg-paeth-type.wasm"
    change_nth(wasm, avg_paeth_type,
                bytes.fromhex("2d000721054103210e"), bytes.fromhex("2d000721054101210e"), 1)
    outcome = verify(avg_paeth_type, wasm, "refuted", "N41-avg-paeth-type-wasm")
    assert outcome["diagnostic"]["entry"] == "png_image_avg_paeth_rows2_zlib_span"
    assert outcome["diagnostic"]["obligation"] == "png_image_avg_paeth_rows2_zlib_span.length-60.bv-byte-0"
    replay = cli_replay(tool, "replay", avg_paeth_type, sidecar(wasm, ".layout.json"), LOCK,
                 Path(outcome["detail"]["replay"]))
    assert replay["detail"]["model_replayed"]
    assert replay["detail"]["input"]["input"] == "png_image_avg_paeth_rows2_zlib"

    # The row0 Average loop shifts the previous reconstructed byte before
    # adding the residual.  Shifting the residual instead breaks the
    # recurrence for widths at least two.  The shift-in-loop byte pattern is
    # unique to the final Avg/Paeth entry.
    avg_paeth_shift = work / "n42-avg-paeth-shift.elf"
    change_last(elf, avg_paeth_shift,
                bytes.fromhex("0fb64708d1e801c289d0884709"), bytes.fromhex("0fb64708d1ea01c289d0884709"))
    outcome = verify(avg_paeth_shift, elf, "refuted", "N42-avg-paeth-shift-elf")
    assert outcome["diagnostic"]["entry"] == "png_image_avg_paeth_rows2_zlib_span"
    assert outcome["diagnostic"]["obligation"] == "png_image_avg_paeth_rows2_zlib_span.length-62.bv-byte-1"
    replay = cli_replay(tool, "replay", avg_paeth_shift, sidecar(elf, ".layout.json"), LOCK,
                 Path(outcome["detail"]["replay"]))
    assert replay["detail"]["model_replayed"]
    assert replay["detail"]["input"]["input"] == "png_image_avg_paeth_rows2_zlib"

    # The diagonal Sub/Sub contract requires PNG Sub type 1 on row0.  The same
    # comparison shape occurs in every earlier type-1 row check, so the last
    # occurrence is the final Sub/Sub implementation.  Changing it to type 2
    # rejects valid inputs at the first output byte obligation.
    sub_sub_type = work / "n43-sub-sub-type.wasm"
    change_last(wasm, sub_sub_type,
                bytes.fromhex("2d000721054101210e"), bytes.fromhex("2d000721054102210e"))
    outcome = verify(sub_sub_type, wasm, "refuted", "N43-sub-sub-type-wasm")
    assert outcome["diagnostic"]["entry"] == "png_image_sub_sub_rows2_zlib_span"
    assert outcome["diagnostic"]["obligation"] == "png_image_sub_sub_rows2_zlib_span.length-60.bv-byte-0"
    replay = cli_replay(tool, "replay", sub_sub_type, sidecar(wasm, ".layout.json"), LOCK,
                 Path(outcome["detail"]["replay"]))
    assert replay["detail"]["model_replayed"]
    assert replay["detail"]["input"]["input"] == "png_image_sub_sub_rows2_zlib"

    # The row1 Sub loop advances its residual cursor with inc rsi.  Both row
    # loops share the same body, so the last occurrence of the loop-tail
    # sequence belongs to the row1 loop of the final Sub/Sub entry.
    # Replacing the cursor increment with inc r10 rereads the first residual
    # for later pixels and breaks the recurrence at widths at least two.
    sub_sub_cursor = work / "n44-sub-sub-cursor.elf"
    # The loop-tail sequence also occurs in the later reverse-order entries,
    # so the Sub/Sub row1 loop is occurrence index 6 (the second Sub/Sub
    # occurrence), not the last occurrence in the combined module.
    change_nth(elf, sub_sub_cursor,
               bytes.fromhex("880748ffc648ffc748ffc9"), bytes.fromhex("880749ffc248ffc748ffc9"), 6)
    outcome = verify(sub_sub_cursor, elf, "refuted", "N44-sub-sub-cursor-elf")
    assert outcome["diagnostic"]["entry"] == "png_image_sub_sub_rows2_zlib_span"
    assert outcome["diagnostic"]["obligation"] == "png_image_sub_sub_rows2_zlib_span.length-62.bv-byte-3"
    replay = cli_replay(tool, "replay", sub_sub_cursor, sidecar(elf, ".layout.json"), LOCK,
                 Path(outcome["detail"]["replay"]))
    assert replay["detail"]["model_replayed"]
    assert replay["detail"]["input"]["input"] == "png_image_sub_sub_rows2_zlib"

    # Both rows of the final diagonal pair require PNG Average type 3 on row0.
    # The same comparison occurs in the earlier filter3 and Average/Paeth
    # implementations, so the last occurrence is the Average/Average
    # implementation.  Changing it to type 1 rejects valid inputs at the
    # first output byte obligation.
    avg_avg_type = work / "n45-avg-avg-type.wasm"
    change_nth(wasm, avg_avg_type,
               bytes.fromhex("2d000721054103210e"), bytes.fromhex("2d000721054101210e"), 2)
    outcome = verify(avg_avg_type, wasm, "refuted", "N45-avg-avg-type-wasm")
    assert outcome["diagnostic"]["entry"] == "png_image_avg_avg_rows2_zlib_span"
    assert outcome["diagnostic"]["obligation"] == "png_image_avg_avg_rows2_zlib_span.length-60.bv-byte-0"
    replay = cli_replay(tool, "replay", avg_avg_type, sidecar(wasm, ".layout.json"), LOCK,
                 Path(outcome["detail"]["replay"]))
    assert replay["detail"]["model_replayed"]
    assert replay["detail"]["input"]["input"] == "png_image_avg_avg_rows2_zlib"

    # The row0 Average recurrence halves the prior reconstructed byte before
    # adding the residual.  Shifting the residual scratch instead destroys
    # the recurrence; the same accumulator-shift shape occurs only inside the
    # Average/Average entry, so the first occurrence is the row0 loop.
    avg_avg_shift = work / "n46-avg-avg-shift.elf"
    change_first(elf, avg_avg_shift,
                 bytes.fromhex("4489c8d1e801c2"), bytes.fromhex("4489c8d1ea01c2"))
    outcome = verify(avg_avg_shift, elf, "refuted", "N46-avg-avg-shift-elf")
    assert outcome["diagnostic"]["entry"] == "png_image_avg_avg_rows2_zlib_span"
    assert outcome["diagnostic"]["obligation"] == "png_image_avg_avg_rows2_zlib_span.length-60.bv-byte-0"
    replay = cli_replay(tool, "replay", avg_avg_shift, sidecar(elf, ".layout.json"), LOCK,
                 Path(outcome["detail"]["replay"]))
    assert replay["detail"]["model_replayed"]
    assert replay["detail"]["input"]["input"] == "png_image_avg_avg_rows2_zlib"



def _negative_s5(tool, prover, node, work, artifacts, results):
    elf = artifacts / "png-zlib.elf"
    wasm = artifacts / "png-zlib.wasm"

    def verify(mutant, original, status, name):
        return _negative_verify(tool, prover, work, results, mutant, original, status, name)

    # The row0 Paeth filter type equality uses i32.const 4.  Both rows use
    # type 4 here, but this byte pattern for the row0 fixed-offset comparison
    # is unique across the module because every other Paeth row1 comparison
    # goes through the variable row1-filter pointer shape.
    paeth_paeth_type = work / "n47-paeth-paeth-type.wasm"
    change_first(wasm, paeth_paeth_type,
                 bytes.fromhex("2d000721054104210e"), bytes.fromhex("2d000721054101210e"))
    outcome = verify(paeth_paeth_type, wasm, "refuted", "N47-paeth-paeth-type-wasm")
    assert outcome["diagnostic"]["entry"] == "png_image_paeth_paeth_rows2_zlib_span"
    assert outcome["diagnostic"]["obligation"] == "png_image_paeth_paeth_rows2_zlib_span.length-60.bv-byte-0"
    replay = cli_replay(tool, "replay", paeth_paeth_type, sidecar(wasm, ".layout.json"), LOCK,
                 Path(outcome["detail"]["replay"]))
    assert replay["detail"]["model_replayed"]
    assert replay["detail"]["input"]["input"] == "png_image_paeth_paeth_rows2_zlib"

    # Row0 Paeth reconstruction with the implicit zero above row degenerates
    # to the Sub recurrence, so its loop body is byte-identical to the Sub
    # row0 loops.  The last occurrence belongs to the Paeth/Paeth entry;
    # doubling the residual instead breaks the recurrence at widths at least
    # two.
    paeth_paeth_recurrence = work / "n48-paeth-paeth-recurrence.elf"
    change_last(elf, paeth_paeth_recurrence,
                bytes.fromhex("0fb6470801c289d0884709"), bytes.fromhex("0fb6470801d289d0884709"))
    outcome = verify(paeth_paeth_recurrence, elf, "refuted", "N48-paeth-paeth-recurrence-elf")
    assert outcome["diagnostic"]["entry"] == "png_image_paeth_paeth_rows2_zlib_span"
    assert outcome["diagnostic"]["obligation"] == "png_image_paeth_paeth_rows2_zlib_span.length-62.bv-byte-1"
    replay = cli_replay(tool, "replay", paeth_paeth_recurrence, sidecar(elf, ".layout.json"), LOCK,
                 Path(outcome["detail"]["replay"]))
    assert replay["detail"]["model_replayed"]
    assert replay["detail"]["input"]["input"] == "png_image_paeth_paeth_rows2_zlib"

    # Up/Sub is the last entry whose row0 validation compares against filter
    # type 2, so the last row0 type-2 equality check belongs to it; weakening
    # the immediate to type 1 admits a wrong filter byte at every width.
    up_sub_type = work / "n49-up-sub-type.wasm"
    change_last(wasm, up_sub_type,
                bytes.fromhex("2d000721054102210e"), bytes.fromhex("2d000721054101210e"))
    outcome = verify(up_sub_type, wasm, "refuted", "N49-up-sub-type-wasm")
    assert outcome["diagnostic"]["entry"] == "png_image_up_sub_rows2_zlib_span"
    assert outcome["diagnostic"]["obligation"] == "png_image_up_sub_rows2_zlib_span.length-60.bv-byte-0"
    replay = cli_replay(tool, "replay", up_sub_type, sidecar(wasm, ".layout.json"), LOCK,
                 Path(outcome["detail"]["replay"]))
    assert replay["detail"]["model_replayed"]
    assert replay["detail"]["input"]["input"] == "png_image_up_sub_rows2_zlib"

    # In Average/Up the row1 Up loop re-derives the row0 Average recurrence
    # inline, so the entry contains a second half-shift sequence; the last
    # occurrence is that inline re-derivation.  Shifting the wrong register
    # corrupts the reconstructed row0 pixel feeding row1 even at width one.
    avg_up_shift = work / "n50-avg-up-shift.elf"
    change_last(elf, avg_up_shift,
                bytes.fromhex("4489c8d1e801c2"), bytes.fromhex("4489c8d1ea01c2"))
    outcome = verify(avg_up_shift, elf, "refuted", "N50-avg-up-shift-elf")
    assert outcome["diagnostic"]["entry"] == "png_image_avg_up_rows2_zlib_span"
    assert outcome["diagnostic"]["obligation"] == "png_image_avg_up_rows2_zlib_span.length-60.bv-byte-1"
    replay = cli_replay(tool, "replay", avg_up_shift, sidecar(elf, ".layout.json"), LOCK,
                 Path(outcome["detail"]["replay"]))
    assert replay["detail"]["model_replayed"]
    assert replay["detail"]["input"]["input"] == "png_image_avg_up_rows2_zlib"

    # Wrong mask immediates must never verify.  The modulo-256 reductions use
    # the imm32 encoding `81 e2 ff 00 00 00` because the sign-extended imm8
    # form cannot represent 255 (83 e2 ff is `and edx, 0xffffffff` on a CPU).
    # Widening the mask drops the reduction, so the mutated artifact disagrees
    # with the specification; because only exact whitelisted encodings are
    # decodable, the candidate is reported unsupported rather than verified.
    mask_widened = work / "n51-mask-widened.elf"
    change_first(elf, mask_widened,
                 bytes.fromhex("81e2ff000000"), bytes.fromhex("81e2ffffffff"))
    outcome = verify(mask_widened, elf, "unsupported", "N51-mask-widened-elf")
    assert outcome["diagnostic"]["obligation"] == "artifact-profile"
    assert "unsupported zlib instruction" in outcome["diagnostic"]["message"]

    # Artifact-first audit rejects substitution inside the shared nonlinear bitvector table.
    proof = sidecar(elf, ".proof.json")
    evidence = json.loads(proof.read_bytes())
    assert evidence["bitvectors"][1] != evidence["bitvectors"][2]
    evidence["bitvectors"][1], evidence["bitvectors"][2] = evidence["bitvectors"][2], evidence["bitvectors"][1]
    tampered = work / "n11-bitvector-substitution.proof.json"
    write(tampered, evidence)
    outcome = cli(tool, "audit", elf, sidecar(elf, ".layout.json"), LOCK, tampered, code=1)
    assert outcome["proof"] != "verified"
    results["N11-bitvector-substitution"] = outcome["diagnostic"]

    # Proofs are artifact/layout/target/model bindings, not reusable witnesses.
    change_first(elf, work / "n01-type.elf",
                 bytes.fromhex("ba49000000"), bytes.fromhex("ba4a000000"))
    stale = cli(tool, "audit", work / "n01-type.elf", sidecar(elf, ".layout.json"), LOCK, proof, code=1)
    assert "binding" in stale["diagnostic"]["message"]
    results["N12-stale-proof"] = stale["diagnostic"]
    wrong_target = cli(tool, "audit", elf, sidecar(elf, ".layout.json"), LOCK, sidecar(wasm, ".proof.json"), code=1)
    assert "binding" in wrong_target["diagnostic"]["message"]
    results["N12-wrong-target-proof"] = wrong_target["diagnostic"]




# Frozen regression expectation: the mutation suite must produce exactly these
# case IDs across all shards.  Editing shards or adding mutations requires
# updating this list deliberately - count-only checks cannot detect a case
# silently replaced by a duplicate of another.
EXPECTED_NEGATIVE_CASES = [
    "N01-type-elf",
    "N01-type-wasm",
    "N02-validity-zero-elf",
    "N02-validity-zero-wasm",
    "N03-crc-polynomial-elf",
    "N03-crc-polynomial-wasm",
    "N04-length-relation-wasm",
    "N05-zlib-cmf-elf",
    "N05-zlib-cmf-wasm",
    "N06-adler-order-elf",
    "N06-adler-order-wasm",
    "N07-read-past-len-elf",
    "N07-read-past-len-wasm",
    "N08-uninitialized-scratch-elf",
    "N08-uninitialized-scratch-wasm",
    "N09-output17-elf",
    "N09-output17-wasm",
    "N10-branch-on-validity",
    "N11-bitvector-substitution",
    "N12-stale-proof",
    "N12-wrong-target-proof",
    "N13-zlib2-type-elf",
    "N13-zlib2-type-wasm",
    "N14-zlib2-first-nlen-elf",
    "N15-zlib2-second-final-wasm",
    "N16-split-type-elf",
    "N16-split-type-wasm",
    "N17-split-zlib-cmf-wasm",
    "N18-split-missing-locals",
    "N19-zlib3-type-wasm",
    "N20-zlib3-cmf-wasm",
    "N21-zlib4-type-wasm",
    "N22-zlib4-cmf-wasm",
    "N23-image-copy-load-wasm",
    "N24-image-copy-advance-wasm",
    "N25-filter1-copy-load-wasm",
    "N26-filter1-copy-advance-wasm",
    "N27-filter3-type-wasm",
    "N28-filter3-shift-elf",
    "N29-filter2-rows2-type-wasm",
    "N30-filter2-rows2-above-elf",
    "N31-sub-up-type-wasm",
    "N32-sub-up-above-elf",
    "N33-sub-avg-type-wasm",
    "N34-sub-avg-shift-elf",
    "N35-up-paeth-type-wasm",
    "N36-up-paeth-residual-elf",
    "N37-sub-paeth-type-wasm",
    "N38-sub-paeth-recurrence-elf",
    "N39-up-avg-type-wasm",
    "N40-up-avg-shift-elf",
    "N41-avg-paeth-type-wasm",
    "N42-avg-paeth-shift-elf",
    "N43-sub-sub-type-wasm",
    "N44-sub-sub-cursor-elf",
    "N45-avg-avg-type-wasm",
    "N46-avg-avg-shift-elf",
    "N47-paeth-paeth-type-wasm",
    "N48-paeth-paeth-recurrence-elf",
    "N49-up-sub-type-wasm",
    "N50-avg-up-shift-elf",
    "N51-mask-widened-elf"
]


def negatives(tool, prover, node, work, artifacts, segments=None):
    """Run the mutation cases.  segments=None runs everything (legacy
    single-job behavior); otherwise only the listed shard indices run.
    """
    results = {}
    parts = [_negative_s0, _negative_s1, _negative_s2, _negative_s3, _negative_s4, _negative_s5]
    wanted = range(len(parts)) if segments is None else segments
    for index in wanted:
        parts[index](tool, prover, node, work, artifacts, results)
    write(work / "negative-results.json", results)
    return results




def main():
    parser = argparse.ArgumentParser()
    for name in ("tool", "prover", "node", "out"):
        parser.add_argument(f"--{name}", type=Path)
    parser.add_argument("--positive-only", action="store_true",
                        help="run the positive pipeline only; the artifacts it produces are the handoff to negative shards")
    parser.add_argument("--negative-shards", type=str, default=None,
                        help="comma-separated shard indices (0-5): run only those mutation shards")
    parser.add_argument("--artifacts", type=Path, default=None,
                        help="artifacts directory produced by the positive run, for shard-only execution")
    parser.add_argument("--check-coverage", type=str, default=None,
                        help="comma-separated negative-coverage.json files: validate their union reconstructs the frozen mutation suite exactly once")
    args = parser.parse_args()
    if args.check_coverage is not None:
        # tool/prover/node/out are unused here but remain required; pass
        # placeholder paths when only checking coverage.
        seen = []
        for part in args.check_coverage.split(","):
            cov = json.loads(Path(part).read_text(encoding="utf-8"))
            seen += cov["cases"]
        expected = set(EXPECTED_NEGATIVE_CASES)
        duplicates = sorted(k for k in set(seen) if seen.count(k) > 1)
        missing = sorted(expected - set(seen))
        extra = sorted(set(seen) - expected)
        ok = not duplicates and not missing and not extra
        verdict = {"ok": ok, "total": len(seen), "duplicates": duplicates,
                   "missing": missing, "extra": extra}
        print(json.dumps(verdict, indent=1))
        sys.exit(0 if ok else 1)
    missing = [name for name in ("tool", "prover", "node", "out") if getattr(args, name) is None]
    assert not missing, f"missing required arguments for execution: {missing}"
    tool, prover, node, work = (path.resolve() for path in (args.tool, args.prover, args.node, args.out))
    work.mkdir(parents=True, exist_ok=True)
    if args.negative_shards is not None:
        assert args.artifacts is not None, "--negative-shards requires --artifacts from the positive run"
        shards = [int(part) for part in args.negative_shards.split(",")]
        artifacts = args.artifacts.resolve()
        results = negatives(tool, prover, node, work, artifacts, segments=shards)
        coverage = sorted(results.keys())
        unexpected = sorted(set(coverage) - set(EXPECTED_NEGATIVE_CASES))
        assert not unexpected, f"shard emitted cases outside the frozen expectation: {unexpected}"
        assert len(coverage) == len(set(coverage)), "duplicate case IDs inside one shard"
        write(work / "negative-coverage.json", {"shards": shards, "cases": coverage, "count": len(coverage)})
        print(f"png zlib negative shards {shards}: {len(coverage)} cases passed")
        return
    artifacts, linux = positive(tool, prover, node, work)
    if args.positive_only:
        print("png zlib positive pipeline passed; artifacts ready for negative shards")
        print("Linux ELF execution " + ("passed" if linux else "not_run"))
        return
    negatives(tool, prover, node, work, artifacts)
    print("png zlib ELF/Wasm proofs, audits, model tests, Wasm engine, gate and mutations passed")
    print("Linux ELF execution " + ("passed" if linux else "not_run"))


if __name__ == "__main__":
    main()
