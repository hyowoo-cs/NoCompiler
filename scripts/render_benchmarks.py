#!/usr/bin/env python3
"""Render the animated benchmark figures used in the README.

    python3 scripts/render_benchmarks.py

Writes media/bench-memory-safety.gif and media/bench-equivalence.gif.
Needs Pillow, fonts-inter and fonts-noto-core.
Numbers below must be kept in sync with the README.
"""

from __future__ import annotations

import os
import pathlib
import sys

from PIL import Image, ImageDraw, ImageFont

ROOT = pathlib.Path(__file__).resolve().parents[1]
OUT = ROOT / "media"

S = 2  # supersampling factor; frames are drawn at S× and downscaled
W = 1200
FRAME_MS = 40

# ---------------------------------------------------------------- palette
BG = "#0d1117"
GRID = "#21262d"
TEXT = "#e6edf3"
MUTED = "#8b949e"
DIM = "#484f58"
GREEN = "#3fb950"
BLUE = "#58a6ff"

INTER_DIR = os.environ.get("INTER_DIR", "/usr/share/fonts/opentype/inter")
INTER = INTER_DIR + "/Inter-{}.otf"


def font(path: str, size: float) -> ImageFont.FreeTypeFont:
    return ImageFont.truetype(path, round(size * S))


def inter(weight: str, size: float) -> ImageFont.FreeTypeFont:
    return font(INTER.format(weight), size)


def ease_out(t: float) -> float:
    t = min(max(t, 0.0), 1.0)
    return 1 - (1 - t) ** 3


def mix(c1: str, c2: str, t: float) -> tuple[int, int, int]:
    a = [int(c1[i : i + 2], 16) for i in (1, 3, 5)]
    b = [int(c2[i : i + 2], 16) for i in (1, 3, 5)]
    t = min(max(t, 0.0), 1.0)
    return tuple(round(x + (y - x) * t) for x, y in zip(a, b))


class Canvas:
    def __init__(self, h: int):
        self.h = h
        self.im = Image.new("RGB", (W * S, h * S), BG)
        self.d = ImageDraw.Draw(self.im)

    def text(self, xy, s, f, fill=TEXT, anchor="la"):
        self.d.text((xy[0] * S, xy[1] * S), s, font=f, fill=fill, anchor=anchor)

    def width(self, s, f) -> float:
        return self.d.textlength(s, font=f) / S

    def rrect(self, x0, y0, x1, y1, r, fill):
        if x1 - x0 < 0.5:
            return
        r = min(r, (x1 - x0) / 2, (y1 - y0) / 2)
        self.d.rounded_rectangle(
            (x0 * S, y0 * S, x1 * S, y1 * S), radius=r * S, fill=fill
        )

    def line(self, x0, y0, x1, y1, fill, w=1):
        self.d.line((x0 * S, y0 * S, x1 * S, y1 * S), fill=fill, width=w * S)

    def frame(self) -> Image.Image:
        return self.im.resize((W, self.h), Image.LANCZOS)


def save_gif(frames: list[Image.Image], hold_ms: int, path: pathlib.Path):
    # One shared palette (taken from the final, fullest frame) keeps colours
    # stable between frames and lets the encoder diff them efficiently.
    pal = frames[-1].quantize(colors=128, method=Image.Quantize.MEDIANCUT)
    q = [f.quantize(palette=pal, dither=Image.Dither.NONE) for f in frames]
    durations = [FRAME_MS] * (len(q) - 1) + [hold_ms]
    q[0].save(
        path,
        save_all=True,
        append_images=q[1:],
        duration=durations,
        loop=0,
        optimize=True,
        disposal=1,
    )
    print(f"wrote {path.relative_to(ROOT)}  ({len(q)} frames, {path.stat().st_size // 1024} KiB)")


# ======================================================= memory safety
NOTO_DIR = os.environ.get("NOTO_DIR", "/usr/share/fonts/truetype/noto")


def noto(weight: str, size: float) -> ImageFont.FreeTypeFont:
    return font(f"{NOTO_DIR}/NotoSans-{weight}.ttf", size)


def memory_safety():
    H = 360  # keep the height: the README embeds the GIF at a fixed width
    total = 29
    # (label, accepted, mark); from benchmarks/memory-safety/{musl,relibc}-rv64/README.md
    rows = [
        ("musl RV64", 23, ""),
        ("musl AArch64", 20, ""),
        ("relibc RV64", 20, ""),
    ]
    cell, gap = 22, 6
    grid_x = 222
    top, pitch, bar_h = 146, 50, 36
    stagger = 7
    n_frames = 6 + stagger * (len(rows) - 1) + int((total - 1) * 1.1) + 8

    frames = []
    for fi in range(n_frames):
        c = Canvas(H)
        c.text((56, 66), "Memory safety of compiler-generated libc", noto("Bold", 30), anchor="ls")
        c.text(
            (56, 106),
            "Functions accepted by the Rust checker and checked in Lean on linked code.",
            noto("Regular", 16),
            MUTED,
            anchor="ls",
        )

        for ri, (name, ok, mark) in enumerate(rows):
            y = top + ri * pitch
            c.text((56, y + bar_h / 2), name, noto("SemiBold", 19), anchor="lm")
            start = 6 + ri * stagger
            lit = 0
            for k in range(total):
                x = grid_x + k * (cell + gap)
                t = (fi - start - k * 1.1) / 6
                if k < ok:
                    fill = mix(GRID, GREEN, ease_out(t))
                    if t >= 1:
                        lit += 1
                else:
                    fill = mix(GRID, "#30363d", ease_out(t))
                c.rrect(x, y, x + cell, y + bar_h, 5, fill)
            done = fi - start - (total - 1) * 1.1 > 6
            num = f"{ok}{mark}" if done else f"{lit}"
            right = grid_x + total * (cell + gap) + 18
            c.text((right, y + bar_h / 2), num, noto("Bold", 32), TEXT, anchor="lm")
            nx = right + c.width(num, noto("Bold", 32))
            c.text((nx + 6, y + bar_h / 2 + 3), f"/ {total}", noto("Medium", 16), MUTED, anchor="lm")

        c.text(
            (56, 326),
            "musl 1.2.5: 29 functions, allocator contracts excluded · relibc (Redox's Rust libc): "
            "the 29 of musl's 31 contracts it provides",
            noto("Regular", 15),
            MUTED,
            anchor="ls",
        )
        frames.append(c.frame())
    save_gif(frames, 5000, OUT / "bench-memory-safety.gif")


# =================================================== native equivalence
# benchmarks/optimization/mtl5/README.md, cortex_a78ae current kernel column
# benchmarks/optimization/native/arrays.md, Add RDM (vector), medium input
KERNELS = [
    ("MTL5", "INT8 GEMM row", "K = 256", 3.404),
    ("MTL5", "INT8 GEMM row", "K = 64", 2.546),
    ("TFLM", "INT8 Add (vector RDM)", "n = 4096", 2.014),
    ("MTL5", "INT8 GEMV", "8 × 64", 1.744),
    ("MTL5", "INT8 Quad GEMM", "kp = 512", 1.490),
    ("MTL5", "FP32 → FP64 GEMM row", "K = 64", 1.106),
]


def equivalence():
    x0, unit = 490, 155
    top, pitch = 198, 55
    stagger, grow = 3, 25
    frames = []
    for fi in range(grow + stagger * (len(KERNELS) - 1) + 1):
        c = Canvas(560)
        c.text((52, 56), "AArch64 kernel speedups", inter("Bold", 34), anchor="lm")
        c.text((52, 100), "Qualcomm AArch64  ·  Ubuntu on WSL2  ·  Median of five process medians",
               inter("Regular", 19), MUTED, anchor="lm")
        c.text((1148, 56), "Partial equivalence proved in Lean 4",
               inter("SemiBold", 19), GREEN, anchor="rm")

        for x, label in [(52, "LIBRARY"), (148, "KERNEL"), (378, "INPUT"), (1050, "SPEEDUP")]:
            c.text((x, 150), label, inter("SemiBold", 15), MUTED, anchor="lm")
        for tick in (1, 2, 3):
            x = x0 + tick * unit
            c.line(x, 172, x, 497, DIM if tick == 1 else GRID, 2)
            label = "1× original" if tick == 1 else f"{tick}×"
            c.text((x, 150), label, inter("Medium", 17), MUTED, anchor="mm")

        for i, (library, kernel, size, speedup) in enumerate(KERNELS):
            y = top + i * pitch
            c.text((52, y), library, inter("SemiBold", 18), MUTED, anchor="lm")
            c.text((148, y), kernel, inter("Medium", 18), anchor="lm")
            c.text((378, y), size, inter("Regular", 18), MUTED, anchor="lm")
            progress = ease_out((fi - i * stagger) / grow)
            baseline = x0 + unit
            end = baseline + unit * (speedup - 1) * progress
            c.rrect(x0, y - 11, baseline - 2, y + 11, 3, DIM)
            c.rrect(baseline, y - 11, end, y + 11, 3, BLUE)
            c.text((1148, y), f"{speedup:.2f}×", inter("Bold", 25), BLUE, anchor="rm")

        c.text((52, 524), "Speedup = original time ÷ patched time. Higher is faster.",
               inter("Medium", 18), MUTED, anchor="lm")
        frames.append(c.frame())
    save_gif(frames, 6000, OUT / "bench-equivalence.gif")


if __name__ == "__main__":
    OUT.mkdir(exist_ok=True)
    which = sys.argv[1:] or ["memory", "equivalence"]
    if "memory" in which:
        memory_safety()
    if "equivalence" in which:
        equivalence()
