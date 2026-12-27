#!/usr/bin/env python3
"""Render README section 4 with Pillow and Droid Sans or DejaVu Sans.

    python3 scripts/render_benchmarks.py
"""

from functools import lru_cache
from pathlib import Path

from PIL import Image, ImageDraw, ImageFont

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "media/bench-equivalence.gif"
BG, TEXT, MUTED = "#0d1117", "#f0f6fc", "#a7b5c6"
GRID, GREEN, BASE = "#263342", "#54dfae", "#60758e"
WIDTH, HEIGHT = 1200, 612


def benchmarks():
    # benchmarks/optimization/mtl5/README.md, cortex_a78ae current kernel column
    # benchmarks/optimization/native/arrays.md, Add RDM (vector), medium input
    rows = [
        ("MTL5", "INT8 GEMM row · K = 256", 3.404),
        ("MTL5", "INT8 GEMM row · K = 64", 2.546),
        ("TFLM", "INT8 Add (vector RDM) · n = 4096", 2.014),
        ("MTL5", "INT8 GEMV · 8 × 64", 1.744),
        ("MTL5", "INT8 Quad GEMM · kp = 512", 1.490),
        ("MTL5", "FP32 → FP64 GEMM row · K = 64", 1.106),
    ]
    return sorted(rows, key=lambda row: -row[2])


@lru_cache(None)
def font(size, bold):
    suffix = "-Bold.ttf" if bold else ".ttf"
    try:
        return ImageFont.truetype("DroidSans" + suffix, size)
    except OSError:
        return ImageFont.truetype("DejaVuSans" + suffix, size)


def chart(rows, frame):
    image = Image.new("RGB", (WIDTH, HEIGHT), BG)
    draw = ImageDraw.Draw(image)

    def label(left, y, value, size=24, color=TEXT, bold=False, anchor="lm"):
        draw.text((left, y), value, color, font(size, bold), anchor=anchor)

    left, unit = 458, 170
    label(38, 34, "AArch64 kernel speedups", 26, bold=True)
    for tick in (1, 2, 3):
        x = left + round(unit * tick)
        label(x, 34, "Original  1×" if tick == 1 else f"{tick}×",
              22, TEXT if tick == 1 else MUTED, anchor="mm")
        draw.line((x, 60, x, 540), BASE if tick == 1 else GRID, 2)

    for i, (library, task, speed) in enumerate(rows):
        y = 100 + i * 80
        draw.line((38, y - 40, 1162, y - 40), GRID)
        label(38, y - 14, library, 28, bold=True)
        label(38, y + 16, task, 22, MUTED)
        label(1162, y, f"{speed:.2f}×", 30, GREEN, True, "rm")
        t = max(0, min(1, (frame - 4 * i) / 22))
        gain = round(unit * (speed - 1) * (1 - (1 - t) ** 3))
        draw.rectangle((left, y - 13, left + unit - 1, y + 13), BASE)
        if gain:
            draw.rectangle((left + unit, y - 13, left + unit + gain, y + 13), GREEN)

    draw.line((38, 540, 1162, 540), GRID)
    label(38, 576, "Measured on Qualcomm AArch64 (WSL2)  ·  Partial equivalence proved in Lean 4",
          22, MUTED)
    return image


def main():
    rows = benchmarks()
    last = 4 * (len(rows) - 1) + 22
    # Show the full chart in static previews and keep the palette stable.
    still = chart(rows, last).quantize(colors=256)
    frames = [chart(rows, i).quantize(palette=still, dither=Image.Dither.NONE)
              for i in range(last)]
    still.save(OUT, save_all=True, append_images=frames + [still], loop=0, disposal=1,
               duration=[500] + [40] * last + [5500])


if __name__ == "__main__":
    main()
