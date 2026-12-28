"""Run from the AprilTag work directory after building and patching (README.md)."""
import os
import statistics
import subprocess


def detect(image, library):
    output = subprocess.check_output(
        ["build/apriltag_demo", "-q", "-i", "110", image],
        env=dict(os.environ, LD_LIBRARY_PATH=os.path.abspath(library)),
        text=True,
    )
    rows = [line.split() for line in output.splitlines() if line.startswith("hamm")]
    counts = {tuple(row[1:-2] + row[-1:]) for row in rows}
    if len(rows) != 110 or len(counts) != 1:
        raise ValueError("Missing iterations or inconsistent detection counts")
    return statistics.median(float(row[-2]) for row in rows[10:]), counts


for image in ["k720.pnm", "k480.pnm"]:
    ratios = []
    for i in range(20):
        order = ["build", "patch"] if i % 2 == 0 else ["patch", "build"]
        results = {lib: detect(image, lib) for lib in order}
        before, counts = results["build"]
        after, other = results["patch"]
        if counts != other:
            raise ValueError("Detection counts differ")
        print(image, i, before, after, flush=True)
        ratios.append(before / after)
    print(image, "speedup quartiles", statistics.quantiles(ratios))
