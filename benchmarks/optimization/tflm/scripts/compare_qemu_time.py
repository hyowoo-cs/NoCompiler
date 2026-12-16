#!/usr/bin/env python3
"""Compare whole TFLM test executable wall time under QEMU user-mode emulation."""

import argparse
import os
from pathlib import Path
from statistics import median
import subprocess
from time import perf_counter


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sysroot", type=Path)
    parser.add_argument("applications", type=Path, help="directory with TFLM tests and baseline libraries")
    parser.add_argument("patched", type=Path, help="directory supplying a patched libcmsis-nn.so")
    args = parser.parse_args()

    for app in ("person_detection", "micro_speech"):
        command = ["qemu-aarch64-static", "-L", args.sysroot, args.applications / f"{app}_test"]
        expected = None
        times = {False: [], True: []}
        for trial in range(13):
            order = (False, True) if trial % 2 == 0 else (True, False)
            for patched in order:
                env = os.environ.copy()
                libraries = [str(args.applications)]
                if patched:
                    libraries.insert(0, str(args.patched))
                env["LD_LIBRARY_PATH"] = os.pathsep.join(libraries)
                start = perf_counter()
                result = subprocess.run(command, env=env, capture_output=True, check=True)
                elapsed = (perf_counter() - start) * 1000
                output = (result.stdout, result.stderr)
                if expected is None:
                    expected = output
                elif expected != output:
                    raise RuntimeError(f"{app} output differs")
                if trial > 0:
                    times[patched].append(elapsed)
        print(f"{app}: {median(times[False]):.2f} → {median(times[True]):.2f} ms")


if __name__ == "__main__":
    main()
