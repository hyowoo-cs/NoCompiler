#!/usr/bin/env python3
"""Voxelize the XYZ fields of the PCL table-scene sample for the Nav2 replay."""
import argparse
from collections import Counter
import math
from pathlib import Path
import struct


def lzf_decode(data, expected_size):
    decoded = bytearray()
    pos = 0
    while pos < len(data):
        code = data[pos]
        pos += 1
        if code < 32:
            size = code + 1
            decoded.extend(data[pos:pos + size])
            pos += size
        else:
            size = code >> 5
            offset = (code & 31) << 8
            if size == 7:
                size += data[pos]
                pos += 1
            start = len(decoded) - offset - data[pos] - 1
            pos += 1
            if start < 0:
                raise ValueError("invalid LZF offset")
            for i in range(start, start + size + 2):
                decoded.append(decoded[i])
        if len(decoded) > expected_size:
            raise ValueError("LZF output exceeds the declared size")
    if len(decoded) != expected_size:
        raise ValueError("LZF output is shorter than the declared size")
    return decoded


def read_xyz(path):
    with path.open("rb") as data:
        fields = {}
        for raw in data:
            key, *values = raw.decode("ascii").split()
            fields[key] = values
            if key == "DATA":
                break
        if (fields.get("FIELDS", [])[:3] != ["x", "y", "z"]
                or fields.get("TYPE", [])[:3] != ["F", "F", "F"]
                or fields.get("SIZE", [])[:3] != ["4", "4", "4"]
                or fields.get("COUNT", [])[:3] != ["1", "1", "1"]
                or fields["DATA"] != ["binary_compressed"]):
            raise ValueError("expected the PCL binary-compressed XYZ sample")
        size, unpacked = struct.unpack("<II", data.read(8))
        decoded = lzf_decode(data.read(size), unpacked)
    n = int(fields["POINTS"][0])
    xyz = [struct.unpack_from(f"<{n}f", decoded, axis * n * 4) for axis in range(3)]
    return [point for point in zip(*xyz) if all(math.isfinite(v) for v in point)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pcd", type=Path)
    parser.add_argument("columns", type=Path, help="output little-endian uint16 masks")
    parser.add_argument("--xy-step", type=float, default=0.04)
    args = parser.parse_args()

    cloud = read_xyz(args.pcd)
    z_min = min(p[2] for p in cloud)
    z_span = max(p[2] for p in cloud) - z_min
    columns = {}
    for x, y, z in cloud:
        xy = (math.floor(x / args.xy_step), math.floor(y / args.xy_step))
        band = min(15, int((z - z_min) * 16 / z_span))
        columns[xy] = columns.get(xy, 0) | (1 << band)
    x_min, x_max = min(x for x, _ in columns), max(x for x, _ in columns)
    y_min, y_max = min(y for _, y in columns), max(y for _, y in columns)
    grid = [columns.get((x, y), 0) for y in range(y_min, y_max + 1) for x in range(x_min, x_max + 1)]
    args.columns.write_bytes(struct.pack(f"<{len(grid)}H", *grid))
    print(f"{len(cloud)} points, {len(grid)} columns ({len(columns)} occupied)")
    histogram = Counter(bin(c).count("1") for c in grid)
    print(f"Occupied height bands per column: {sorted(histogram.items())}")


if __name__ == "__main__":
    main()
