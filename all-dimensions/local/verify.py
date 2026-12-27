"""Replay the local certificates and the cited finite threshold comparisons."""
import argparse
from pathlib import Path
import subprocess
import sys


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def run(script, *args):
    print("\n---", script.relative_to(ROOT), *args, flush=True)
    subprocess.run([sys.executable, "-B", str(script), *args],
                   cwd=script.parent, check=True)


def main():
    options = argparse.ArgumentParser(description=__doc__)
    options.add_argument("--refine", choices=["0", "1", "2"], default="0")
    options.add_argument("--side", action="store_true",
                         help="Also run the separate lower-price ring tests.")
    args = options.parse_args()
    if not __debug__:
        raise RuntimeError("Run without -O or PYTHONOPTIMIZE.")
    run(ROOT / "wall-prices" / "structure_checks.py")
    run(ROOT / "high-limit" / "rect_limit.py", "303", "304", "8001",
        "130880", "130881")
    for name in ("verify_actual.py", "verify_paths.py"):
        run(HERE / name)
    for name in ("verify_shorter.py", "verify_large.py", "verify_slope.py"):
        run(HERE / name, "--refine", args.refine)
    if args.side:
        for name in ("verify_blocks.py", "verify_entropy.py"):
            run(HERE / name)
    print("\nPASS: scalar certificates and finite checks. "
          "Geometric arguments are in the accompanying proofs.")


if __name__ == "__main__":
    main()
