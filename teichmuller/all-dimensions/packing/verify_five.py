"""Reproduce the scalar checks for five.md. Python 3.11+, standard library."""
import argparse
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def run(script, *options):
    print("\n---", script.relative_to(ROOT), *options, flush=True)
    subprocess.run([sys.executable, "-B", str(script), *options],
                   cwd=script.parent, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--refine", choices=("0", "1", "2"), default="0")
    parser.add_argument("--side", action="store_true",
                        help="Also replay the obstruction and the finite cut experiment.")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Do not disable assertions.")
    run(ROOT / "high-limit" / "rect_limit.py", "5")
    for folder in ("binary-transfer", "cross-scale", "recursive-transfer"):
        run(ROOT / folder / "verify.py")
    for name in ("rise", "rise_next", "adjacent", "five_envelope", "five_credit"):
        run(HERE / ("verify_" + name + ".py"), "--refine", args.refine)
    run(HERE / "verify_transport_box.py")
    if args.side:
        run(HERE.parent / "independent" / "verify_counter_obstruction.py")
        run(HERE.parent / "independent" / "verify_counter_cut.py", "--refine", args.refine)
    print("\nPASS: dimension-five scalar checks and controls. "
          "See five.md for the geometric proof, not checked by this program.")


if __name__ == "__main__":
    main()
