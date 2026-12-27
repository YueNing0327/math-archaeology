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
                         help="Also run alternative bounds and independent finite checks.")
    args = options.parse_args()
    if not __debug__:
        raise RuntimeError("Run without -O or PYTHONOPTIMIZE.")
    run(ROOT / "wall-prices" / "structure_checks.py")
    run(ROOT / "high-limit" / "rect_limit.py", "5", "6", "7", "8", "9", "10", "11", "12", "13", "14", "15",
        "16", "17", "303", "304", "8001",
        "130880", "130881")
    for name in ("verify_actual.py", "verify_paths.py"):
        run(HERE / name)
    for name in ("verify_shorter.py", "verify_large.py", "verify_slope.py"):
        run(HERE / name, "--refine", args.refine)
    run(HERE / "verify_lower_second.py")
    run(HERE / "verify_ten_compression.py")
    for stage in ("lower", "fifteen", "thirteen", "twelve", "eleven", "ten", "nine", "eight"):
        certificates = ["_normal", "_small", ""]
        if stage in ("nine", "eight"):
            certificates.insert(1, "_marginal")
        for suffix in certificates:
            run(HERE / f"verify_{stage}{suffix}.py", "--refine", args.refine)
    run(HERE / "verify_twelve_barrier.py")
    run(HERE / "verify_nine_barrier.py")
    run(HERE / "verify_seven_barrier.py")
    for name in ("verify_seven_normal.py", "verify_seven_rebate.py",
                 "verify_seven_next_small.py", "verify_seven_next.py"):
        run(HERE / name, "--refine", args.refine)
    run(HERE / "verify_six.py", "--refine", args.refine)
    run(HERE.parent / "packing" / "verify_five.py", "--refine", args.refine)
    if args.side:
        # Alternative normal price; not a premise of the two seven-dimensional budgets.
        run(HERE / "verify_seven_next_normal.py", "--refine", args.refine)
        for name in ("verify_blocks.py", "verify_entropy.py"):
            run(HERE / name)
        for name in ("verify_rise_transfer.py", "verify_left_turn.py",
                     "verify_thin_ring.py", "verify_jump.py"):
            run(HERE.parent / "packing" / name, "--refine", args.refine)
        for name in ("verify_five_backup.py", "verify_five_backup_small.py",
                     "verify_five_backup_large_height.py", "verify_five_backup_large.py"):
            run(HERE / name, "--refine", args.refine)
        run(HERE.parent / "independent" / "verify_counter_obstruction.py")
        run(HERE.parent / "independent" / "verify_counter_cut.py", "--refine", args.refine)
    print("\nPASS: scalar certificates and finite checks. "
          "Geometric arguments are in the accompanying proofs.")


if __name__ == "__main__":
    main()
