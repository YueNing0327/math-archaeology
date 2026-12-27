"""Run the dimension-six certificates, including both parts of the height budget."""
import argparse
from pathlib import Path
import subprocess
import sys


HERE = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--refine", type=int, choices=(0, 1, 2), default=0)
    options = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled.")
    for part in ("normal", "height", "height_dual", "small_slope", "small_geometry",
                 "small_positive", "small", "large"):
        script = HERE / f"verify_six_{part}.py"
        args = [] if part == "small_slope" else ["--refine", str(options.refine)]
        print("\n---", script.name, *args, flush=True)
        subprocess.run([sys.executable, "-B", str(script), *args], cwd=HERE, check=True)
    print("PASS: six-dimensional scalar certificates. See six-next.md for the proof.")


if __name__ == "__main__":
    main()
