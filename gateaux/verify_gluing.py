"""Finite parts only: replay the examples and relevant earlier normalizations."""
import subprocess
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
MATCH = ("gluing_examples", "half_line", "verify_interval", "verify_correlation")
RUN = ("verify_moments", "verify_threshold")


def run(name):
    # The original moment checks use Python assertions. Never disable them.
    options = ["-OO"] if name in MATCH else []
    result = subprocess.run(
        [sys.executable, "-I", "-B", *options, "-X", "utf8", str(ROOT/(name+".py"))],
        cwd=ROOT, capture_output=True, encoding="utf8", check=False)
    if result.returncode != 0:
        raise RuntimeError(name + "\n" + result.stderr + "\n" + result.stdout[-500:])
    return result.stdout.splitlines()


if __name__ == "__main__":
    for name in MATCH:
        actual = run(name)
        expected = (ROOT/(name+".txt")).read_text("utf-8-sig").splitlines()
        if actual != expected or not actual:
            raise ArithmeticError((name, "replay mismatch", len(actual), len(expected)))
        print("Matched:", name, len(actual), "lines", flush=True)
    for name in RUN:
        lines = run(name)
        if not lines:
            raise ArithmeticError(name)
        print("Ran:", name, len(lines), "lines; last:", lines[-1], flush=True)
    print("Finite checks only; no claim of a machine proof of the analysis.")
