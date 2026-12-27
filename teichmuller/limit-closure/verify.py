"""Reproduce the scalar enclosures used in the high-dimensional limit proof.

Requires the adjacent high-limit and wall-prices folders shipped with the
package. Uses only the Python standard library. Not a formal proof checker.
"""
import subprocess
import sys
from pathlib import Path


def main():
    base = Path(__file__).resolve().parent
    jobs = [
        ("contact and finite-dimensional upper bounds",
         "../high-limit/rect_limit.py",
         "3 4 10 12 100 303 304 1000 130880 130881 1000000".split()),
        ("normal-side polynomial bound, d=1/6",
         "../wall-prices/structure_checks.py", []),
        ("transfer inequalities in z", "transfer_constants.py", []),
        ("same intervals subdivided twice", "transfer_constants.py", ["--refine", "2"]),
        ("alternative certificate in Z=z^p", "transfer_independent.py", []),
    ]
    for label, filename, args in jobs:
        print("\n["+label+"]")
        script = (base/filename).resolve()
        result = subprocess.run([sys.executable, "-B", str(script), *args],
                                cwd=script.parent, text=True,
                                check=True, stdout=subprocess.PIPE)
        print(result.stdout.strip())
    print("\nPASS: 5 scalar replays. See theorem.md and transfer-constants.md for the analytic steps.")


if __name__ == "__main__":
    main()
