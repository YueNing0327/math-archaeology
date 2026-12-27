"""Replay the numeric certificates. No network or third-party packages."""
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
CASES = [
    ('Threshold bracket', ['critical_exponent.py']),
    ('First integer failure', ['first_failure.py']),
    ('Smooth and maximum-norm witnesses', ['terrace.py']),
    ('Convex cut and failed slice inequality', ['counterexample.py']),
    ('Euclidean case: invariance checks', ['ellipsoid.py','--self-test']),
    ('Euclidean case: given table', ['ellipsoid.py','prices.csv','--volume','8']),
    ('Earlier one-sided proof method', ['power_range.py']),
    ('Higher-dimensional limiting constructions', ['long_cycle.py']),
]


def main():
    for name, args in CASES:
        print('\n###', name, flush=True)
        subprocess.run([sys.executable, '-B', *args], cwd=ROOT, check=True)
    print(f'\nPASS: {len(CASES)} numerical checks. See README.md for mathematical conditions.')


if __name__ == '__main__':
    main()
