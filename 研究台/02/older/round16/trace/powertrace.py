"""Newton identities from exact rational power traces, then a non-cascading audit."""
import json
from fractions import Fraction
from pathlib import Path
import argparse


def number(x):
    if type(x) not in (int, str):
        raise ValueError("use an integer or a rational string")
    try:
        return Fraction(x)
    except (ValueError, ZeroDivisionError) as exc:
        raise ValueError("invalid rational") from exc


def solve(doc):
    if type(doc) is not dict or set(doc) != {"dimension","traces"}:
        raise ValueError("expected dimension and traces")
    n, samples = doc["dimension"], doc["traces"]
    if type(n) is not int or n < 1 or type(samples) is not list or len(samples)<n:
        raise ValueError("need a positive dimension and at least n traces")
    p=[Fraction(n)] + [number(x) for x in samples[:n]]
    c=[Fraction(1)]
    for k in range(1,n+1):
        c.append(-sum(c[k-i]*p[i] for i in range(1,k+1))/k)
    missing=[]
    mismatches=[]
    for k,x in enumerate(samples[n:], n+1):
        expected=-sum(c[i]*p[k-i] for i in range(1,n+1))
        p.append(expected)
        if x is None:
            missing.append(k)
        else:
            actual=number(x)
            if actual!=expected:
                mismatches.append(dict(power=k,provided=str(actual),expected=str(expected),
                                       residual=str(actual-expected)))
    return dict(coefficients_descending=list(map(str,c)), determinant=str((-1)**n*c[n]),
                predicted_traces=list(map(str,p[1:])), filled_powers=missing,
                checked=len(samples)-n-len(missing), consistent=not mismatches,
                mismatches=mismatches)


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("file",type=Path)
    args=ap.parse_args()
    try:
        print(json.dumps(solve(json.loads(args.file.read_text(encoding="utf-8-sig"))),indent=2))
    except (ValueError,OSError) as exc:
        ap.error(str(exc))
