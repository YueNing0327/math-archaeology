"""All layer patterns through m=8; separate and joint six-point optima."""
from collections import Counter
from itertools import combinations, product
from fractions import Fraction as Q
from single import solve as separate
from solver import solve as joint


def check(condition, error):
    if not condition:
        raise ArithmeticError(error)


def table(rows):
    return Counter(e for row in rows for e in zip(row, row[1:] + row[:1]))


def main():
    cases, cycles, identities = 0, 0, 0
    for m in range(3,9):
        for k in range(m):
            n = m+k
            for binary in combinations(range(m),k):
                extra = dict(zip(binary,range(m,n)))
                options = [(i,extra[i]) if i in extra else (i,) for i in range(m)]
                walks = list(product(*options))
                base = table(walks)
                check(len({frozenset(p) for p in walks}) == 2**k,"sets")
                for i,j in base:
                    check(n*n*base[i,j]+1 > n*(n-1)-len(base),"off-support estimate")
                if k==2:
                    d = binary[1]-binary[0]
                    independent = table(walks[::3])==table(walks[1:3])
                    check(independent == (1<d<m-1), "uncoupled layers")
                    identities += independent
                    if m==4:
                        q = [[n*n*base[i,j]+int(i!=j) for j in range(n)] for i in range(n)]
                        check(len(separate(q,all_pairs=True)["forced"]) ==
                              (0 if independent else 4),"forced list")
                        opt = joint(q)
                        check(opt["D"] > 0,"cost should be positive")
                        paid = [x for x in opt["cycles"] if len(x["cycle"])==m]
                        check(paid and any(all((a-1,b-1) in base for a,b in
                                   zip(x["cycle"],x["cycle"][1:]+x["cycle"][:1]))
                                   for x in paid),"no forward cycle")
                cases += 1
                cycles += len(walks)
    print(f"Active lists: {cases} layer patterns, {cycles} cycles, {identities} decoupled identities; six-point LP OK.")


if __name__=="__main__":
    main()
