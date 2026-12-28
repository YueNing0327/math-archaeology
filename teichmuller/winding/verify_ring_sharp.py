"""Exact peak checks for ring-sharp.md. Periodic tests, not odd-ring winners."""
from fractions import Fraction as Q
from random import Random

from verify_winding import PI, log_bounds, require


def record(signs):
    q = len(signs)
    h = [0]
    for s in signs:
        h.append(h[-1]+s)
    require(h.pop() == 0 and q % 2 == 0, "balanced period")
    total = sum(h)
    b, residue = divmod(total, q)
    delta = residue-q//2  # q*alpha
    require(0 < 16*delta < q, "one-sided phase")
    # Store 4*q times V, W, E. Choose the parity after shifting the root.
    v = [0]
    for j in range(1, q):
        v.append(v[-1]+4*(q*h[j]-total))
    w = [-q*(-1)**((i+b) % 2) for i in range(q)]
    for i in range(q):
        require(v[i-1]+v[(i+1)%q]-2*v[i] == 4*q*signs[i], "second difference")
    for side in (1, -1):
        def a(i):
            return side*v[(side*i)%q]

        def e(i):
            j = (side*i)%q
            return side*(v[j]-w[j]+w[0])+4*delta*i

        require(all(e(i) % (8*q) == 0 for i in range(q)), "parity")
        # On a periodic test the detrended array has a global maximizer.
        p = max(range(q), key=lambda i: e(i)-4*delta*i)
        require(e(p-1) == e(p)-8*q and e(p+1) == e(p), "step direction")
        j = p+1
        for ell in range(2, q//(4*delta)+1):
            require(2*a(j)-a(j-ell)-a(j+ell) >= 4*q*(2+ell%2),
                    ("two-sided gain", side, p, ell))
    return b % 2


def main():
    require(3*log_bounds(2).hi+Q(1, 3) < 3, "weighted tail")
    partial = Q(1)
    for n in range(2, 1025):
        partial *= Q(n*n, n*n-1)**(2+n%2)
        if n in (4, 9, 31, 128, 509, 1024):
            require(partial < 16/PI.hi and
                    log_bounds(16/(partial*PI.lo)).hi <= Q(3, n), "Wallis tail")
    require(log_bounds(4).lo > log_bounds(2).hi, "parity constants")
    random = Random(20261228)
    classes = [0, 0]
    for q in range(34, 514, 2):
        for _ in range(5):
            bits = [1, -1]*(q//2)
            count = random.randint(1, (q-1)//32)
            # A -,+ to +,- change at a pair boundary increases mean height
            # modulo 1 by 2/q; use random balanced rearrangements as well.
            for i in random.sample(range(1, q, 2), count):
                bits[i], bits[(i+1)%q] = 1, -1
            for j in range(q//5):
                i = random.randrange(q-3)
                a, b, c, d = bits[i:i+4]
                if a == d and b == c and a == -b:
                    bits[i:i+4] = [-a, -b, -c, -d]  # zero dipole change
            for i in (0, 1):
                classes[record(bits[i:]+bits[:i])] += 1
    require(classes[0] == classes[1] == 1200, "both root parities")
    print("PASS: weighted tails and two-sided peaks on", sum(classes),
          "rooted periodic examples; no enumeration of large winners.")


if __name__ == "__main__":
    main()
