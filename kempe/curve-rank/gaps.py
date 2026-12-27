"""Real signed Gram ranks for monomial supports. All checks use integers."""
from itertools import combinations_with_replacement
from math import gcd, isqrt
import argparse


def monomial(k, coefficient=1):
    return {k: coefficient} if coefficient else {}


def add(*args):
    out={}
    for p in args:
        for i,a in p.items():
            out[i]=out.get(i,0)+a
    return {i:a for i,a in out.items() if a}


def mul(*args):
    out={0:1}
    for p in args:
        step={}
        for i,a in out.items():
            for j,b in p.items():
                step[i+j]=step.get(i+j,0)+a*b
        out={i:a for i,a in step.items() if a}
    return out


def shifted(f, k, factor=1):
    return {i+k:factor*c for i,c in f.items()}


def rank(columns):
    """Column echelon in the monomial basis, clearing common factors at each step."""
    pivots={}
    for v in columns:
        while v:
            key=min(v)
            if key not in pivots:
                pivots[key]=v
                break
            w=pivots[key]
            v=add(shifted(v,0,w[key]),shifted(w,0,-v[key]))
            if v:
                scale=gcd(*v.values())
                v={k:c//scale for k,c in v.items()}
    return len(pivots)


def sumset(A):
    return {i+j for i,j in combinations_with_replacement(A,2)}


def locked_prefix(A):
    """Sidon products below the first tail exponent force a whole principal block."""
    support=sorted(A)
    seen=set()
    locked=0
    for k,a in enumerate(support):
        new={a+b for b in support[:k+1]}
        if new & seen:
            break
        seen.update(new)
        if k+1==len(support) or support[k+1]>2*a:
            locked=k+1
    return locked


def differential(d, gaps, p, q, g, keep_tail=False):
    allowed=set(range(d+1))-gaps
    other={i for i in allowed if i>=3} if keep_tail else allowed
    U,V,W=mul(g,p,p),mul(g,p,q),mul(g,q,q)
    assert set(U)<=allowed and set(V)<=other and set(W)<=other
    assert mul(V,V)==mul(U,W)
    return rank([shifted(W,i,-1) for i in allowed]+
                [shifted(V,i,2) for i in other]+
                [shifted(U,i,-1) for i in other])


def jets(m, gaps, p, q):
    columns=[]
    for i in range(m+1):
        row={}
        for j in gaps:
            if (j-i) in p:
                row[2*j]=p[j-i]
            if (j-i) in q:
                row[2*j+1]=q[j-i]
        columns.append(row)
    return rank(columns)


def parse_polynomial(text):
    """Comma-separated integer coefficients, constant first."""
    try:
        values=[int(c) for c in text.split(',')]
    except ValueError as exc:
        raise argparse.ArgumentTypeError("use comma-separated integer coefficients") from exc
    return {i:v for i,v in enumerate(values) if v}


def verify_certificate(A, p, q):
    """Check all hypotheses of section 3, not just the rank of the jets."""
    A=set(A)
    if not A or min(A)!=0 or max(A)<2:
        raise ValueError("certificate needs support starting at 0, with degree >=2")
    d=max(A)
    m=d//2
    if not p or max(p)>m or not q or max(q)!=m:
        raise ValueError(f"need p nonzero, deg p <= {m} and deg q = {m}")
    gaps=set(range(d+1))-A
    if any(j>m for j in gaps):
        raise ValueError(f"section 3 requires every gap to be <= {m}")
    for name,poly in [('p^2',mul(p,p)),('p*q',mul(p,q)),('q^2',mul(q,q))]:
        if not set(poly)<=A:
            raise ValueError(f"{name} has forbidden exponents {sorted(set(poly)-A)}")
    # (u,v) -> p*u + q*v, deg u,v < m: invertible iff gcd(p,q)=1 since deg q=m.
    if rank(shifted(poly,i) for poly in (p,q) for i in range(m))!=2*m:
        raise ValueError("p and q are not coprime")
    actual=jets(m,gaps,p,q)
    if actual!=2*len(gaps):
        raise ValueError(f"jet rank {actual}, need {2*len(gaps)}")
    return actual


def check_certificate():
    support=[0,1,2,4,6,7,8,9,10]
    p=parse_polynomial('1,0,0,0,1')
    q=parse_polynomial('0,1,0,0,0,-1')
    assert classify(support)[:2]==(3,7)
    assert verify_certificate(support,p,q)==4
    assert differential(10,{3,5},p,q,{0:1})==21
    assert verify_certificate(support+[11],p,q)==4
    assert differential(11,{3,5},p,q,{0:1})==22
    for A,bad_p,bad_q in [
        (support,p,monomial(4)),
        (support,{0:1,3:1},q),
        (range(11),monomial(1),monomial(5)),
        (set(range(11))-{2},{0:1},monomial(5)),
        (set(range(11))-{7},p,q),
    ]:
        try:
            verify_certificate(A,bad_p,bad_q)
        except ValueError:
            continue
        raise AssertionError("accepted invalid certificate")


def classify(A):
    """Bounds for an arbitrary standard support, endpoints 0,d included."""
    A=set(A)
    if not A or min(A)<0:
        raise ValueError("Require nonnegative exponents.")
    if len(A)==1:
        return 1,1,0,'single monomial'
    start=min(A)
    A={a-start for a in A}
    d,n=max(A),len(A)
    sums=sumset(A)
    b=len(sums-(A | {d+i for i in A}))
    rad=isqrt(4*b+1)-1
    while rad*rad+2*rad+rad%2>4*b:
        rad-=1
    upper=min(n,4+rad)
    lower=next(j for j in range(1,n+1) if n*j-j*(j-1)//2>=len(sums))
    assert lower<=upper
    cases=[]
    if d+1==n:
        cases.append((2,'complete'))
    if d==n:
        cases.append((2 if d==2 else 4 if A=={0,1,3,4} else 3, 'one gap'))
    for support in [A,{d-i for i in A}]:
        lower=max(lower,locked_prefix(support))
        s=min(support-{0})
        if s>1 and d-s+2==n and d>s:
            q=d-s
            cases.append((3 if q==1 or s<=q else 4,'tail'))
        # Test the one-shift sufficient condition without building a huge ambient interval.
        m=d//2
        if 0<d+1-n<=m//2:
            gaps=set(range(d+1))-support
            if max(gaps)<m:
                for a in range(1,min(gaps)):
                    if 2*a not in gaps and not any(j+a in gaps for j in gaps):
                        cases.append((3,'shifted-jet'))
                        break
    if len(sums)==n*(n+1)//2:
        cases.append((n,'Sidon'))
    if cases:
        assert all(lower<=result<=upper and result==cases[0][0] for result,_ in cases)
        lower=upper=cases[0][0]
    assert lower<=upper
    return lower, upper, b, ' / '.join(reason for _,reason in cases)


def check_single():
    checked=0
    for d in range(3,38):
        m,odd=divmod(d,2)
        for j in range(1,m+1):
            support=set(range(d+1))-{j}
            value=4 if (d,j)==(4,2) else 3
            assert classify(support)[:2]==(value,value)
            assert len(sumset(support))==(2*d if j==1 else 2*d+1)
            checked+=1
            if j==1 and m>=2:
                assert differential(d,{j},{0:1},monomial(m),{0:1})==2*d-odd
            elif j>=3:
                if j<m:
                    p,q={0:1},{1:1,m:1}
                else:
                    p,q={0:1,m-1:1},{1:1,m:-1}
                assert jets(m,{j},p,q)==2
                assert differential(d,{j},p,q,{0:1})==2*d+1-odd
            elif j==2 and m>=3:
                # lambda=2, g=1 or 1-t. Test the low fold and high-root directions.
                p,q,g={0:1,1:2},monomial(m),{0:1}
                if odd:
                    g[1]=-1
                else:
                    p[2]=-2
                assert differential(d,{j},p,q,g)==2*d-odd
                assert differential(d,{j},p,q,g,True)==2*d-2-odd
                C={1:1,2:-2}
                B=monomial(m+1) if odd else {}
                U=shifted(mul(p,B),0,2)
                V=add(mul(q,B),mul(p,C))
                W=shifted(mul(q,C),0,2)
                assert all(2 not in F and max(F,default=0)<=d for F in (U,V,W))
                assert not add(shifted(mul(p,q,V),0,2),shifted(mul(q,q,U),0,-1),
                               shifted(mul(p,p,W),0,-1))
                square=add(mul(V,V),shifted(mul(U,W),0,-1))
                assert square.get(2)==1
                if odd:
                    assert sum(square.values())==(1-sum(p.values())*sum(C.values()))**2
    return checked


def check_small():
    # The two 2x2 blocks each have determinant -1-s^2.
    assert mul({0:-1,2:-1},{0:-1,2:-1})=={0:1,2:2,4:1}
    assert len(sumset((0,1,3,4)))==9
    # Degree in s <= 6. Seven exact substitutions certify (4) as a polynomial identity.
    for s in range(-3,4):
        U={1:1,0:s}
        V={3:2,0:s**3}
        W={5:1,4:-s,3:s*s}
        assert add(mul(V,V),shifted(mul(U,W),0,-4))==monomial(0,s**6)
    jacobian=[monomial(i+5,-1) for i in (4,5)]
    jacobian.extend(monomial(i+3,2) for i in (0,4,5))
    jacobian.extend(monomial(i+1,-1) for i in (0,1,3,4,5))
    assert rank(jacobian)==10 and set().union(*(set(v) for v in jacobian))==set(range(1,11))
    # Explicit degree-five case (b): C=1+t^2, B=1, U=1+t.
    C={0:1,2:1}
    U={0:1,1:1}
    G=add({3:1},shifted(mul(C,U),0,-1))
    assert G[2]==G[0] and 2 not in U
    # For s=3,q=2 the rank-four witness has opposite signs in the quotient at 0 and 1.
    P={1:-1,2:1}
    R={0:-1,1:2}
    assert 0 not in P and sum(P.values())==0 and R[0]*sum(R.values())<0
    assert classify([0,3,4,5])[:2]==(4,4)


def check_many():
    total=0
    for d in range(4,33):
        m,odd=divmod(d,2)
        for s in range(2,m+1):
            gaps=set(range(1,s))
            assert differential(d,gaps,{0:1},monomial(m),{0:1})==2*d+2-s-odd
            total+=1
        for a in range(1,m):
            gaps={i for i in range(a+1,m) if i!=2*a and (i//a)%2==1}
            if gaps:
                p,q={0:1},{a:1,m:1}
                assert jets(m,gaps,p,q)==2*len(gaps)
                assert differential(d,gaps,p,q,{0:1})==2*d+1-odd
                total+=1
    assert classify([0,1,4,9,11])[:2]==(5,5)
    assert classify([0,1,4,9,11,*range(23,50)])[0]>=5
    for mask in range(1<<10):
        A=[0]+[i+1 for i in range(10) if mask & (1<<i)]+[11]
        lo,hi,b,_=classify(A)
        assert b<=2*(12-len(A)) and hi<=3+isqrt(8*(12-len(A))+1)
    return total


def check_prefix():
    checked=0
    for h in range(64,1025):
        m=isqrt(h)//4
        p=next(i for i in range(m+1,2*m) if all(i%j for j in range(2,isqrt(i)+1)))
        for n in {2,p,p+1,p+2,2*p+7}:
            l=min(p,n-1)
            d=h+n-1
            prefix=[2*p*i+(i*i)%p for i in range(l)]
            tail=list(range(h+l,d+1))
            assert len(prefix)+len(tail)==n and max(prefix)*2<min(tail)
            assert len(sumset(prefix))==l*(l+1)//2
            if l==n-1:
                assert len(sumset(prefix+tail))==n*(n+1)//2
            assert 64*l*l>=min(n*n,h+1)
            checked+=1
    return checked


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('exponents', nargs='*',type=int)
    for name in ('p','q'):
        parser.add_argument('--'+name, type=parse_polynomial,
                            help="section 3 certificate: comma-separated integers, constant first")
    args=parser.parse_args()
    if not __debug__:
        parser.error("Run without -O")
    if (args.p is None)!=(args.q is None) or (args.p is not None and not args.exponents):
        parser.error("supply the exponents and both --p and --q")
    if args.exponents:
        try:
            lo,hi,b,reason=classify(args.exponents)
            if args.p is not None:
                jet_rank=verify_certificate(args.exponents,args.p,args.q)
                hi=min(hi,3)
                assert lo<=hi
                reason='section 3 certificate (jet rank '+str(jet_rank)+')'
        except ValueError as exc:
            parser.error(str(exc))
        print('uncovered coefficients:',b)
        print('worst minimum rank:',lo if lo==hi else f'{lo}..{hi}')
        print('rule:',reason or 'dimension and Sidon prefix / partial inertia')
        return
    check_small()
    check_certificate()
    print('Section 3: passed even/odd certificates and rejected five invalid inputs.')
    print('Single-gap half-table, including exceptions:',check_single())
    print('Tail or shifted-jet differential tests:',check_many())
    print('All 1024 supports with endpoints 0 and 11 checked.')
    print('Sidon prefixes:',check_prefix())
    print('PASS: exact arithmetic; not a substitute for the existence proofs.')


if __name__=='__main__':
    main()
