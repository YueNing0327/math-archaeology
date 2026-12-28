"""Polynomial verification for ring-tooth-window.md. No sampling of the variable U."""
from math import comb
from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from verify_ring_slope_more import polynomials
from verify_ring_edge_depth_finite import small_bracket, require, extend, bits
from verify_ring_edge_span import encode
import verify_ring_edge_jets as jets


def transition(poly,weight,k,has_y):
    """Keys (l,m) mean p^l V^(weight-l) U^m times optional Y."""
    out=defaultdict(int)
    for (l,m),c in poly.items():
        # p'=p+V*(g-1)/s; g=1-U s^3 mod s^9. Only k<=6 required.
        for j in range(min(l,k//2)+1):
            for h in range(m+1):
                for t in range((k-2*j)//3+1):
                    for a in range(h+1):
                        # (1-(1-U)g^2)^m and g^(weight-l)
                        f=c*comb(l,j)*comb(m,h)*comb(h,a)*comb(weight-l+2*h,t)
                        for off in range(1+int(has_y)):
                            i=2*j+3*t+off
                            if 1<=i<=k:
                                sign=(-1)**(a+h+j+t+k-i+off)
                                out[l-j+k-i,j+t+a]+=f*sign*comb(k-1,i-1)
    return {k:v%3 for k,v in out.items() if v%3}


def check_seed():
    raw=small_bracket(5,3)
    require(all(c%9==0 for c in raw),"seed denominators")
    for side_index,side in enumerate(polynomials(8,[v//9 for v in raw])):
        for coord in ("p","V","Y"):
            result={}
            for i,row in enumerate(side):
                acc=defaultdict(int)
                for word,scale in row.items():
                    if scale%3==0:
                        continue
                    require(max(word)<=6,word)
                    poly={(int(coord=="p"),0):1}
                    w=int(coord!="Y")
                    for k in reversed(word):
                        poly=transition(poly,w,k,coord=="Y")
                        w+=k
                    for (j,b),c in poly.items():
                        if j==0:
                            acc[b]+=scale*c
                result.update({(i,b):c%3 for b,c in acc.items() if c%3})
            want={"p":psi0 if not side_index else bar0,"V":{},"Y":rho0}[coord]
            require(result==want,("seed",side_index,coord,result))
    print("PASS: symbolic dependence on U in all six initial profiles.")


# Laurent polynomials; keys are exponents of X and U respectively.
def add(*terms):
    ans=defaultdict(int)
    for v in terms:
        for k,c in v.items():
            ans[k]+=c
    return {k:c%3 for k,c in ans.items() if c%3}


def times(*terms):
    out={(0,0):1}
    for v in terms:
        d=defaultdict(int)
        for (i,j),c in out.items():
            for (k,h),m in v.items():
                d[k+i,h+j]+=c*m
        out=add(d)
    return out


def minus(p):
    return {k:(-v)%3 for k,v in p.items() if v%3}


def diff(p):
    return {(i,j-1):c*j%3 for (i,j),c in p.items() if j*c%3}


def T(p):
    return add(times(u,p),minus(times(u,add(one,minus(u)),diff(p))))


def sub(p,v):
    return add(*(times({(i,0):c},*([v]*j)) for (i,j),c in p.items()))


def at_one(p):
    return add(*({(0,i):c} for (k,i),c in p.items()))


one={(0,0):1}
u={(0,1):1}
x={(1,0):1}
s={(-1,0):1}
psi0={(0,2):1,(3,1):1,(3,2):1}
bar0=add(psi0,minus(u))
rho0={(2,1):2,(3,1):2,(4,1):2}
root=add(u,minus(times(u,u)))
g=add(one,minus(times(u,s,s,s)))
g2=times(g,g)
new_u=add(one,times(add(u,minus(one)),g2))


def low_coefficients(poly):
    return {t:c for t,c in poly.items() if t[0]>=-3}


def cycle():
    seed=(psi0,bar0,rho0,rho0)
    state=seed
    for j in range(6):
        p,q,r,t=state
        require(all(i<=3 for i,h in add(r,minus(t))),"leading term cancellation")
        require(all(i<=4 for i,h in r) and all(i<=4 for i,h in t),"degree")
        require(all(i<=3 and i%3==0 for i,h in p) and
                all(i<=3 and i%3==0 for i,h in q),"degree in X cubed")
        change_w=add(sub(p,new_u),minus(times(g,q)))
        change_y=add(times(add(one,minus(s)),add(times(g2,sub(r,new_u)),minus(t))),
                     minus(times(s,s,q)))
        require(not low_coefficients(change_w),("W",j,change_w))
        require(not low_coefficients(change_y),("Y",j,change_y))
        require(at_one(p)==times({(0,0):(-1)**j},root),("a",j))
        require(at_one(r)==times({(0,0):j*(-1)**(j+1)},root),("C",j))
        state=T(p),T(q),add(T(r),minus(times(add(one,x),p))),add(T(t),minus(times(add(one,x),q)))
    require(state==seed,"all polynomials reset")
    print("PASS: six Laurent identities on both outputs and a full six-step reset.")


@lru_cache(None)
def scalar_coeff(a,b,t):
    # [y^t] (g-1)^a g^b, g=(1-y)^(-1/2).
    out=0
    for i in range(a+1):
        num=1
        for j in range(t):
            num*=Q(i+b+2*j,2*j+2)
        out+=(-1)**(a-i)*comb(a,i)*num
    return out.numerator*pow(out.denominator,-1,3)%3


@lru_cache(None)
def word_value(word,has_y):
    # Independent computation: the full weight-w seed acted on by the
    # unreduced rational transfer. Use all nonzero exponents, not k<=6.
    if not word:
        return {(int(not has_y),0):1}
    k,*tail=word
    weight=sum(tail)+int(not has_y)
    out=defaultdict(int)
    for (l,m),c in word_value(tuple(tail),has_y).items():
        for j in range(min(l,k//2)+1):
            for h in range(m+1):
                for t in range(j,(k+j)//3+1):
                    b=scalar_coeff(j,weight-l+2*h,t)
                    if not b:
                        continue
                    for a in range(h+1):
                        f=c*b*comb(l,j)*comb(m,h)*comb(h,a)
                        for off in range(int(has_y)+1):
                            i=3*t-j+off
                            if 1<=i<=k:
                                sign=(-1)**(a+h+k+off-i)
                                out[l-j+k-i,t+a]+=f*sign*comb(k-1,i-1)
    return {k:v%3 for k,v in out.items() if v%3}


def direct_words():
    coefficients=[v//9 for v in small_bracket(5,3)]
    for j in range(4):
        w=8+3*j
        if j:
            coefficients=extend(coefficients,w-3)
        for has_y in (False,True):
            out=defaultdict(int)
            for b in range(1 << (w-1),1 << w):
                if coefficients[b]%3:
                    word=tuple(len(i)+1 for i in format(b,"b").split("1")[1:])
                    for (l,m),c in word_value(word,has_y).items():
                        out[m]+=coefficients[b]*c
            factor=(-1)**j*(-j if has_y else 1)
            require(add({(0,m):c for m,c in out.items()})==times({(0,0):factor},root),
                    ("direct words",j,has_y))
        print("PASS: all chronological words of weight",w,"including regularized terms.")


def original():
    first=small_bracket(5,3)
    for w,table in ((8,first),(11,extend(first,8))):
        def read(word):
            return Q(table[bits(encode(word))],18)
        f,*g=jets.generate(w,reader=read,check_primitive=True)
        def evaluate(poly,extra=()):
            out=defaultdict(int)
            for mono,c in poly.items():
                p=c.numerator*pow(c.denominator,-1,3)
                degree=0
                for n in mono+extra:
                    k,b=divmod(n,3)
                    p*=(1,-1,0)[b]*comb(2*k,k)
                    degree+=k
                out[0,degree]+=p
            return add(out)
        require(evaluate(f)==({} if w==8 else root),"original endpoint")
        require(minus(add(*(evaluate(v,(i+3,)) for i,v in enumerate(g))))==
                (root if w==8 else minus(root)),"original first response")
        print("PASS: original symbolic Airy coefficients at weight",w)


if __name__=="__main__":
    check_seed()
    cycle()
    direct_words()
    original()
