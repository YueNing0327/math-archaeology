"""Exact checks for the contact curvature and the same-sign spacing bounds."""
from fractions import Fraction as Q
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from insertion import (system, dot, mv, inverse, I, G, ERR, ACTIVE, S, require)
from verify_correlation import show


def curvature():
    beta,g,d,p,z=system()
    T=[[I(x-ERR,x+ERR) for x in row] for row in G]
    A=inverse(T)
    j=ACTIVE[0]
    D=A[j][j].sqrt()
    q=list(z.values())
    gram=[[dot(q[min(a,b)],mv(T,q[max(a,b)])) for b in range(len(q))]
          for a in range(len(q))]
    coords=[r[j]/D for r in q]
    C=dot(p,beta)
    B=C-d
    R=1-dot(coords,mv(inverse(gram),coords))
    R.print('Projection squared')
    (d/C).print('Relative threshold')
    (d-C*R).print('Curvature margin')
    B.print('B')

    Qsum=sum(max(abs(z.lo),abs(z.hi)) for row in A for z in row)
    require(Qsum<642000*S)
    lower=(d-C*R)/(8*B*(B+d-C*R)*Q(Qsum,S))
    lower.print('Quadratic coefficient lower limit')
    require(lower.lo>431*S//10**7)
    w=list(map(sum,A))
    c=sum(w)
    diag=[A[i][i].sqrt() for i in range(8)]
    D=sum(diag)
    b=dot(beta,q[0])*dot(beta,q[0])
    l=[q[0][i]+A[i][j]/diag[j] for i in range(8)]
    L=sum(l)
    t=b/(L*L-c).sqrt()
    a=[u*b.sqrt()+t for u in beta]
    alpha=dot(a,diag)
    gamma=dot(a,w)/c
    V=dot(a,mv(A,a))-c*gamma*gamma
    cutoff=alpha/gamma
    beta2=1/c+gamma*gamma/V
    gap=(D*D-c).sqrt()
    K=1/(d*d*(D+gap)*(D+gap))
    mu=2*beta2-K*(4/(gap*gap)+2*D/(gap*gap*gap))
    for label,x in [('C',c),('D',D),('b',b),('L',L),('beta2',beta2),('mu',mu),('cutoff',cutoff),('ratio',1+2*beta2/mu),('gaplimit',mu*(cutoff-L)*(cutoff-L)/2)]:
        x.print(label,10)

    # Enter the quadratic part of the two-vector envelope whenever
    # the true deficit is at most 1/20000.
    e=Q(1,20000)
    jmax=1/((d-e)*(d-e)*(D+gap)*(D+gap))
    limit=(cutoff*cutoff-c).sqrt()+cutoff
    jmin=1/(d*d*limit*limit)
    require(d.lo>7946*S//10**7 and c.hi<802**2*S and B.hi<151*S//100000)
    require((2*jmax/d).hi<2080*S)
    require((mu*(cutoff-L)*(cutoff-L)/2).lo>2080*e*S)
    require(jmin.lo>53*S//100 and b.lo>68*S//100)
    require(K.hi<723*S//1000 and gap.lo>523*S)
    require((2*2080/mu).hi<8820**2*S)
    require((2080*(1+2*beta2/mu)).hi<71**2*S)
    db=2*Q(723,1000)*8820/523+2080*Q(71,10000)
    require(e<Q(71,10000)**2 and db<40)
    gdiff=Q(71**2)/Q(60,100)+40**2/(4*Q(53,100)**3*Q(153,100))
    require(Q(60,100)**2<Q(53,100)*Q(68,100))
    require(gdiff<101**2 and 802*Q(71,10000)<6)
    coeff=(2*Q(151,100000)*802)**2*(107**2+2*802)
    require(coeff<80000)
    print('Global mass stability coefficient >= 1/80000')

def spacing():
    L,A,m0,M=Q('1.067'),Q('1.031'),Q('1.398'),Q('1.564')
    for d,s,u in [(Q('0.0007946'),Q('0.00000109'),Q('0.000000189')),
                  (Q('0.001'),Q('0.00000172'),Q('0.000000299'))]:
        require(d*d*(1+A)>s*L*L*(A+(d/2+L*s)/m0))
        require(d*d/(2*L*M)>u and s*L<d)
        print('Delta >=',d,'contact spacing >',s,'atom mass >',u)


def rankcheck():
    from math import comb, factorial
    L,b,d=Q('1.067'),Q('0.0000123'),Q('0.001')
    gap2=d*d*(b+d/2)**2*2*b/(d*(L+b)**2)
    require(gap2>Q('0.000000075')**2)
    bell=[1]
    for k in range(12):
        bell.append(sum(comb(k,j)*a for j,a in enumerate(bell)))
    require(bell[-1]==4213597)
    require(sum(Q(1,factorial(k)) for k in range(7))+Q(8,7*factorial(7))<Q('2.72'))
    width2=(2*Q('2.72')*bell[-1]/16**12)**2 * Q(comb(24,12),4**12)
    require(width2<Q('0.000000033')**2)
    print('Delta > 1/1000: frame threshold > 7.5e-8, width(48) < 3.3e-8')


if __name__=='__main__':
    curvature()
    spacing()
    rankcheck()
