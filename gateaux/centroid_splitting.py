"""Centred splitting of the eight-point mass, without retaining old atoms.

Only old contact data and a first derivative kernel are needed. Standard library.
"""
from fractions import Fraction as Q
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from insertion import X,M,IDX,SIG,ACTIVE,I,G,ERR,S,inverse,system,dot,mv
from parallel_transport import kernel,D,ERR as DERR,curve_check
from verify_correlation import require

L1=Q('1.07')
L2=Q('3.2')

def down(x):
    return Q(x.lo,S)


def up(x):
    return Q(x.hi,S)


def pos(x):
    return I(max(x.lo,0),max(x.hi,0))


def floor12(x):
    v=x*10**12//1
    return f'{v//10**12}.{v%10**12:012d}'


PRICES=(24000,9094,12165,6233,11391,9236,5507,24000)
ALL_H=Q('0.000045')
ONE_H=Q('0.00011')


def check_weighted(contacts,length,idx,radius):
    from verify_correlation import positive_inverse
    eps=Q(1,1000)
    require(2*L1*L2*radius<eps)
    price={i:Q(64,65)*(Q(PRICES[i],10**6)-Q('0.0003'))/radius-L2 for i in idx}
    count=0
    for j in ACTIVE:
        ids=[i for i in idx if i!=j]
        if not ids:continue
        r={i:up(contacts[j][i]/length[j]) for i in ids}
        C=[]
        for i in ids:
            # Account for the variation of the derivative kernel separately.
            numerator=2*price[i]-eps*sum(r.values())
            require(numerator>0 and r[i]>0)
            diagonal=numerator/r[i]-len(ids)*Q(DERR,D)
            C.append([(diagonal if i==k else 0)-
                      SIG[i]*SIG[k]*Q(kernel(X[i],X[k],M,1),D) for k in ids])
        positive_inverse(C)
        count+=1
    return count


def weighted(contacts,length):
    one=sum(check_weighted(contacts,length,[i],ONE_H) for i in IDX)
    joint=check_weighted(contacts,length,list(IDX),ALL_H)
    print('Positive price matrices (joint and single):',joint,one)
    require(joint==3 and one==21 and Q('0.0003')-Q(1,8*10**7)>Q('0.00029'))

def main():
    curve_check()
    beta,g,delta,p,contacts=system()
    H=[[I(a-ERR,a+ERR) for a in row] for row in G]
    inv=inverse(H)
    norm=dot(p,mv(H,p)).sqrt()
    length={j:dot(beta,contacts[j]) for j in ACTIVE}
    # p = sum_j weights[j] q^j; t / sqrt(b) = norm.
    weights={j:delta*(beta[j]+norm)*inv[j][j].sqrt() for j in ACTIVE}
    require(all(down(w)>0 for w in weights.values()))
    drift_limit=Q(1,10**7)
    for i in IDX:
        alpha={j:weights[j]*contacts[j][i]/p[i] for j in ACTIVE if j!=i}
        check=sum(alpha.values())
        require(check.lo<=S<=check.hi and min(down(t) for t in alpha.values())>0)
        row=[]
        for k in IDX:
            x=SIG[i]*SIG[k]*kernel(X[i],X[k],M,-1)
            row.append(I.get(Q(x,D))+I.get(Q(DERR,D))*I(-S,S))
        slope={j:dot(row,contacts[j])/length[j] for j in alpha}
        drift=sum(alpha[j]*slope[j] for j in alpha)-dot(row,g)
        if i in (0,7):
            require(up(drift if i==0 else -drift)<-Q('0.029'))
            continue
        require(max(abs(up(drift)),abs(down(drift)))<drift_limit)
        candidates=[]
        for j,v in slope.items():
            high=sum(alpha[k]*pos(slope[k]-v) for k in alpha)
            low=sum(alpha[k]*pos(v-slope[k]) for k in alpha)
            candidates.append(down(high.sqrt()+low.sqrt())**2/2)
        gain=min(candidates)
        print('Site',i+1,'gain >=',floor12(gain))
        require(gain>Q(PRICES[i],10**6))
    weighted(contacts,length)
    require(X[0]==M and X[-1]==2*M and min(b-a for a,b in zip(X,X[1:]))>2*M*ONE_H)
    print('Joint radius 0.000045; single radius 0.00011; net slope >= 0.00029')


if __name__=='__main__':
    main()
