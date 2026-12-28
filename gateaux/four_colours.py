"""Four colours from six outer points. All verification uses exact arithmetic."""
from fractions import Fraction as Q
from math import lcm
from pathlib import Path
import sys,json
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from verify_secants import (grams,FULL,U,G,regression,rest,root,decimal,require,
                          hermite,L,D,EPS,product_controls,stencil,
                          dot,products,operator)
CENTRES=(0,8,24,104,120,128)
RADIUS=Q(4,5)


def inverse(A):
    n=len(A)
    aug=[list(row)+[Q(i==j) for j in range(n)] for i,row in enumerate(A)]
    for i in range(n):
        v=next(j for j in range(i,n) if aug[j][i])
        aug[i],aug[v]=aug[v],aug[i]
        p=aug[i][i]
        aug[i]=[u/p for u in aug[i]]
        for j in range(n):
            if i!=j:
                k=aug[j][i]
                aug[j]=[u-k*t for u,t in zip(aug[j],aug[i])]
    result=[row[n:] for row in aug]
    require(products(A,list(zip(*result)))==[[int(i==j) for j in range(n)] for i in range(n)])
    return result


def mv(A,x):
    return [dot(a,x) for a in A]


def absvec(x):
    return list(map(abs,x))


def neighbourhood(rows,tables):
    val=[[Q(row[i],U) for row in rows] for i in CENTRES]
    controls=[[[Q(tables[j][k][i],36*U) for j in range(4)]
                for i in range(4)] for k in range(128)]
    deriv=[[[3*(b-a) for a,b in zip(p,q)] for p,q in zip(t,t[1:])] for t in controls]
    widths=[]
    for i in CENTRES:
        nearby=deriv[max(0,i-1):min(128,i+1)]
        widths.append([RADIUS*max(abs(v[j]) for cell in nearby for v in cell) for j in range(4)])
    require(0<RADIUS<=1)

    def enclose(index,k):
        J=inverse([val[i] for i in index])
        E=products(list(map(absvec,J)),list(zip(*(widths[i] for i in index))))
        K=inverse([[Q(i==j)-E[i][j] for j in range(4)] for i in range(4)])
        require(min(map(min,K))>=0)
        centre=[row[k] for row in J]
        return centre,mv(K,mv(E,absvec(centre)))

    def factor(pair,i,other):
        x,w=pair
        v=dot(val[i],x)
        err=dot(absvec(val[i]),w)+dot(widths[i],[abs(a)+b for a,b in zip(x,w)])
        require(0<v-err<=v+err<1)
        r,e=other
        return [(1-v)*a for a in r],[(1-v)*b+err*(abs(a)+b) for a,b in zip(r,e)]

    y0=enclose([0,3,4,5],0)
    y3=enclose([0,1,2,5],3)
    y1=factor(y0,1,enclose([0,1,4,5],1))
    y2=factor(y3,4,enclose([0,1,4,5],2))
    columns=[y0,y1,y2,y3]

    def low(v,pair):
        return dot(v,pair[0])-dot(absvec(v),pair[1])

    for cell in range(23,105):
        for v in controls[cell]:
            require(low(v,y1)>0 and low(v,y2)>0)
        for d in deriv[cell]:
            require(low(d,y3)>0 and low([-a for a in d],y0)>0)
    return [1+2*sum(max(0,w[i]-x[i]) for x,w in columns) for i in range(4)]


def certify():
    rows,qs,w=json.loads(Path(__file__).with_suffix('.json').read_text(encoding='ascii'))
    require(len(rows)==3 and len(qs)==4 and all(type(q)==int and q>0 for q in qs))
    require(all(len(v)==129 and all(type(x)==int for x in v) for v in rows+[w]))
    require(min(w)>0 and D==10**38)
    rows.append([U-sum(c) for c in zip(*rows)])
    table=[hermite(v) for v in rows]
    require(all(abs(j)<=72*U for arr in table for line in arr for j in line))
    sides=neighbourhood(rows,table)
    W=[[int(i==j) for j in range(9)] for i in range(9)]
    ga,X=grams(FULL,W,0,128)
    num,den=regression(X,w)
    ops=[operator(W,ga,X,G,num,den,v) for v in rows]
    common=lcm(*qs)
    normscale=(L*D)**2*D
    yy=[[v*(L*D)**2 for v in line] for line in G]
    bound=Q(0)
    for k in range(128):
        p,s=stencil(k,129)
        for degree in range(7):
            score=0
            for (xx,yx,_),data,q in zip(ops,table,qs):
                x,z,t=product_controls(s,data[k],degree)
                v=0
                for i in range(4):
                    ii=p+i
                    for j in range(4):
                        jj=p+j
                        v+=x[i]*x[j]*xx[ii,jj]-2*z[i]*x[j]*yx[ii,jj]+z[i]*z[j]*yy[ii][jj]
                score+=v*(common//q)
            bound=max(bound,Q(score*sum(qs),common*t*t*normscale))
    cost=root(bound+sum(Q(sum(qs),q) for q in qs)*EPS)
    tail=rest*sum(v*(2+o[2]) for v,o in zip(sides,ops))
    amp=root(sum(q*v*v for q,v in zip(qs,sides))/sum(qs))
    actual=amp*cost+tail
    print('Outer positions and radius in 1/128:',CENTRES,RADIUS)
    print('Coefficient caps:',*(decimal(x,True) for x in sides))
    print('Weighted residual, scale, remainder:',*(decimal(x,True) for x in [cost,amp,tail]))
    print('Projected-null charge bound:',decimal(actual,True))
    norm=sum(x*o[2] for x,o in zip(sides,ops))
    print('Norm coefficient:',decimal(norm,True))
    require(actual<Q(751,10**6) and norm<30)


if __name__=='__main__':
    certify()
