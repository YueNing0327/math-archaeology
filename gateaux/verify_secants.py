"""Certificates on the full continuous interval, not just the anchor grid.
Python 3.10+, standard library. All numerical checks use integers or fractions.
"""
from fractions import Fraction as Q
from math import comb, lcm
from pathlib import Path
import json
import sys

HOME = Path(__file__).resolve().parent
sys.path.insert(0,str(HOME))
from verify_sample_count import gram, root, decimal, ERR, T, M
from verify_correlation import positive_inverse, require
from verify_eight import controls

def dot(a,b):
    require(len(a)==len(b))
    return sum(x*y for x,y in zip(a,b))


def products(rows,cols):
    return [[dot(a,b) for b in cols] for a in rows]


D = 10**38
L = 10**14
U = 10**11
EPS = Q(1,10**12)
rest = Q(540*3,2*24*128**4)
require(M==128 and D*ERR<T)
G = [[gram(i,j)*D//T for j in range(129)] for i in range(129)]
require(all(0<=g<3*D-2 for row in G for g in row))
require(Q(2,D)*(20+6*24*10**11+27*4*10**22)<EPS)
FULL = (0,8,24,43,63,84,103,120,128)
H = (30,-91,93,-103,72,-110,48,-9)
d,e,b,goal = [Q(x,10**6) for x in (1373,617,1536,1710)]
joint=Q(1972,10**6)
w6 = Q(2838567804,10**12)


def adjacent(n):
    return [[int(i==j or j==i+1) for j in range(n)] for i in range(n-1)]


W = adjacent(9)
P = [[H[0]*v-H[i]*u for u,v in zip(W[0],W[i])] for i in range(1,8)]


def grams(nodes,base,lo,hi):
    raw=[[G[i][j] for j in nodes] for i in nodes]
    ga=products(base,products(base,raw))
    r=products([[G[i][j] for j in nodes] for i in range(lo,hi+1)],base)
    return ga,r


def stencil(k,n):
    p=max(0,min(k-1,n-4))
    return p,controls(k-p)


def projection(nodes,base,lo,hi):
    """Cubic Bernstein bound on distance to a comparison space."""
    ga,r=grams(nodes,base,lo,hi)
    inv=positive_inverse([[Q(x) for x in row] for row in ga])
    coeff=[[(L*dot(row,g))//1 for row in inv] for g in r]
    sizes=[sum(map(abs,row)) for row in base]
    norms=[L+dot(list(map(abs,row)),sizes) for row in coeff]
    gram_coeff=products(coeff,ga)
    n=hi-lo+1
    inner={}
    for i in range(n):
        for j in range(max(0,i-3),min(i+4,n)):
            inner[i,j]=L*L*G[lo+i][lo+j]+dot(coeff[i],gram_coeff[j])-L*(
                dot(coeff[i],r[j])+dot(coeff[j],r[i]))
    worst=0
    for k in range(n-1):
        p,rows=stencil(k,n)
        for row in rows:
            val=sum(row[i]*row[j]*inner[p+i,p+j] for i in range(4) for j in range(4))
            worst=max(worst,val+2*dot(list(map(abs,row)),norms[p:p+4])**2)
    return root(Q(worst,(18*L)**2*D))+rest


def certify_spaces():
    for name,base,t in [('rank 7',P,d),('rank 8',W,e)]:
        a=projection(FULL,base,0,128)
        print(name,decimal(a,True))
        require(a<=t)
    for pattern in [(0,11,32,54,77,97,107),(0,10,31,52,72,82)]:
        width=pattern[-1]
        y=max(projection([k+i for i in pattern],adjacent(len(pattern)),k,k+width)
              for k in range(129-width))
        print('window length',width,'/128, rank',len(pattern)-1,
              'error',decimal(y,True),'loss',decimal(root(y*y+e*e),True))
        require(y*y+e*e<=goal*goal)


def regression(r,weights):
    """Exact weighted least squares: propose operators only."""
    h=list(zip(*r))
    hw=[[x*y for x,y in zip(row,weights)] for row in h]
    inv=positive_inverse([[Q(v) for v in row] for row in products(hw,h)])
    den=lcm(*(x.denominator for row in inv for x in row))
    num=products([[int(x*den) for x in row] for row in inv],list(zip(*hw)))
    return num,den


def operator(base,ga,r,g,num,den,y):
    coeff=[[x*D*L*v//(den*U) for x,v in zip(row,y)] for row in num]
    require(sum(sum(map(abs,a))*sum(map(abs,h)) for a,h in zip(coeff,base))<=10**11*L)
    col=products(g,coeff)
    full=products(coeff,list(zip(*col)))
    hs2=Q(sum(dot(row,a) for row,a in zip(full,ga)),(L*D)**2)
    b1=products(r,full)
    n=len(y)
    xx,yx={},{}
    for i in range(n):
        for j in range(max(0,i-3),min(n,i+4)):
            xx[i,j]=dot(b1[i],r[j])
            yx[i,j]=L*D*dot(col[i],r[j])
    return xx,yx,root(hs2+EPS)


def hermite(y):
    """C1 scalar interpolant: cubic control values scaled by 36*U."""
    slopes=[]
    for i in range(len(y)):
        p=max(0,min(i-2,len(y)-5))
        derivative=((-25,48,-36,16,-3),(-3,-10,18,-6,1),
                    (1,-8,0,8,-1),(-1,6,-18,10,3),(3,-16,36,-48,25))
        slopes.append(dot(y[p:p+5],derivative[i-p]))
    return [(36*y[i],36*y[i]+slopes[i],36*y[i+1]-slopes[i+1],36*y[i+1])
            for i in range(len(y)-1)]


def product_controls(rows,y,k):
    x,z=[0]*4,[0]*4
    for i in range(max(0,k-3),min(k+1,4)):
        j=k-i
        fac=comb(3,i)*comb(3,j)
        for it,v in enumerate(rows[i]):
            x[it]+=fac*v*(36*U)
            z[it]+=fac*v*y[j]
    den=comb(6,k)*18*36*U
    require(sum(map(abs,x))<=2*den and sum(map(abs,z))<=4*den)
    return x,z,den


def curve(table):
    """Certify monotonicity of y and concavity of z as a function of y."""
    f,g,z=table
    out=[]
    for a1,a2,v in zip(f,g,z):
        u=[j-i for i,j in zip(a1,a2)]
        require(min(v)>=0 and max(v)<=36*U)
        a=[j-i for i,j in zip(u,u[1:])]
        b1=[j-i for i,j in zip(v,v[1:])]
        require(min(a)>0)
        aa=[j-i for i,j in zip(a,a[1:])]
        bb=[j-i for i,j in zip(b1,b1[1:])]
        # Cubic Bernstein coefficients of y'z''-z'y'' up to positive factors.
        for k in range(4):
            val=sum(comb(2,i)*(a[i]*bb[k-i]-b1[i]*aa[k-i])
                    for i in range(max(0,k-1),min(k,2)+1))
            require(val<0)
        out.append((min(u),max(u),max(v)))
    return out


def certify(row):
    lo,hi,*body=row
    n=hi-lo+1
    require(0<=lo<hi<=128 and n>=108)
    if len(body)==3:
        y,w,flag=body
        require(flag==1)
        values=[[U]*n,y]
        base=P
        qs=[1,1]
    elif len(body)==2:
        y,w=body
        values=[y]
        base=P
        qs=[1]
    else:
        f,g,w,q=body
        require(type(q)==int and 0<q<50)
        require(f[0]==g[-1]==U and f[-1]==g[0]==0)
        require(g[hi-lo-82]==f[82]==0)
        values=[f,g,[U-i-j for i,j in zip(f,g)]]
        base=W
        qs=[q,q,100-2*q]
    require(all(len(v)==n and all(type(t)==int for t in v) for v in values+[w]))
    require(min(w)>0)
    table=[hermite(v) for v in values]
    require(all(abs(j)<=72*U for a in table for x in a for j in x))
    if len(qs)==3:
        ranges=curve(table)
        require(f[hi-lo-82]>0 and g[82]>0)
    else:
        ranges=[(min(u),max(u)) for u in table[-1]]
    ga,r=grams(FULL,base,lo,hi)
    g=[line[lo:hi+1] for line in G[lo:hi+1]]
    num,den=regression(r,w)
    operators=[operator(base,ga,r,g,num,den,v) for v in values]
    common=lcm(*qs)
    total=sum(qs) if len(qs)==3 else 1
    normscale=(L*D)**2*D
    yy=[[v*(L*D)**2 for v in line] for line in g]
    bound=Q(0)
    for k in range(n-1):
        p,rows=stencil(k,n)
        for degree in range(7):
            score=0
            for (xx,yx,_),data,q in zip(operators,table,qs):
                x,z,t=product_controls(rows,data[k],degree)
                v=0
                for i in range(4):
                    ii=p+i
                    for j in range(4):
                        jj=p+j
                        v+=x[i]*x[j]*xx[ii,jj]-2*z[i]*x[j]*yx[ii,jj]+z[i]*z[j]*yy[ii][jj]
                score+=v*(common//q)
            bound=max(bound,Q(score*total,common*t*t*normscale))
    error=root(bound+sum(Q(total,q) for q in qs)*EPS)
    error+=rest*sum(2+hs for _,_,hs in operators)
    return error,ranges


def read():
    return json.loads((HOME/'three_secants.json').read_text(encoding='utf8'))


def scalar():
    """Uniform scalar inequality. r in [0,d] is the remaining component."""
    D2=w6**2+e**2
    B0=(D2-goal**2)/(2*goal)
    require(B0>0 and d<=b<=joint<2*d)
    worst=Q(0)
    for j in range(1000):
        r0,r1=d*j/1000,d*(j+1)/1000
        A=min(joint,root(b*b+min(d*d,r1*r1+e*e)))
        # For v>=s the endpoint B=s suffices; for v<s test B=B0.
        worst=max(worst,d*(A+r0)/(d+r0))
        D1=(B0+goal)*A+d*r0
        D0=A*A+r0*r0+2*d*r0
        aa=min(Q(1),D1/D0)
        require(B0+goal>A and D2-2*D1*aa+D0*aa*aa>=0)
    print('Scalar bound at B=s:',decimal(worst,True))
    require(worst<=goal)


def coverage(row,error,ranges):
    lo,hi=row[:2]
    result=set()
    unit=36*U
    left=min(i[0] for i in ranges)
    right=max(i[1] for i in ranges)
    for i in range(21):
        for j in range(i+107,128):
            if i<lo or j>=hi:continue
            x=ranges[i-lo]
            y=ranges[j-lo]
            w=Q(y[0]-x[1],unit)
            if w<=0:continue
            if len(row)<=5:
                bias=Q(max(abs(left+y[0]),abs(x[1]+right)),unit)
                if len(row)==4:
                    if error*2+bias*d<=w*b:result.add((i,j))
                else:
                    t=(joint/error)**2
                    if t>1 and (t-1)*(t*w*w-4)>=t*bias*bias:result.add((i,j))
            else:
                if x[1]>=0 or y[0]<=0:continue
                gamma=Q(max(x[2],y[2]),unit)
                delta=Q(max(unit+x[1],unit-y[0]),unit)
                f,g=row[2:4]
                def point(k):
                    return Q(g[k-lo]-f[k-lo],U),1-Q(f[k-lo]+g[k-lo],U)
                def secant(first,second):
                    u,v=point(first)
                    p,z=point(second)
                    t=(z-v)/(p-u)
                    return t,v-u*t
                sl,al=secant(i+1,j+1-82)
                sr,ar=secant(i+82,j)
                if w*sl<=gamma or -w*sr<=gamma:continue
                left_factor=1/(w*sl-gamma)
                right_factor=1/(-w*sr-gamma)
                edge=(left_factor+right_factor)*gamma*(1+delta/w)
                middle=left_factor*max(0,1-al)+right_factor*max(0,1-ar)
                cost=error*(1+2*max(edge,middle))
                if cost<=goal:result.add((i,j))
    return result


def windows(data):
    for size in [4,5,6]:
        required={(i,j) for i in range(21) for j in range(i+107,128)}
        print('Template size',size,'pairs',len(required))
        choices={}
        for row in data:
            if len(row)!=size:continue
            err,ranges=certify(row)
            key=tuple(row[:2])
            choices[key]=coverage(row,err,ranges)
            print(key,decimal(err,True),len(choices[key]),flush=True)
        while required:
            key=max(choices,key=lambda k:len(choices[k]&required))
            new=choices[key]&required
            if not new:break
            required-=new
            print('selected',key,len(new),len(required))
        require(not required)


if __name__=='__main__':
    # The public constant w6 is certified separately by verify_widths.py.
    certify_spaces()
    scalar()
    windows(read())
    require(goal==Q(171,100000))
    print('Certified: Delta_7 <= 0.001710.')
