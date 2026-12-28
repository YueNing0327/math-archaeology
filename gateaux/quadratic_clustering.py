"""Quadratic coalescing without sign constraints, standard library.

No arguments: verify constants and the 17-site example. Optional CSV columns
x,p (rational positions and nonnegative weights, not observed values).
Use python -I -B -X utf8 quadratic_clustering.py [input.csv].
The eighth-site bound 1/1004 is a theorem, not inferred from sample points.
"""
import csv
from fractions import Fraction as Q
from math import factorial as fact
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from parallel_transport import kernel, D, ERR, N

E, L, H = Q(1,1004), Q('1.067'), Q('3.12')
K, R = 585, Q('0.000549')
LO, HI = Q('1.398'), Q('1.564')


def require(ok):
    if not ok:
        raise ArithmeticError('invalid certificate')


def up(x, places=12):
    d=10**places
    v=-((-x*d)//1)
    return f'{v//d}.{v%d:0{places}d}'


def check_constants():
    # Old kernel() floors each of 34^2 summands after scaling by D.
    require(N==34 and D==10**36 and ERR==10**6)
    require(Q(N*N,D)+Q(72,fact(N-1)) < Q(ERR,D))
    require(Q('2.72')**2*25*720 < 46**2*64)
    for order,bound,lip in [(2,H,46),(1,L,H)]:
        high=max(kernel(i,i,512,order) for i in range(512,1025))
        require(bound>Q(lip,1024))
        require(Q(high+ERR,D)<(bound-Q(lip,1024))**2)
    require(Q(kernel(2,2,1,0)-ERR,D)>LO**2)
    require(Q(kernel(1,1,1,0)+ERR,D)<HI**2)

    # Supremum G(x,y)/G(x,x), enclosing both x and y in closed cells.
    cells,cut,scale=64,15,10**16
    width=4*cells*cells
    terms=[(n,m,fact(n)*fact(m)) for n in range(1,cut+1)
           for m in range(1,cut+1)]
    tail=4*Q(cut+2,(cut+1)*fact(cut+1))
    safety=cut**2+int(tail*scale)+1
    maximum=Q(0)
    for i in range(cells,2*cells):
        low=sum(width*scale//((width+((n-m)*(i+1))**2)*f)
                for n,m,f in terms)
        for j in range(cells,2*cells):
            high=safety+sum(width*scale//((width+max(
                0,n*i-m*(j+1),m*j-n*(i+1))**2)*f) for n,m,f in terms)
            maximum=max(maximum,Q(high,low))
    require(maximum<Q('1.031'))
    print('G(x,y)/G(x,x), 4096 closed cell pairs <=',up(maximum))

    v=L**2*2*HI/K
    m,A,gamma=Q('1.395'),Q('1.035'),Q('0.509')
    require(LO**2-v>m*m)
    require(Q('1.031')*(1+v/m**2)<A)
    require((A+E/(2*m))/(1+A)<gamma)
    needed=H+gamma*L**2/E
    require(K>=needed and K*R<L and K*R**2>=2*L*R-E)
    print('Sufficient quadratic coefficient <=',up(needed))
    radius=Q('0.0000825')
    cap=E+K*radius**2
    require(radius<R and cap<Q('0.001'))
    print('Eight clusters, radius',radius,'upper <=',up(cap))


def penalty(d):
    require(d>=0)
    return K*min(R,d)**2+2*L*max(0,d-R)


def one_centre(group):
    """Weighted convex one-dimensional location. Sweep the two kinks per site."""
    # Half derivative = A*c+B between consecutive kinks.
    A,B=0,-L*sum(w for _,w in group)
    events={}
    for x,w in group:
        for y,dA,dB in ((x-R,K*w,w*(L-K*x)),(x+R,-K*w,w*(L+K*x))):
            a,b=events.get(y,(0,0))
            events[y]=a+dA,b+dB
    prev=None
    for y in sorted(events):
        if A*y+B>=0:
            require(A>0 and prev is not None)
            c=-B/A
            require(prev<=c<=y)
            break
        a,b=events[y]
        A+=a
        B+=b
        if A*y+B>=0:
            c=y
            break
        prev=y
    else:
        raise ArithmeticError('no minimizer')
    require(group[0][0]<=c<=group[-1][0])
    return sum(w*penalty(abs(x-c)) for x,w in group),c


def compress(data, count=8):
    """Return the optimal penalty and one list of at most count centres."""
    require(count>0 and data and all(1<=x<=2 and w>=0 for x,w in data))
    data=sorted((x,w) for x,w in data if w)
    require(data)
    n=len(data)
    mass=sum(w for x,w in data)
    cell={(i,j):one_centre(data[i:j]) for j in range(1,n+1) for i in range(j)}
    best={0:(Q(0),())}
    for _ in range(min(count,n)):
        best={0:(Q(0),()),**{j:min(
            (value+cell[i,j][0],centres+(cell[i,j][1],))
            for i,(value,centres) in best.items() if i<j)
            for j in range(1,n+1)}}
    cost,centres=best[n]
    require(cost==sum(w*penalty(min(abs(x-c) for c in centres)) for x,w in data))
    return cost/mass,centres


def demonstration():
    centres=[Q(k,100) for k in (105,118,130,143,157,170,182,195)]
    data=[(c+Q(j,10**6),2499) for c in centres for j in (-45,45)]
    data.append((centres[0]+Q(3,1000),16))
    require(sum(w for _,w in data)==40000)
    fixed=sum(w*penalty(min(abs(x-c) for c in centres)) for x,w in data)/40000
    require(E+fixed<Q('0.000999363'))
    print('Fixed 8 centres, 17 weights, upper <=',up(E+fixed))
    return data


if __name__=='__main__':
    check_constants()
    require(len(sys.argv)<=2)
    if len(sys.argv)==2:
        with Path(sys.argv[1]).open(encoding='utf-8-sig',newline='') as stream:
            data=[(Q(row['x']),Q(row['p'])) for row in csv.DictReader(stream)]
    else:
        data=demonstration()
    cost,centres=compress(data)
    print('Centres:',*(str(x) for x in centres))
    print('Weighted penalty <=',up(cost))
    print('For these masses and any signs: normalized true loss <=',up(E+cost))
    print('Certified at .001:',E+cost<=Q(1,1000))
