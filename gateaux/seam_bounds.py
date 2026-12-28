"""A 96-cell seam and two homogeneous P/W bounds. No floating point.
See local-peak-and-nine-runs.md. Reuse the long-window and scalar certificates.
"""
from fractions import Fraction as Q
from pathlib import Path
import json
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import scalar_credit as scalar
import small_projection as square
from scalar_credit import U,root,require,decimal

unit=Q(1,10**6)
T,A,R=1120*unit,986*unit,23*unit
require((scalar.HEAD,scalar.TAIL,scalar.GAP)==(97,78,20))
require(scalar.FULL==(0,8,24,43,63,84,103,120,128))


def seam():
    # End cell difference 96, both remaining spans >=78 after dropping
    # either end, start i<12. Only the near/near secants are needed.
    trials=json.loads((HERE/'small_projection.json').read_text('ascii'))
    _,arcs=scalar.read()
    done=set()
    for index,first,last in ((8,0,5),(4,6,9),(2,10,11)):
        row=trials[index]
        key,lo,hi,a,b,c,d,_,_,_=row
        arc=arcs[key]
        require(a==b and c==d and lo<=first<=last<last+96<hi)
        cost2,tail,lam,ranges=square.certify(row,arc)
        f,g,_,q=arc[6:]
        def point(k):
            return Q(g[k-lo]-f[k-lo],U),1-Q(f[k-lo]+g[k-lo],U)
        def secant(j,k):
            x,y=point(j)
            u,v=point(k)
            require(x<u and (u<0 or x>0))
            slope=(v-y)/(u-x)
            return slope,y-slope*x
        peak=Q(0)
        for i in range(first,last+1):
            j=i+96
            # t_2 < i+19, t_8 >= i+78, so i+20 and j+1-20 suffice.
            require(j+1-78<=i+20 and i+78>=j+1-20)
            x,y=ranges[i-lo],ranges[j-lo]
            require(x[1]<0<y[0])
            w=Q(y[0]-x[1],36*U)
            gamma=Q(max(x[2],y[2]),36*U)
            delta=Q(max(36*U+x[1],36*U-y[0]),36*U)
            sl,al=secant(i+1,i+20)
            sr,ar=secant(j+1-20,j)
            require(sl*w>gamma and -sr*w>gamma)
            p=1/(sl*w-gamma)
            h=1/(-sr*w-gamma)
            u=1+2*(p+h)*gamma*(1+delta/w)
            v=1+2*(p*max(0,1-al)+h*max(0,1-ar))
            amp=root((2*q*u*u+(100-2*q)*v*v)/100)
            for t in (Q(0),R):
                peak=max(peak,amp*(root(cost2+lam*t*t)+tail)-t)
            done.add(i)
        require(peak<=915*unit)
        print('Seam template',index,'start',first,'to',last,'bound',decimal(peak,True))
    require(done==set(range(12)))


def scalar_charge():
    # Interpolate at intercept 986e-6, charging at most 3/4 per scalar unit.
    best={}
    for _,table in scalar.checks():
        for case,(rho,mu,m) in table.items():
            if rho>=A:
                continue
            t=(T-A)/(T-rho)
            require(0<t<1)
            if t*mu<=Q(3,4):
                best[case]=min(best.get(case,Q(100)),1+t*(m-1))
    require(best.keys()==scalar.universe() and len(best)==1984)
    slope=max(best.values())
    require(slope<Q(43,2))
    print('Long cases',len(best),'at intercept .000986, h slope <= .75, W slope <=',decimal(slope,True))


def arithmetic():
    # Lengths in millionths. Same units for the homogeneous charges.
    require(Q('972.735294')+23<996 and 915+23<996)
    require(Q('999.688330')-986<23*Q(3,4))
    require(915+23*Q(1,4)<986)
    require(986+Q(134,23)*Q('2.4')<1000)
    require(986+(1+Q(134,23))*Q('3.85')-Q('12.3')<1000)
    require(986+Q(43,2)*Q('.794')-Q(1,4)*Q('12.3')<1000)
    require(986+Q(43,2)*Q('.651')<1000)
    for z in (3163,3300):
        require(Q('2659.248')**2+(Q('465.883')+Q('.012')*z)**2<1000**2+2000*z)
    require(Q('2659.248')**2+Q('591.114')**2<1000**2+2000*3300)
    print('Projected obstruction: nine independent columns; 23 < minimum norm <= z < 3163.')
    print('Any true obstruction with <=9 runs: z > 3.85, r > .794. Length unit: 1e-6.')


if __name__=='__main__':
    seam()
    scalar_charge()
    arithmetic()
