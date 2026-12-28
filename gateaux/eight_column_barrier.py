"""An eight-point obstruction to bounds using only the two price lists."""
import sys
import json
from pathlib import Path
from fractions import Fraction as Q
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from uncentered_prices import parameters
from double_energy import prices
from verify_correlation import require


def dot(a,b):
    return sum(u*v for u,v in zip(a,b,strict=True))


def check():
    z=Q(57,40)
    lam=[Q(269,50),18,70,307,1400,49000,1590000]
    F=1/sum(Q(1,v) for v in lam)
    _,A,w=parameters()
    old=prices(json.loads((HERE/'double_energy.json').read_text('ascii'))['reciprocal'])
    energy=dot(w[1:], [z*z]+lam)
    old_energy=dot(old, [z*z]+lam)
    require(energy<A and old_energy<Q(234306,100000)**2)
    I=range(8)
    H=[[(-1)**((i & j).bit_count()) for j in I] for i in I]
    require(all(dot(H[i],H[j])==8*int(i==j) for i in I for j in I))
    bags=[]
    for i in I:
        # Barycentric coordinates of the nearest point on the opposite facet.
        q=[(1-F*sum(Q(H[s][i]*H[s][j],lam[s-1]) for s in range(1,8)))/8
           for j in I]
        require(sum(q)==1 and q[i]==0 and all(q[j]>0 for j in I if i!=j))
        require(sum(lam[s-1]*dot(H[s],q)**2 for s in range(1,8))==F)
        bags.append(q)
    require(all(sum(col)==1 for col in zip(*bags)))
    require((z+Q(1000100,10**6))**2 < z*z+F < (z+Q(1000101,10**6))**2)
    print('Eight orthogonal sign rows, eight contacts and exact mass: OK')
    print('Price energies:', energy, old_energy*10**9//1, '/1e9 (old floor)')

    print('z:', z, 'radius squared:', F)
    print('Synthetic maximum in (1.000100, 1.000101), not on the original curve.')


if __name__=='__main__':
    check()
