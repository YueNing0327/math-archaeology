"""Check three known rank-eight obstructions against the fixed rank-nine test."""
from pathlib import Path
from fractions import Fraction as Q
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from orthogonal_obstruction import CASES,EXTRA,integer_gram,COST_SCALE,deletion_chain
from verify_widths import sample,D,K
from verify_secants import decimal,require,positive_inverse,root,dot,FULL

def check(nodes):
    require(len(nodes)==9 and (D,K,COST_SCALE)==(10**38,10**6,10**15))
    true=Q(deletion_chain(integer_gram(nodes)),COST_SCALE)
    tt=[(n-K)*128 for n in nodes]
    kk=[i*K for i in FULL]
    require(len(kk)==9)
    low=positive_inverse([[Q(sample(i,j)-18*(i==j),D) for i in tt] for j in tt])
    b2=1/sum(sum(map(abs,row)) for row in low)
    # Loewner upper Gram for the 18-column list, including repetitions.
    inv=positive_inverse([[Q(sample(i,j)+36*(i==j),D) for i in kk] for j in kk])
    def dist(t):
        x=[Q(sample(i,t),D) for i in kk]
        return Q(sample(t,t)+36,D)-dot(x,[dot(a,x) for a in inv])
    e2=max(map(dist,tt))
    require(b2>e2>=0)
    loss=true+root(b2)-root(b2-e2)+Q(1,10**12)
    print('  e upper',decimal(root(e2),True),'b lower',decimal(b2/root(b2),False),
          'P loss upper',decimal(loss,True))
    require(loss<Q(954,10**6))
    require(loss+4*Q(11,10**6)<Q(1,1000))

if __name__=='__main__':
    for label,nodes in zip('ABC',CASES+[EXTRA],strict=True):
        print(label, nodes)
        check(nodes)
