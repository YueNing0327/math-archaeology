"""Integer checks for the three-group embedding. Sample tests, not an infinite proof."""
import argparse,itertools,json,math,subprocess,sys
from fractions import Fraction
from pathlib import Path
HERE=Path(__file__).resolve().parent

def check(ok, label):
    if not ok:raise ValueError(label)

def mm(A,B):
    BT=list(zip(*B))
    return [[sum(x*y for x,y in zip(r,c)) for c in BT] for r in A]

def build(word):
    ell=len(word)
    h=ell-1
    n=ell+2
    # Helmert contrasts. Chain indices 0,h+1 denote visible contrasts.
    v=[[1]*j+[-j]+[0]*(n-1-j) for j in [h+1,*range(1,h+1),h+2]]
    norms=[sum(x*x for x in u) for u in v]
    for j,row in enumerate(mm(v,list(zip(*v)))):
        check(sum(v[j])==0 and sum(abs(x) for x in row)==row[j]==norms[j],'Helmert')
    L=math.lcm(*norms)
    def entry(s,i,j):
        return sum(v[k][i]*v[k+1][j]*(L//norms[k+1]) for k,c in enumerate(word) if c==s)
    D={s:[[entry(s,i,j) for j in range(n)] for i in range(n)] for s in 'AB'}
    t=2*max(abs(x) for M in D.values() for row in M for x in row)
    T={s:[[y+t for y in row] for row in M] for s,M in D.items()}
    # Actual matrices are T/(n*t) and P/(h+1).
    P=[[int(i<=h and j<=h) if i<=h else (h+1)*int(i==j) for j in range(n)] for i in range(n)]
    check(mm(P,P)==[[y*(h+1) for y in row] for row in P],'projection')
    for M in T.values():
        check(all(min(row)>0 and sum(row)==n*t for row in M+list(zip(*M))),'positive doubly stochastic')
        check(mm(mm(P,M),P)==[[t*(h+1)**2]*n for _ in range(n)],'single step')
    return T,P,n*t,L,v

def verify(word):
    T,P,scale,L,v=build(word)
    n=len(P);ell=len(word)
    unit=[[int(i==j) for j in range(n)] for i in range(n)]
    states={'':unit};seen=0;found=[]
    for k in range(1,ell+3):
        states={w+s:mm(U,M) for w,U in states.items() for s,M in T.items()}
        for q,B in states.items():
            observed=mm(mm(P,B),P)
            baseline=(ell**2)*(scale**k//n)
            check(sum(observed[i][i] for i in range(n))==n*baseline,(word,q,'trace'))
            if any(x!=baseline for row in observed for x in row):
                found.append(q)
                norm=sum(x*x for x in v[-1])
                for i in range(n):
                    for j in range(n):
                        check((observed[i][j]-baseline)*norm==ell**2*L**ell*v[0][i]*v[-1][j],(word,q,'matrix'))
            seen+=1
    check(found==[word],(word,found))
    return seen

def two_group(a):
    t=a['matrices'];T={s:[[Fraction(x) for x in row] for row in m] for s,m in t.items()}
    def remap(X):
        # For groups {0,1},{2,3}, use mean input and sum output.
        return [[sum(X[2*i+x][2*j+y] for x,y in itertools.product(range(2),repeat=2))/2
                  for j in range(2)] for i in range(2)]
    checks=0
    for k in range(1,7):
        for w in itertools.product('AB',repeat=k):
            full=T[w[0]];fast=remap(full)
            for s in w[1:]:
                full=mm(full,T[s]);fast=mm(fast,remap(T[s]))
            late=remap(full)
            gap=late[0][0]+late[1][1]-fast[0][0]-fast[1][1]
            check(all(late[i][j]-fast[i][j]==(-1)**(i+j)*gap/2
                      for i,j in itertools.product(range(2),repeat=2)),w)
            checks+=1
    return checks

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--switch',type=Path,help='optional path to the sibling observe.py')
    args=p.parse_args()
    data=json.loads((HERE/'ab.json').read_bytes())
    T,P,scale,_,_=build('AB')
    check(data['groups']==[0,0,1,2],'groups')
    check({s:[[str(Fraction(x,scale)) for x in row] for row in M] for s,M in T.items()}==data['matrices'],'ab')
    # The first macro-entry averages the two input rows and sums the first two columns.
    AB=mm(T['A'],T['B'])
    gap=Fraction(sum(AB[i][j] for i,j in itertools.product(range(2),repeat=2)),2*scale**2)-Fraction(1,2)
    check(gap==Fraction(1,384),'AB gap')
    cases={k:sum(verify(''.join(w)) for w in itertools.product('AB',repeat=k)) for k in range(2,6)}
    out={'target_count':sum(2**k for k in cases),'by_target_length':cases,'probes':sum(cases.values()),
         'all_traces_equal':True,'one_failure_per_target':True,'two_group_checks':two_group(data),
         'example_macro_gap':str(gap)}
    if args.switch:
        tool=json.loads(subprocess.check_output([sys.executable,'-I','-B',str(args.switch),'--front-only',str(HERE/'ab.json')]))
        f=tool['fastest']
        check(tool['hidden']==1 and tool['visible']==3 and f['word']=='AB' and f['gap']==str(gap)
              and all(tool['checks'].values()),'crosscheck')
        out['switch']=dict(word=f['word'],hidden=tool['hidden'],visible=tool['visible'],gap=f['gap'],checks=tool['checks'])
    print(json.dumps(out,indent=2))

if __name__=='__main__':main()
