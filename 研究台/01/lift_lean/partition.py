"""Regenerate a branch schedule for the 28-row obstruction.
Only the generated Lean proof is authoritative; no trusted search routine.
"""
import json,itertools
from pathlib import Path
from collections import Counter
root=Path(__file__).resolve().parent
data=json.loads((root.parent/'shared'/'nine.json').read_bytes())
S=list(data['dual'])
W=list(data['dual'].values())
K=['????']+['?'*i+b+'?'*(3-i) for i in range(4) for b in '01']
F=(1<<28)-1
def fits(s,h):return all(i=='?' or i==j for i,j in zip(s,h))
def masks(k):
    V={sum(1<<i for i,s in enumerate(S) if fits(k,s) and fits(s,h)) for h in map(''.join,itertools.product('01',repeat=4))}
    return sorted(v for v in V if not any(v!=u and (u|v)==u for u in V))
def options():
    D=[masks(k) for k in K]
    return [[(j,v) for j,d in enumerate(D) for v in d if v>>i&1] for i in range(28)]
def branch(cand):
    todo=[(F,511,3)]
    tree=[]
    depth=[0]
    for idx,(mask,f,c) in enumerate(todo):
        if not mask:raise ValueError('counterexample')
        def rank(i):
            return (sum(f>>j&1 for j,v in cand[i])+int(W[i]<=c),i)
        p=min((i for i in range(28) if mask>>i&1),key=rank)
        ch=len(todo)
        if W[p]<=c:todo.append((mask^(1<<p),f,c-W[p]))
        for j,v in cand[p]:
            if f>>j&1:todo.append((mask&~v,f^(1<<j),c))
        depth.extend([depth[idx]+1]*(len(todo)-ch))
        tree.append(p+32*ch)
    return tree,todo,depth
def fun_table(name,typ,values,missing):
    def f(lo,hi):
        if lo+1==hi:return values[lo]
        m=(lo+hi)//2
        return f'(if i < {m} then {f(lo,m)} else {f(m,hi)})'
    return f'def {name} (i : Nat) : {typ} :=\n  if i < {len(values)} then '+f(0,len(values))+f' else {missing}\n'
def generate():
    D=options()
    tree,todo,depth=branch(D)
    assert max(tree)<2**21
    packed=[hex(sum(v<<(21*i) for i,v in enumerate(tree[t:t+256]))) for t in range(0,len(tree),256)]
    val=[str([(j,F-v) for j,v in d]) for d in D]
    text=fun_table('cost','Nat',list(map(str,W)), '0')+'\n'
    text+=fun_table('moves','List (Nat × Nat)',val,'[]')+'\n'
    text+=fun_table('chunk','Nat',packed,'0')+'\n'
    return text,(tree,todo,depth)
def probes():
    def probe(row):
        args = (f'({i},{"true" if b=="1" else "false"})' for i,b in zip('abcd',row) if b!='?')
        return '  {' + ', '.join(args) + '}'
    return '![\n'+',\n'.join(probe(row) for row in S)+']'
def confirm():
    from seed import literal
    val,(tree,todo,depth)=generate()
    if data['d']!=4 or data['z']!=80 or len(S)!=28 or set(W)-{1,2,3,4}:
        raise ValueError("unexpected game")
    labels=[('Schedule','SCHEDULE',val),('GameData','ROWS',probes()),('Twenty','SEED',literal)]
    for mod,marker,payload in labels:
        src=(root/(mod+'.lean')).read_text(encoding='utf8')
        seg=src.split('-- BEGIN '+marker+'\n')[1].split('-- END '+marker)[0]
        if seg.strip()!=payload.strip():
            raise ValueError('generated literal differs: '+mod)
    return {'rows':len(S),'weight':sum(W),'nodes':len(tree),'depth':max(depth),
            'children_of_root':tree[1]//32-tree[0]//32,'tables':len(data['mix']),
            'by_depth':[depth.count(i) for i in range(max(depth)+1)]}
if __name__=='__main__':print(json.dumps(confirm(),indent=2))
