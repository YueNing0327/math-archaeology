"""Recreate the two rank-three examples in the cover diagram over the integers."""
from fractions import Fraction
import json

def kron(A,B):
    return [[x*y for x in a for y in b] for a in A for b in B]

def rank(M):
    rows=[list(map(Fraction,row)) for row in M]
    r=0
    for j in range(len(M[0])):
        pivots=[i for i in range(r,len(rows)) if rows[i][j]]
        if not pivots:
            continue
        i=pivots[0]
        rows[i],rows[r]=rows[r],rows[i]
        for i in range(r+1,len(rows)):
            if rows[i][j]:
                q=rows[i][j]/rows[r][j]
                rows[i]=[x-q*y for x,y in zip(rows[i],rows[r])]
        r+=1
    return r

def build():
    triangle=((1,0),(0,1),(1,1))
    zero=(0,0)
    C=[x+zero for x in triangle]+[zero+x for x in triangle]
    one=[[a[0]*b[1]-a[1]*b[0]+a[2]*b[2] for b in C] for a in C]
    light=[[a[0]*b[0] for b in C] for a in C]
    first=kron(one,light)
    H=kron([a[:2] for a in C],[a[:2] for a in C])
    second=[[-a[1]*b[1]-a[2]*b[2]+a[3]*b[3] for b in H] for a in H]
    return first,second

def result():
    output=[]
    for M,w in zip(build(),[40,34]):
        active=[i for i,row in enumerate(M) if any(row)]
        cols=[i for i,col in enumerate(zip(*M)) if any(col)]
        rows=[''.join('+' if M[i][j]>0 else '-' if M[i][j]<0 else '.' for j in cols) for i in active]
        if (rank(M),sum(bool(v) for row in M for v in row))!=(3,w):
            raise ValueError('rank or weight mismatch')
        for table in (M,zip(*M)):
            for row in table:
                for axis in (1,6):
                    for start in range(36):
                        if (start//axis)%3==0 and row[start]+row[start+axis]!=row[start+2*axis]:
                            raise ValueError('product-space membership')
        output.append(dict(shape=[36,36],rank=3,weight=w,active=rows))
    return output

if __name__=='__main__':
    print(json.dumps(result(),indent=2))
