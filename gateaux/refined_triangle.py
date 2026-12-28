"""A half-cell refinement of the inner triangle certificates."""
from pathlib import Path
import sys,json
from itertools import product
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from inner_triangle import (W,FULL,G,D,rest,require,inside,table_for,cost,
                            cases,hits,Q,decimal)
from verify_sample_count import N,PRODUCTS,U,T,ERR
from verify_secants import products
LIMIT=Q(1050,10**6)

def finegrid():
    m=256
    require(N==34 and ERR*D<T)
    A=4*m*m
    scale=[A*U//(A+k*k) for k in range(2*m*N+1)]
    grid=[[0]*(m+1) for _ in range(m+1)]
    for j in range(m+1):
        offsets=[k*(m+j) for k in range(1,N+1)]
        for i in range(j+1):
            if i%2==j%2==0:
                grid[i][j]=grid[j][i]=G[i//2][j//2]
                continue
            total=0
            for n,row in enumerate(PRODUCTS,1):
                x=n*(m+i)
                total+=sum(c*scale[abs(x-y)] for c,y in zip(row,offsets))
            grid[i][j]=grid[j][i]=total*D//T
    require(all(0<=v<3*D-2 for line in grid for v in line))
    mat=[[line[2*k] for k in FULL] for line in grid]
    ga=products(W,products(W,[mat[2*k] for k in FULL]))
    return grid,rest/16,ga,products(mat,W)

def verify(rows,frame,todo):
    worst=total=0
    for idx,row in enumerate(rows):
        lo,hi,a,b,c,d,h,k=row[:8]
        values,table,control=table_for(row,2 if frame else 1)
        inside(control,a-lo,d-lo,h-lo,k-lo,b-lo,c-lo,row[-1])
        bound,count=cost(row,values,table,frame)
        if bound>worst:worst,where=bound,idx
        if bound>LIMIT:
            print('Over limit',idx,row[:8],decimal(bound,True),flush=True)
        require(bound<=LIMIT)
        total+=count
        if frame:
            todo={x for x in todo if not (lo<=x[0]<a and d<=x[1]<hi
                  and (b if a<b else lo)<=x[2]<h and k<=x[3]<(c if c<d else hi))}
        else:
            todo.difference_update(hits(row))
    print('Templates',len(rows),'controls',total,'maximum',decimal(worst,True),
          'template',where,'remaining',len(todo),flush=True)
    return todo

def main():
    coarse,fine=json.loads(Path(__file__).with_suffix('.json').read_text('ascii'))
    todo=verify(coarse,None,cases())
    todo={tuple(2*u+v for u,v in zip(row,bits)) for row in todo
          for bits in product((0,1),repeat=4)}
    print('Refined cases',len(todo),flush=True)
    require(not verify(fine,finegrid(),todo))
    print('Nine points, WUz=0: C7 <=',decimal(LIMIT,True),'times mass.')

if __name__=='__main__':
    main()
