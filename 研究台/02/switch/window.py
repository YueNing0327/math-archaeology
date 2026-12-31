"""Simultaneously optimal switch budget and slack in the length-plus-switch test window."""
from pathlib import Path
from fractions import Fraction
import argparse,sys,json
sys.path.insert(0,str(Path(__file__).resolve().parent))
from observe import ticket_bound,need
from ticket_factory import example
from factory import embed
from observe import zeros

def window(h,m,D):
    need(type(h)==type(m)==type(D)==int and h>=1 and m>=2 and D>=m,'need h>=1, m>=2 and D>=m')
    q=D-m
    k=ticket_bound(h,m,q)
    return dict(hidden_cap=h,letters=m,tickets=D,max_length=h+1,changes=k,
                slack=h//q if q else None,max_length_plus_changes=h+1+h//q if q else None)

def minimum(h,m,changes,slack):
    need(type(changes)==type(slack)==int and min(changes,slack)>=0,'nonnegative integer budgets required')
    lower=window(h,m,m+h+1)['changes']
    if changes<lower:return dict(feasible=False,at_least=lower)
    q0=h//(slack+1)+1
    q=next(k for k in range(1,5) if ticket_bound(h,m,k)<=changes)
    plan=window(h,m,m+max(q0,q))
    return dict(feasible=True,min_tickets=plan['tickets'],cost_for_changes=m+q,cost_for_slack=m+q0,guarantee=plan)

def tight_slack(h,m,D):
    window(h,m,D)
    need(h<=100 and m<=26 and D>m,'dense witness: h<=100, m<=26, D>m')
    ops={a:zeros(h+1,h+1) for a in 'ABCDEFGHIJKLMNOPQRSTUVWXYZ'[:m]}
    for i in range(h+1):
        j=1+i%(D-m+1)
        for a in ops:ops[a][i][(i+1)%(h+1)]=Fraction(int(a=='A')*D-j)
    return embed(ops,'positive')

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('hidden',type=int);p.add_argument('m',type=int)
    g=p.add_mutually_exclusive_group(required=True)
    g.add_argument('--tickets',type=int)
    g.add_argument('--limits',type=int,nargs=2,metavar=('CUTS','SLACK'))
    p.add_argument('--emit',choices=['cuts','slack'])
    a=p.parse_args()
    try:
        if a.limits:
            need(not a.emit,'supply --tickets when emitting a model')
            r=minimum(a.hidden,a.m,*a.limits)
        else:
            r=window(a.hidden,a.m,a.tickets)
            if a.emit:r=(tight_slack if a.emit=='slack' else example)(a.hidden,a.m,a.tickets)
        print(json.dumps(r,indent=2))
    except (ValueError,ArithmeticError) as ex:p.error(str(ex))
