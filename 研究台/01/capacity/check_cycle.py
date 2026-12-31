#!/usr/bin/env python3
"""Exhaust the unlabelled-output choices for one or two empty-key side slots.
Optional --decoder PATH runs an independent no-side-label compression solver.
"""
import argparse, itertools, json, subprocess, sys
from pathlib import Path
HERE=Path(__file__).resolve().parent

def need(ok, msg):
    if not ok:
        raise ValueError(msg)

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--decoder",type=Path,help="path to the companion decoder.py")
    args=ap.parse_args()
    src=HERE/"five-cycle.json"
    data=json.loads(src.read_text(encoding="utf8"))
    rows=data["rows"]
    need(data["k"]==0 and rows==[
        "".join("1" if j==i else "0" if j==(i+1)%5 else "?" for j in range(5))
        for i in range(5)],"different cycle input")
    def wins(d):
        return {i for i,r in enumerate(rows) if all(a=="?" or a==b for a,b in zip(r,d))}
    outputs=["".join(p) for p in itertools.product("01",repeat=5)]
    sets=[wins(d) for d in outputs]
    best1=max(map(len,sets))
    best2=max(len(a|b) for a,b in itertools.product(sets,repeat=2))
    three=["10100","01010","00001"]
    need([wins(d) for d in three]==[{0,2},{1,3},{4}],"3-slot witness inconsistent")
    need((best1,best2)==(2,4),"changed 1- or 2-slot optimum")
    result={"empty_key":{"outputs":len(outputs),"ordered_pairs":len(outputs)**2,
                        "best_by_slots":[0,best1,best2,5],"three_outputs":three}}
    if args.decoder:
        raw=subprocess.check_output([sys.executable,"-I","-B",str(args.decoder),str(src)])
        solved=json.loads(raw)
        single=solved["optimum"]["table"]["?????"]
        need(single in outputs and len(wins(single))==solved["optimum"]["score"]==best1,"decoder mismatch")
        need(solved["minimum_perfect_k"]==1,"expected exact one-label key")
        table=solved["perfect"]["table"]
        for i,row in enumerate(rows):
            need(any(len(k)==5 and k.count("?")>=4 and d in outputs and
                     all(a=="?" or a==b for a,b in zip(k,row)) and i in wins(d)
                     for k,d in table.items()),"unserved row "+row)
        result["no_side_labels"]={"best_empty_key":single,"minimum_perfect_k":1,"k1_table":table}
    print(json.dumps(result,ensure_ascii=False,indent=2))
if __name__=="__main__":
    main()
