"""Reproduce the Lean constant table from shared/nine.json, one row per ticket."""
from pathlib import Path
import json
data=json.loads((Path(__file__).resolve().parent.parent/"shared/nine.json").read_bytes())
order=["????","0???","1???","?0??","?1??","??0?","??1?","???0","???1"]
def line(q):
    t=q["table"]
    if sorted(t)!=sorted(order) or q["tickets"]*20!=data["z"]:
        raise ValueError("expected twenty equiprobable nine-entry tickets")
    def lean(s):
        if len(s)!=4 or set(s)-set("01"): raise ValueError("expected four bits")
        return "bits "+" ".join(("true" if b=="1" else "false") for b in s)
    return "  !["+", ".join(lean(t[k]) for k in order)+"]"
if len(data["mix"])!=20: raise ValueError("expected twenty tickets")
literal="![\n"+",\n".join(map(line,data["mix"]))+"]"
if __name__=="__main__":
    print(literal)
