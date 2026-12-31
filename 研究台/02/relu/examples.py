"""Recompute and independently verify the seven offline example certificates."""
from pathlib import Path
import argparse,sys,json,re
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))
from radius import solve
from independent import verify
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--build',action='store_true')
    args=p.parse_args()
    file=ROOT/'index.html';text=file.read_text(encoding='utf8')
    match=re.search(r'<script type="application/json" id="seeds">(.*?)</script>',text)
    data={}
    for case in sorted((ROOT/'examples').glob('*.json')):
        net=json.loads(case.read_bytes())
        result=solve(net);receipt=verify(net,result)
        data[case.stem]=dict(input=net,result=result,check=receipt)
    raw=json.dumps(data,separators=(',',':'))
    if args.build:
        file.write_text(text[:match.start(1)]+raw+text[match.end(1):],encoding='utf8',newline='\n')
    elif json.loads(match[1])!=json.loads(raw):
        raise ValueError('embedded data differs')
    print("OK",len(data),"cases")
if __name__=='__main__':main()
