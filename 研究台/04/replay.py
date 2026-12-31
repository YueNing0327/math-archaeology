"""Recompute the numerical certificates for IV. This is not a proof assistant."""
import json,sys,subprocess
from pathlib import Path

base=Path(__file__).resolve().parent
checks=[
 ('halfupper/verify.py','halfupper/checked.json'),
 ('halfreal/lower.py','halfreal/checked.json'),
 ('halflower/audit.py','halflower/checked.json'),
 ('nohit.py','nohit.json'),
 ('halfupper/onset.py','halfupper/onset.json'),
 ('halfreal/finite.py','halfreal/finite.json'),
 ('threshold/verify.py','threshold/verified.json'),
]
def canonical(obj):
    return json.dumps(obj,sort_keys=True,allow_nan=False)
if __name__=='__main__':
    for src,receipt in checks:
        script=base/src
        result=subprocess.check_output([sys.executable,'-X','utf8','-I','-B',str(script)],cwd=script.parent)
        if canonical(json.loads(result))!=canonical(json.loads((base/receipt).read_bytes())):
            raise ValueError('certificate mismatch '+receipt)
        print('OK:',src,'=',receipt,flush=True)
