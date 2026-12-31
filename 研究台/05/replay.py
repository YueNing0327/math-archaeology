"""Recompute the numerical certificates of V. Not a proof of general theorems."""
import json,sys,subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
base=Path(__file__).resolve().parent
checks=[
 ('kappa/lower.py','kappa/lower.json'),('kappa/upper.py','kappa/upper.json'),
 ('kappa/three.py','kappa/three.json'),('examples.py','examples.json'),
 ('labels/check.py','labels/checked.json'),('geometry/verify.py','geometry/evidence.json'),
 ('orbits/verify.py','orbits/checks.json')]
def canonical(obj):
    return json.dumps(obj,sort_keys=True,allow_nan=False)
def run(spec):
    src,receipt=spec
    script=base/src
    result=subprocess.check_output([sys.executable,'-X','utf8','-I','-B',str(script)],cwd=script.parent)
    if canonical(json.loads(result))!=canonical(json.loads((base/receipt).read_bytes())):
        raise ValueError('certificate mismatch '+receipt)
    return 'OK: '+src+' = '+receipt
if __name__=='__main__':
    with ThreadPoolExecutor(max_workers=3) as pool:
        for line in pool.map(run,checks):print(line,flush=True)
