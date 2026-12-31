"""Replay the VI finite certificates. The general theorems are paper proofs."""
import json,sys,subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
base=Path(__file__).resolve().parent
checks=[
 ('kappa/lower.py','kappa/lower.json'),('kappa/upper.py','kappa/upper.json'),
 ('finite_roots.py','finite_roots.json'),('analysis/check.py',None),
 ('examples.py','examples.json'),('ranks/examples.py','ranks/examples.json')]
def canonical(obj):
    return json.dumps(obj,sort_keys=True,allow_nan=False)
def run(spec):
    src,receipt=spec
    script=base/src
    result=subprocess.check_output([sys.executable,'-X','utf8','-I','-B',str(script)],cwd=script.parent)
    if receipt is None:
        if result.decode('utf8').splitlines()!=[
            'n=100000000 primes=5454 floor_case=430000 upper_bound=512117',
            'rational margins and window checks passed']:
            raise ValueError('certificate mismatch '+src)
        return 'OK: '+src+' (prime window and phase constants)'
    if canonical(json.loads(result))!=canonical(json.loads((base/receipt).read_bytes())):
        raise ValueError('certificate mismatch '+receipt)
    return 'OK: '+src+' = '+receipt
if __name__=='__main__':
    with ThreadPoolExecutor(max_workers=3) as pool:
        for line in pool.map(run,checks):print(line,flush=True)
