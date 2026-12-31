# 2027-01-01: adapt the preceding-volume path to the 06/07 archive layout only.
"""Reproduce all finite certificates and diagrams in volume VII; no outside packages."""
from pathlib import Path
import json,subprocess,sys
from concurrent.futures import ThreadPoolExecutor

base=Path(__file__).resolve().parent
checks=[('finite.py','finite.json'),('kappa/verify.py','kappa/verified.json'),
        ('blocks.py','blocks.json'),('ranks/examples.py','ranks/examples.json')]

def canonical(obj):
    return json.dumps(obj,sort_keys=True,allow_nan=False)

def run(spec):
    src,receipt=spec
    script=base/src
    cmd=[sys.executable,'-X','utf8','-I','-B',str(script)]
    if src=='kappa/verify.py':
        cmd.extend(['--prior',str(base.parent/'06/kappa')])
    raw=subprocess.check_output(cmd,cwd=script.parent)
    if canonical(json.loads(raw))!=canonical(json.loads((base/receipt).read_bytes())):
        raise ValueError('certificate mismatch '+receipt)
    return 'OK: '+src+' = '+receipt
if __name__=='__main__':
    with ThreadPoolExecutor(max_workers=3) as pool:
        for line in pool.map(run,checks):print(line,flush=True)
