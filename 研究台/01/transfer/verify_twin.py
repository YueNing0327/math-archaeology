"""Fresh Twin/Frame compilation, term inspection and independent kernel replays."""
from pathlib import Path
import argparse,json,sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import verify

def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--project',type=Path,required=True)
    cli.add_argument('--output',type=Path)
    cli.add_argument('--compare',type=Path)
    args=cli.parse_args()
    verify.ORIGINALS={}
    verify.ORDER=['Twin','Frame']
    verify.TYPES=set()
    verify.EXPECTED={('DeskTransfer.'+x,y) for x,y in [
        ("twin_readout","Finset.all_card_le_biUnion_card_iff_existsInjective'"),
        ("twin_floor","DeskTransfer.twin_readout"),("twin_floor","DeskTransfer.fiber_cover"),
        ("frame_code","DeskTransfer.frame_fiber"),("frame_code","DeskTransfer.frame_bound"),
        ("frame_code","DeskTransfer.twin_floor"),("sharp_parallel","DeskTransfer.parallel_code"),
        ("sharp_opposite","DeskTransfer.frame_code"),("sharp_opposite","DeskTransfer.twin_readout")]}
    with verify.tempfile.TemporaryDirectory(prefix='transfer-',dir=HERE) as td:
        result=verify.verify(args.project.resolve(strict=True),Path(td),audit_name='AuditTwin')
    if args.output:
        with args.output.open('x',encoding='utf8',newline='\n') as f:
            json.dump(result,f,ensure_ascii=False,indent=2);f.write('\n')
    if args.compare:
        saved=json.loads(args.compare.read_bytes())
        for k in ('sha256','declarations','counts','types','proof_edges','axioms'):
            verify.check(saved[k]==json.loads(json.dumps(result[k])),k+' mismatch')
    print('PASS:',result['declarations'],'declarations,',len(result['proof_edges']),
          'proof edges,',len(result['kernel']),'kernel replays.')

if __name__=='__main__':main()
