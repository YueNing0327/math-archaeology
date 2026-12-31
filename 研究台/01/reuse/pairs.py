"""Reconcile two unordered lists of exact string IDs, preserving multiplicity."""
import argparse
from collections import Counter
import json
from pathlib import Path
import sys


def solve(doc):
    if not isinstance(doc,dict) or set(doc)!={'sent','received'}:
        raise ValueError('expected exactly sent and received')
    for field in ('sent','received'):
        values=doc[field]
        if not isinstance(values,list) or not all(isinstance(v,str) for v in values):
            raise ValueError(field+' must be a list of strings')
    sent,received=Counter(doc['sent']),Counter(doc['received'])
    differences=[]
    missing=extra=loose=matched=duplicate_ids=0
    for name,a in sent.items():
        b=received[name]
        matched+=min(a,b)
        duplicate_ids+=max(a,b)>1
        if a!=b:
            differences.append(dict(id=name,sent=a,received=b,delta=a-b,
                                    kind='sent_only' if not b else 'count_mismatch'))
            missing+=max(0,a-b)
            extra+=max(0,b-a)
            if not b:loose+=a
    for name,b in received.items():
        if name not in sent:
            duplicate_ids+=b>1
            differences.append(dict(id=name,sent=0,received=b,delta=-b,kind='received_only'))
            loose+=b
            extra+=b
    differences.sort(key=lambda d:d['id'])
    return dict(balanced=not differences,sent=len(doc['sent']),received=len(doc['received']),
                matched=matched,missing=missing,extra=extra,loose=loose,
                duplicate_ids=duplicate_ids,differences=differences)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input',help='JSON file or - for stdin')
    parser.add_argument('--strict',action='store_true',help='exit 1 when unbalanced')
    args=parser.parse_args()
    try:
        text=sys.stdin.read() if args.input=='-' else Path(args.input).read_text(encoding='utf-8-sig')
        answer=solve(json.loads(text))
        print(json.dumps(answer,indent=2))
        if args.strict and not answer['balanced']:sys.exit(1)
    except (OSError,ValueError) as err:parser.error(str(err))
