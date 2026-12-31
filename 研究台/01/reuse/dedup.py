"""Group exact or CRLF-equivalent text, never deleting items or assuming semantic identity."""
import argparse
import json
from collections import Counter, defaultdict, deque
from pathlib import Path


def match_lines(text_a, text_b):
    """1-based line numbers in B corresponding to the successive lines in A."""
    slots = defaultdict(deque)
    for i, line in enumerate(text_b.replace("\r\n", "\n").split("\n"), 1):
        slots[line].append(i)
    out = []
    for line in text_a.replace("\r\n", "\n").split("\n"):
        if not slots[line]:
            raise ValueError("different line multisets")
        out.append(slots[line].popleft())
    if any(slots.values()):
        raise ValueError("different line multisets")
    return out


def solve(doc):
    if not isinstance(doc, dict) or not isinstance(doc.get("items"), list):
        raise ValueError("expected an items array")
    extra = doc.get("reordered", False)
    if type(extra) is not bool:
        raise ValueError("reordered must be boolean")
    ids = set()
    exact, normalized = defaultdict(list), defaultdict(list)
    for item in doc["items"]:
        if not isinstance(item, dict) or not isinstance(item.get("id"), str) or not isinstance(item.get("text"), str):
            raise ValueError("each item needs string id and text")
        ident, text = item["id"], item["text"]
        if ident in ids:
            raise ValueError("duplicate id")
        ids.add(ident)
        exact[text].append(ident)
        normalized[text.replace("\r\n", "\n")].append(ident)
    groups = list(normalized.values())
    out = dict(groups=groups, exact_groups=list(exact.values()), count=len(ids),
               representatives=[group[0] for group in groups],
               saved_reads=len(ids)-len(groups), exact_saved_reads=len(ids)-len(exact),
               normalization="CRLF to LF once; no other edits", semantic_equivalence_guaranteed=False)
    if extra:
        bags = defaultdict(list)
        for text, group in normalized.items():
            key = frozenset(Counter(text.split("\n")).items())
            bags[key].append(group[0])
        out["reordered_candidates"] = [g for g in bags.values() if len(g)>1]
    return out


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("--reordered", action="store_true", help="also report line permutations separately")
    args = parser.parse_args()
    try:
        doc = json.loads(args.input.read_text(encoding="utf-8-sig"))
        if args.reordered and isinstance(doc, dict):
            doc["reordered"] = True
        print(json.dumps(solve(doc), indent=2))
    except (ValueError,OSError) as exc:
        parser.error(str(exc))
