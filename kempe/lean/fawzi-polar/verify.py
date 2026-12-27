"""Build project sources, never run Lake in the cache provider.
The compiler and leanchecker, not this script, check the proofs.
"""
import argparse
import concurrent.futures as futures
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
sys.stdout.reconfigure(encoding="utf-8")
from uuid import uuid4

ROOT = Path(__file__).resolve().parent
SRC = ROOT / "Fawzi"
DEFAULT_PKGS = ROOT / ".lake" / "packages"
REV = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
DEPS = "mathlib batteries Cli Qq aesop plausible LeanSearchClient proofwidgets importGraph".split()
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def arm(name):
    if name == "Body":
        return None
    if name == "RouteA" or name.startswith("A"):
        return "A"
    if name == "RouteB" or name.startswith("B"):
        return "B"
    return None


def inventory(route=""):
    """Select all common modules and at most the specified arm, with no cross-imports."""
    root_key = "Audit" + route if route else "AuditAll"
    files, deps, names = {}, {}, {}
    for source in sorted(SRC.glob("*.lean")):
        if route and arm(source.stem) not in (None, route):
            continue
        module = "Fawzi." + source.stem
        lines = source.read_text(encoding="utf-8-sig").splitlines()
        files[module] = source
        deps[module] = {s.split()[1] for s in lines if s.startswith("import Fawzi.")}
        for imported in deps[module]:
            if arm(imported.split(".")[1]) not in (None, arm(source.stem)):
                raise ValueError(f"Cross-route import: {module} -> {imported}")
        ns, names[module] = [], []
        for line in lines:
            if line.startswith("namespace "):
                ns.append(line.split()[1])
            elif ns and line.strip() == "end " + ns[-1]:
                ns.pop()
            m = re.match(r"^(?:@\[[^\]]+\]\s*)?(?:theorem|lemma)\s+([^\s:(]+)", line)
            if m:
                names[module].append(".".join(ns + [m[1]]))
    roots = sorted(set(files) - set().union(*deps.values()))
    lines = ["import " + key for key in roots]
    flag = (" --" + route.lower()) if route else ""
    lines += ["", f"/-! Public audit. Regenerate with python -B verify.py{flag} --prepare. -/", ""]
    checks = [name for names_in_file in names.values() for name in names_in_file]
    lines += ["#print Fawzi." + name for name in [
        "affineMatrix", "spectrahedron", "polar", "BoundaryEquation", "boundaryDegrees",
        "HasEquation", "DegreeBound", "Body", "Realization", "Verified", "A.target", "B.target"]]
    if route != "B":
        lines += ["#print Fawzi.A." + name for name in [
            "gridU", "gridLMI", "pencilOrigH", "pencilIntH", "setOrig", "setInt", "uniformTarget"]]
    if route != "A":
        lines += ["#print Fawzi.B." + name for name in [
            "lineMatrix", "constantMatrix", "directionMatrix", "degreeProduct", "IsBoundaryBranch", "realPolarFrontier", "complexPolarClosure",
            "HasPencilInverse", "HasGenericNormalRank", "pencilSet", "projection", "coneHilbert"]]
    lines += ["#check " + name for name in checks]
    if len(checks) != len(set(checks)): raise RuntimeError("Duplicate theorem")
    for mod, group in names.items():
        if group:
            lines += ["", "-- " + mod]
            lines += ["#print axioms " + name for name in group]
    files[root_key] = ROOT / (root_key + ".lean")
    deps[root_key] = set(roots)
    return files, deps, set(checks), "\n".join(lines) + "\n"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(args, env=None):
    p = subprocess.run(args, cwd=ROOT, env=env, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
    if p.returncode:
        raise RuntimeError(f"{args}: {p.returncode}\n{p.stdout}")
    return p.stdout.strip()


def audit(stdout, names):
    seen = set()
    for name, axioms in re.findall(r"'([^\s]+)' depends on axioms:\s*\[([^\]]*)\]", stdout):
        if set(map(str.strip, axioms.split(","))) - ALLOWED:
            raise ValueError(f"{name}: {axioms}")
        seen.add(name)
    seen.update(re.findall(r"'([^\s]+)' does not depend on any axioms", stdout))
    if not names or seen != names:
        raise ValueError(f"Incomplete audit: {seen ^ names}")

def main():
    cli = argparse.ArgumentParser()
    cli.add_argument("--prepare", action="store_true")
    cli.add_argument("--jobs", type=int, default=4, choices=range(1,9))
    cli.add_argument("--packages", type=Path, default=DEFAULT_PKGS)
    cli.add_argument("--bin", type=Path)
    cli.add_argument("--resume", help="UUID of a prior build of this project")
    choice = cli.add_mutually_exclusive_group()
    choice.add_argument("--a", action="store_const", const="A", dest="route")
    choice.add_argument("--b", action="store_const", const="B", dest="route")
    args = cli.parse_args()
    route = args.route or ""
    report = f"verification-{route}.txt" if route else "verification.txt"
    root_key = "Audit" + route if route else "AuditAll"
    files, deps, names, source = inventory(route)
    root = files[root_key]
    if args.prepare:
        root.write_text(source, encoding="utf-8")
        print(f"Audit: {len(files)} modules, {len(names)} theorems")
        return
    if root.read_text(encoding="utf-8") != source:
        raise RuntimeError("Source inventory changed. Regenerate with python -B verify.py --prepare")
    if args.bin is None:
        args.bin = Path(run(["lean", "--print-prefix"]).strip()) / "bin"
    suffix = ".exe" if os.name == "nt" else ""
    version = run([args.bin / ("lean" + suffix), "--version"])
    rev = run(["git", "-C", args.packages / "mathlib", "rev-parse", "HEAD"])
    if "4.36.0," not in version or rev != REV:
        raise ValueError((version, rev))
    token = args.resume or uuid4().hex
    if not re.fullmatch("[0-9a-f]{32}", token):
        raise ValueError(token)
    folder = ROOT / ".build" / token
    (folder / "Fawzi").mkdir(parents=True, exist_ok=bool(args.resume))
    lib = [args.packages / d / ".lake" / "build" / "lib" / "lean" for d in DEPS]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,[folder]+lib)), LEAN_NUM_THREADS="2")
    print(version, rev, folder, sep="\n", flush=True)
    for source_file in files.values():
        if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b",source_file.read_text(encoding="utf-8-sig")):
            raise RuntimeError(f"Unapproved declaration or tactic: {source_file}")
    hashes = {k: sha(v) for k,v in files.items()}
    finished = {}
    ledger = folder / "progress.json"
    prior = json.loads(ledger.read_text()) if args.resume and ledger.exists() else {}

    # The audit is a leaf, not a prefix: leanchecker expands prefixes recursively.
    def build(key, mode):
        target = folder / files[key].relative_to(ROOT).with_suffix(".olean")
        if mode == "replay":
            out = run([args.bin / ("leanchecker" + suffix), "-v", key], dict(env, LEAN_NUM_THREADS="1"))
            if out != "replaying " + key:
                raise RuntimeError((key, out))
            return None
        tag = [version, rev, hashes[key], sorted((k, finished[k]["object"]) for k in deps[key])]
        tag = hashlib.sha256(repr(tag).encode()).hexdigest()
        item = prior.get(key, {})
        if (key != root_key and item.get("tag") == tag and target.exists()
                and item["object"] == sha(target)):
            return item
        out = run([args.bin / ("lean" + suffix), "-DwarningAsError=true",
                   "-o", target, files[key].relative_to(ROOT)], env)
        if key == root_key:
            (folder / "audit.txt").write_text(out+"\n", encoding="utf-8")
            audit(out, names)
        elif out:
            print(out, flush=True)
        if sha(files[key]) != hashes[key]:
            raise RuntimeError(f"{key}: edited while compiling")
        return {"tag":tag, "object":sha(target), "replayed":False}

    tasks = {}
    pending, replay = set(files), set()
    errors = []
    priority = {k: sum(k in ds for ds in deps.values()) for k in files}
    with futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while pending or replay or tasks:
            ready = sorted([k for k in pending if deps[k] <= finished.keys()],
                           key=lambda k: (-priority[k],k))
            while len(tasks) < args.jobs and (ready or replay):
                if ready:
                    k = ready.pop(0)
                    pending.remove(k)
                    mode = "compile"
                else:
                    k, mode = replay.pop(), "replay"
                tasks[pool.submit(build, k, mode)] = (k,mode)
            if not tasks and errors:
                break
            if not tasks:
                raise ValueError(f"Missing import or cycle: {pending}")
            for job in futures.wait(tasks, return_when=futures.FIRST_COMPLETED)[0]:
                k, mode = tasks.pop(job)
                if job.exception():
                    errors.append(str(job.exception()))
                    print(f"FAILED {k}: {job.exception()}", flush=True)
                    continue
                item = job.result()
                if mode == "compile":
                    finished[k] = item
                    if not item["replayed"]:
                        replay.add(k)
                else:
                    finished[k]["replayed"] = True
                print(f"{mode} {k}: OK", flush=True)
                snapshot = ledger.with_suffix(".tmp")
                snapshot.write_text(json.dumps({**prior, **finished}, indent=1))
                snapshot.replace(ledger)
    if errors:
        raise RuntimeError("See errors above; resume with --resume " + token)
    if any(sha(files[k]) != old for k,old in hashes.items()) or files != inventory(route)[0]:
        raise RuntimeError("Project changed. Regenerate audit and resume this build.")
    log = [version, "Mathlib " + rev, "Build " + token + " (warningAsError=true)"]
    log += ["Route " + (route or "A+B") + ": no cross-imports; .dev excluded.",
            "No unapproved proof markers. Mathlib cache used read-only.",
            "Allowed axioms: " + ", ".join(sorted(ALLOWED))]
    log += ["lean " + k + " : exit 0" for k in sorted(finished)]
    log.append((folder / "audit.txt").read_text(encoding="utf-8").strip())
    log.append(f"{len(files)} modules, {len(names)} public theorem checks: OK")
    done = [k for k in sorted(finished) if finished[k]["replayed"]]
    if len(done) != len(files):
        raise ValueError("Incomplete replay")
    log += ["leanchecker -v " + k + " : exit 0" for k in done]
    log.append(f"{len(done)} modules replayed (including audit).")
    log += [f"{hashes[k].upper()}  {files[k].relative_to(ROOT)}" for k in sorted(files)]
    for path in [folder, ROOT]:
        (path / report).write_text("\n".join(log)+"\n", encoding="utf-8")
    print(f"OK: {len(files)} files, {len(names)} public theorems, {len(done)} kernel replays.")


if __name__ == "__main__":
    main()
