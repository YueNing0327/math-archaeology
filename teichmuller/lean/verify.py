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
SRC = ROOT / "JointEntropy"
DEFAULT_LEAN = None
DEFAULT_PKGS = ROOT / ".lake" / "packages"
REV = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
DEPS = "mathlib batteries Cli Qq aesop plausible LeanSearchClient proofwidgets importGraph".split()
SHOW = ["JointEntropy.G_core", "JointEntropy.joint_bounded", "JointEntropy.seven_next_bounded",
        "JointEntropy.seven_tail", "Teichmuller.rect_greatest", "Teichmuller.above_rectangle",
        "Teichmuller.linear_wins", "Teichmuller.geometric_greatest", "Teichmuller.pStar_bounds",
        "Teichmuller.sharp_iff_lower", "JointEntropy.mid_terminal", "Teichmuller.mid_range",
        "JointEntropy.six_concrete_balanced", "JointEntropy.Five.fixed_normal_transfer",
        "Teichmuller.box_min_iff_balance", "Teichmuller.sharp_of_balanced_unit",
        "JointEntropy.mid_first_corrected", "JointEntropy.mid_budget_eleven", "JointEntropy.mid_budget_ten_endpoint",
        "Teichmuller.ten_range", "JointEntropy.mid_tall_endpoint", "JointEntropy.mid_projection",
        "JointEntropy.mid_short_error", "JointEntropy.mid_plane_of_compression",
        "Teichmuller.five_transfer_at_face", "Teichmuller.six_of_layers", "Teichmuller.mid_of_layers",
        "JointEntropy.Comp.total_supermod", "JointEntropy.mid_compression",
        "JointEntropy.mid_plane", "JointEntropy.mid_plane_endpoint", "JointEntropy.Grid.normal_score",
        "JointEntropy.Grid.mid_normal", "JointEntropy.Grid.mid_normal_endpoint",
        "JointEntropy.Grid.normal_physical",
        "JointEntropy.Grid.mid_normal_cuts", "JointEntropy.Grid.boxWins_of_cuts",
        "JointEntropy.Grid.wins_of_tangential", "JointEntropy.Grid.equality_of_tangential",
        "JointEntropy.Grid.prefix_comparison", "JointEntropy.Grid.kernel_layer",
        "JointEntropy.Grid.second_projection", "JointEntropy.Grid.pure_projection",
        "JointEntropy.Grid.plane_unscaled", "JointEntropy.Grid.two_bills", "JointEntropy.Grid.transfer_row",
        "JointEntropy.Grid.merge_mean", "JointEntropy.Grid.merge_mono", "JointEntropy.Grid.merge_rebate",
        "JointEntropy.Grid.fullBill_eq", "JointEntropy.Grid.tangential_of_first",
        "JointEntropy.Grid.wins_of_first", "JointEntropy.Grid.equality_of_first",
        "Teichmuller.Mix.total_moment", "Teichmuller.Mix.gain_average",
        "Teichmuller.defeat_raise", "Teichmuller.boxWins_down", "Teichmuller.boxWins_iff_le_pStar",
        "Teichmuller.sharp_iff_endpoint", "Teichmuller.sharp_iff_equal", "Teichmuller.sharp_of_first",
        "JointEntropy.Grid.Ramp.plane_jet", "JointEntropy.Grid.Ramp.wall_bound",
        "JointEntropy.Grid.Ramp.clipped_claim", "JointEntropy.Grid.first_projection",
        "Teichmuller.sharp_from_eleven", "Teichmuller.pStar_eq_R_from_eleven",
        "Teichmuller.boxWins_from_eleven",
        "JointEntropy.Grid.Three.three_cycles", "JointEntropy.Grid.Three.signed_fill",
        "JointEntropy.Grid.Three.rectangle_test", "JointEntropy.Grid.Three.face_test",
        "Teichmuller.sharp_three", "Teichmuller.pStar_three",
        "Teichmuller.lower_from_larger", "JointEntropy.Ten.contact_exists",
        "JointEntropy.Ten.at_endpoint", "JointEntropy.Ten.irregular",
        "JointEntropy.Ten.Comp.total_supermod", "JointEntropy.Ten.mid_compression",
        "JointEntropy.Ten.mid_plane", "JointEntropy.Grid.Dec.ten_normal",
        "JointEntropy.Grid.Dec.Ramp.first_projection", "Teichmuller.wins_at_ten",
        "Teichmuller.sharp_ten", "Teichmuller.sharp_from_ten", "Teichmuller.pStar_eq_R_from_ten",
        "Teichmuller.bounds_to_ten", "Teichmuller.wins_to_ten",
        "Teichmuller.nine_range", "JointEntropy.Nine.at_endpoint", "JointEntropy.Nine.budget",
        "JointEntropy.Pairing.total_pair", "JointEntropy.paired_sort", "JointEntropy.Low.compressed",
        "JointEntropy.Nine.sheet_test", "JointEntropy.Grid.Narrow.Ramp.first_projection",
        "Teichmuller.sharp_nine", "Teichmuller.sharp_from_nine", "Teichmuller.pStar_eq_R_from_nine",
        "Teichmuller.bounds_to_nine", "Teichmuller.wins_to_nine",
        "Teichmuller.oct_range",
        "JointEntropy.Oct.at_endpoint",
        "JointEntropy.Oct.budget",
        "JointEntropy.Oct.sheet_test",
        "Teichmuller.sharp_eight",
        "Teichmuller.sharp_from_eight",
        "Teichmuller.pStar_eq_R_from_eight",
        "Teichmuller.bounds_to_eight",
        "Teichmuller.wins_to_eight",
        "Teichmuller.sept_range",
        "JointEntropy.Sept.at_endpoint",
        "JointEntropy.Sept.funded",
        "JointEntropy.Sept.small_budget",
        "JointEntropy.Sept.sheet_of_funding",
        "JointEntropy.Grid.Adaptive.transfer_row",
        "Teichmuller.sharp_seven",
        "Teichmuller.sharp_from_seven",
        "Teichmuller.pStar_eq_R_from_seven",
        "Teichmuller.bounds_to_seven",
        "Teichmuller.wins_to_seven",
        "Teichmuller.six_range",
        "JointEntropy.Hex.terminal",
        "JointEntropy.Grid.Six.normal_of_range",
        "JointEntropy.Hex.reserve",
        "JointEntropy.Grid.Six.Ramp.first_projection",
        "JointEntropy.Grid.Refined.income_bound",
        "JointEntropy.Grid.Refined.transfer_row",
        "Teichmuller.sharp_six_of_sheets",
        "Teichmuller.remaining_bounds",
        "Teichmuller.all_iff_three_endpoints",
        "JointEntropy.charged_sort",
        "JointEntropy.Hex.direct_rows",
        "JointEntropy.Hex.energy_tail",
        "JointEntropy.Hex.small_tail_plane",
        "JointEntropy.Hex.chargeable_tiny",
        "JointEntropy.Grid.Refined.projection",
        "Teichmuller.sharp_six_of_windows",
        "JointEntropy.Hex.charge_fits",
        "JointEntropy.Hex.charge_bound",
        "JointEntropy.Hex.reward_bound",
        "JointEntropy.Hex.bounded_high",
        "JointEntropy.Hex.tall_tail",
        "JointEntropy.Hex.high_window",
        "Teichmuller.sharp_six_of_short",
        "JointEntropy.Hex.Eval.Check.safe_row",
        "JointEntropy.Hex.Eval.raw_bound",
        "JointEntropy.Hex.Eval.Check.short_window",
        "Teichmuller.sharp_six",
        "Teichmuller.sharp_from_six",
        "Teichmuller.pStar_eq_R_from_six",
        "Teichmuller.wins_to_six",
        "Teichmuller.remaining_pair_bounds",
        "Teichmuller.all_iff_two_endpoints",
        "JointEntropy.Cross.high",
        "JointEntropy.Cross.short_line",
        "JointEntropy.Cross.long_line",
        "JointEntropy.Grid.Quart.real_row",
        "JointEntropy.Grid.Quart.angle",
        "JointEntropy.Grid.Quart.links",
        "JointEntropy.Grid.Quart.route",
        "Teichmuller.sharp_four_of_local",
        "JointEntropy.Cross.track",
        "JointEntropy.Cross.track_full",
        "JointEntropy.Grid.Site.flat",
        "JointEntropy.Grid.Site.normal_integral",
        "JointEntropy.Grid.Site.original_projection",
        "JointEntropy.Grid.Site.real_position",
        "JointEntropy.Grid.Site.pair",
        "Teichmuller.sharp_four_of_triangle",
        "JointEntropy.Grid.MinAxis.cyclic",
        "JointEntropy.Grid.MinAxis.triangle",
        "Teichmuller.sharp_four",
        "Teichmuller.pStar_four",
        "Teichmuller.sharp_except_five",
        "Teichmuller.all_iff_five",
        "Teichmuller.all_dimensions",
        "Teichmuller.sharp_five",
        "Teichmuller.pStar_eq_R",
        "Teichmuller.boxWins_iff_le_R",
        "Teichmuller.defeat_above_R"]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def inventory():
    files, deps, names = {}, {}, {}
    for source in sorted(SRC.glob("*.lean")):
        module = "JointEntropy." + source.stem
        lines = source.read_text(encoding="utf-8-sig").splitlines()
        files[module] = source
        deps[module] = {s.split()[1] for s in lines if s.startswith("import JointEntropy.")}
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
    lines += ["", "/-! Public theorem audit. Regenerate via verify.py --prepare. -/", ""]
    checks = [name for names_in_file in names.values() for name in names_in_file]
    lines += ["#check " + name for name in SHOW if name in checks]
    for mod, group in names.items():
        if group:
            lines += ["", "-- " + mod]
            lines += ["#print axioms " + name for name in group]
    files["JointEntropy"] = ROOT / "JointEntropy.lean"
    deps["JointEntropy"] = set(roots)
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
        if set(axioms.split(", ")) - ALLOWED:
            raise ValueError(f"{name}: {axioms}")
        seen.add(name)
    seen.update(re.findall(r"'([^\s]+)' does not depend on any axioms", stdout))
    if not names or seen != names:
        raise ValueError(f"Incomplete audit: {seen ^ names}")

def main():
    cli = argparse.ArgumentParser()
    cli.add_argument("--prepare", action="store_true")
    cli.add_argument("--jobs", type=int, default=1, choices=range(1,9))
    cli.add_argument("--packages", type=Path, default=DEFAULT_PKGS)
    cli.add_argument("--bin", type=Path, default=DEFAULT_LEAN)
    cli.add_argument("--resume", help="UUID of a prior build of this project")
    args = cli.parse_args()
    files, deps, names, source = inventory()
    root = files["JointEntropy"]
    if args.prepare:
        root.write_text(source, encoding="utf-8")
        print(f"Audit: {len(files)} modules, {len(names)} theorems")
        return
    if root.read_text(encoding="utf-8") != source:
        raise RuntimeError("Source inventory changed. Regenerate with python -B verify.py --prepare")
    if args.bin is None:
        args.bin = Path(run(["lean", "--print-prefix"])) / "bin"
    version = run([args.bin / "lean.exe", "--version"])
    rev = run(["git", "-C", args.packages / "mathlib", "rev-parse", "HEAD"])
    if "4.36.0," not in version or rev != REV:
        raise ValueError((version, rev))
    token = args.resume or uuid4().hex
    if not re.fullmatch("[0-9a-f]{32}", token):
        raise ValueError(token)
    folder = ROOT / ".build" / token
    (folder / "JointEntropy").mkdir(parents=True, exist_ok=bool(args.resume))
    lib = [args.packages / d / ".lake" / "build" / "lib" / "lean" for d in DEPS]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,[folder]+lib)), LEAN_NUM_THREADS="1")
    print(version, rev, folder, sep="\n", flush=True)
    hashes = {k: sha(v) for k,v in files.items()}
    finished = {}
    ledger = folder / "progress.json"
    prior = json.loads(ledger.read_text()) if args.resume and ledger.exists() else {}

    def build(key, mode):
        target = folder / files[key].relative_to(ROOT).with_suffix(".olean")
        if mode == "replay":
            out = run([args.bin / "leanchecker.exe", "-v", key], dict(env, LEAN_NUM_THREADS="1"))
            if out != "replaying " + key:
                raise RuntimeError((key, out))
            return None
        tag = [version, rev, hashes[key], sorted((k, finished[k]["object"]) for k in deps[key])]
        tag = hashlib.sha256(repr(tag).encode()).hexdigest()
        item = prior.get(key, {})
        if (key != "JointEntropy" and item.get("tag") == tag and target.exists()
                and item["object"] == sha(target)):
            return item
        out = run([args.bin / "lean.exe", "-DwarningAsError=true",
                   "-o", target, files[key].relative_to(ROOT)], env)
        if key == "JointEntropy":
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
                    if k != "JointEntropy" and not item["replayed"]:
                        replay.add(k)
                else:
                    finished[k]["replayed"] = True
                print(f"{mode} {k}: OK", flush=True)
                ledger.write_text(json.dumps(finished, indent=1))
    if errors:
        raise RuntimeError("See errors above; resume with --resume " + token)
    if any(sha(files[k]) != old for k,old in hashes.items()) or files != inventory()[0]:
        raise RuntimeError("Project changed. Regenerate audit and resume this build.")
    log = [version, "Mathlib " + rev, "Build " + token + " (warningAsError=true)"]
    log += ["lean " + k + " : exit 0" for k in sorted(finished)]
    log.append((folder / "audit.txt").read_text(encoding="utf-8").strip())
    log.append(f"{len(files)} modules, {len(names)} public theorem checks: OK")
    done = [k for k in sorted(finished) if finished[k]["replayed"]]
    if len(done) != len(files)-1:
        raise ValueError("Incomplete replay")
    log += ["leanchecker -v " + k + " : exit 0" for k in done]
    log.append(f"{len(done)} proof modules replayed.")
    log += [f"{hashes[k].upper()}  {files[k].relative_to(ROOT)}" for k in sorted(files)]
    for path in [folder, ROOT]:
        (path / "verification.txt").write_text("\n".join(log)+"\n", encoding="utf-8")
    print(f"OK: {len(files)} files, {len(names)} public theorems, {len(done)} kernel replays.")


if __name__ == "__main__":
    main()

