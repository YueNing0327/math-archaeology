"""Rebuild the two original modules and the bridge from source in a fresh temp directory.
SPDX-License-Identifier: Apache-2.0. Audit traversal adapted from the sibling
Goldbach Fusion tools/order_profile/stable/verify_sharp.py (Apache-2.0).
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
A = "Conjectures.SteinerFourFiveTwentyOne.ArbitraryUniverseResidualCertificate"
B = "Conjectures.MolsTen.ErdosGallaiSubsetInequality"
BRIDGE = "ResidualCut"
PINS = {A: "eee82e8f7ebd6c37b8b01b38bb3341c900a3d0dbf829b1d471e26dd37d9aebf9",
        B: "92b0fdbc8a0b24ec68ce620792c430ef0ebe4ea15c992fa291f10ed4ed5bbecd"}
MATHLIB = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
PROBE = r"""
import ResidualCut
import Lean
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let ours (n : Name) := n.toString == "ResidualCut" || n.toString.startsWith "Conjectures."
  for (n, ci) in env.constants.toList do
    let some i := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[i.toNat]!
    unless ours m do continue
    let ax ← collectAxioms n
    IO.println s!"AX\t{m}\t{n}\t{String.intercalate "," (ax.toList.map toString)}"
    let .thmInfo t := ci | continue
    for dep in t.value.getUsedConstants do
      let some j := env.getModuleIdxFor? dep | continue
      unless ours env.header.moduleNames[j.toNat]! do continue
      IO.println s!"EDGE\t{n}\t{dep}"
"""


def require(test, msg):
    if not test:
        raise ValueError(msg)


def run(project, stage):
    project = project.resolve(strict=True)
    packages = project / ".lake/packages"
    env = dict(os.environ, ELAN_TOOLCHAIN="leanprover/lean4:v4.36.0", LEAN_NUM_THREADS="2",
               LEAN_PATH=os.pathsep.join(map(str, [stage] + [p / ".lake/build/lib/lean"
                                        for p in sorted(packages.iterdir()) if p.is_dir()])))
    def call(*argv, cwd=stage):
        x = subprocess.run(argv, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                           encoding="utf8", cwd=cwd)
        require(x.returncode == 0, f"{argv}: {x.stdout}")
        return x.stdout

    version = call("lean", "--version").strip()
    revision = call("git", "rev-parse", "HEAD", cwd=packages / "mathlib").strip()
    require("version 4.36.0," in version and revision == MATHLIB, "Lean or Mathlib mismatch")
    modules = {}
    for module in (A, B, BRIDGE):
        src = Path(*module.split(".")).with_suffix(".lean")
        data = (HERE / src).read_bytes().replace(b"\r\n", b"\n")
        digest = hashlib.sha256(data).hexdigest()
        require(module == BRIDGE or digest == PINS[module], f"upstream source mismatch: {module}")
        (stage / src).parent.mkdir(exist_ok=True, parents=True)
        (stage / src).write_bytes(data)
        log = call("lean", "-j2", "-R", stage, "-o", src.with_suffix(".olean"), src)
        if module == BRIDGE:
            require(not log.strip(), log)
        modules[module] = dict(sha256_lf=digest, warnings=log.count("warning:"), audited=0)
    (stage / "Probe.lean").write_text(PROBE, encoding="utf8", newline="\n")
    edges = {}
    for line in call("lean", "-j2", "-R", stage, "Probe.lean").splitlines():
        tag, *data = line.split("\t")
        if tag == "AX":
            m, name, ax = data
            require(set(filter(None, ax.split(","))) <= {"propext", "Classical.choice", "Quot.sound"}, line)
            modules[m]["audited"] += 1
        elif tag == "EDGE":
            name, dep = data
            edges.setdefault(name, set()).add(dep)
        else:
            raise ValueError(line)
    paths = {}
    queue = [("ResidualCut.residual_cut",)]
    seen = set()
    while queue:
        path = queue.pop(0)
        cur = path[-1]
        if cur in seen:
            continue
        seen.add(cur)
        if cur in PINS or cur == "ResidualCut.pair_cut":
            paths[cur] = path
        for dep in sorted(edges.get(cur, ())):
            queue.append((*path, dep))
    require({A, B, "ResidualCut.pair_cut"} <= set(paths), "missing theorem-body edge")
    for module, record in modules.items():
        require(record["audited"] > 0, module)
        record["replay"] = call("leanchecker", "-v", module).strip()
    return dict(version=version, mathlib=revision, modules=modules, paths=paths, passed=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--project", type=Path, required=True, help="trusted local Lean project with built Mathlib")
    args = cli.parse_args()
    with tempfile.TemporaryDirectory(prefix="incidence-") as temp:
        print(json.dumps(run(args.project, Path(temp).resolve()), indent=2, ensure_ascii=False))
