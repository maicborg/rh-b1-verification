"""Prepare the exact source closure of the frozen candidate. Run from the CI workspace."""
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys

ROOT = "RFH123S.FinalFromQRH"
CANDIDATE = "ef0fd8c1632206856f8fa4efefb3e84405e98eed"
TREE = "19fb2ebfd245170b83c8a444d2c1e886b6547c21"
PINS = {
    "candidate": ("maicborg/rh-b1-verification", CANDIDATE),
    "port": ("AlexKontorovich/PrimeNumberTheoremAnd", "127b50e33f6033e2147921167a117af96d9ba4ea"),
    "oai": ("openai/math", "4eaee87548250b2682affda7d05d947c05554bae"),
    "compact": ("lsernau/grh-lean", "72fead102f663d5c7a407964a13dc0cf9d977207"),
    "rellich": ("abenenson/rellich-kondrachov", "70f85d4c1bf99c6e7d61e8be4daa6f3664d08d23"),
}
MATHLIB = "56a005855ea17e0b0958f73ec801ae140b0a1679"
LEAN = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
LOCAL = {"RFH123S", "OAI", "Lib", "New", "Statements", "PrimeNumberTheoremAnd", "RellichKondrachov"}
IMPORT = re.compile(r"^(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w'.«»]+(?:\.[\w'.«»]+)*)\s*$")

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def imports(source):
    # Imports are in the header. Drop nested block comments before reading it.
    depth = 0
    for line in source.splitlines():
        visible = []
        i = 0
        while i < len(line):
            if line.startswith("/-", i):
                depth += 1
                i += 2
            elif depth and line.startswith("-/", i):
                depth -= 1
                i += 2
            elif depth:
                i += 1
            elif line.startswith("--", i):
                break
            else:
                visible.append(line[i])
                i += 1
        line = "".join(visible).strip()
        if not line or line in {"module", "prelude"} or line.startswith("module "):
            continue
        match = IMPORT.fullmatch(line)
        if match:
            yield match[1]
        elif re.match(r"^(?:(?:public|private|meta)\s+)*import\b", line):
            raise ValueError(f"unrecognised import: {line}")
        else:
            break

def stage(port, out):
    edges, external, hashes = {}, set(), {}
    def visit(name):
        if name in {"New.Main", "RFH123S.Baseline"}:
            raise ValueError(f"terminal import {name}")
        if name in edges:
            return
        path = Path(*name.split(".")).with_suffix(".lean")
        source = port / path
        deps = sorted(set(imports(source.read_text())))
        edges[name] = deps
        hashes[name] = digest(source)
        dest = out / path
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, dest)
        for dep in deps:
            if dep.split(".")[0] in LOCAL:
                visit(dep)
            else:
                external.add(dep)
    visit(ROOT)
    if sum(n.startswith("RFH123S.") for n in edges) != 53:
        raise ValueError("the independently enumerated local closure is not 53")
    for item in ["lean-toolchain", "lakefile.toml", "lake-manifest.json"]:
        shutil.copyfile(port / item, out / item)
    manifest = json.loads((out / "lake-manifest.json").read_text())
    mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
    assert mathlib["rev"] == MATHLIB and mathlib["url"] == "https://github.com/leanprover-community/mathlib4.git"
    assert (out / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.35.0"
    graph = {"root":ROOT, "pins":PINS, "lean":LEAN, "mathlib":MATHLIB, "edges":edges,
             "external":sorted(external), "sources":hashes}
    (out / "graph.json").write_text(json.dumps(graph, indent=1, sort_keys=True) + "\n")
    files = sorted(p for p in out.rglob("*") if p.is_file())
    (out / "sources.sha256").write_text("".join(f"{digest(p)}  {p.relative_to(out)}\n" for p in files))
    print("Source closure", len(edges), "including 53 RFH123S modules.")
    print("Direct external roots", sorted({n.split(".")[0] for n in external}))
    print("Source inventory SHA256", digest(out / "sources.sha256"))

def prepare():
    for path, (repo, pin) in PINS.items():
        cmd = ["git", "-C", path, "rev-parse"]
        head = subprocess.check_output(cmd + ["HEAD"], text=True).strip()
        tree = subprocess.check_output(cmd + ["HEAD^{tree}"], text=True).strip()
        if head != pin or (path == "candidate" and tree != TREE):
            raise ValueError(f"checkout mismatch {path} {head} {tree}")
        print(repo, head, tree, flush=True)
    scripts = Path("candidate/scripts")
    subprocess.run([sys.executable, scripts/"prepare-qrh-port-v41.py", "port", "oai", "compact", "rellich"], check=True)
    subprocess.run([sys.executable, scripts/"prepare-rfh123s-final-env.py", "port", "compact"], check=True)
    shutil.copytree("candidate/RFH123S", "port/RFH123S")
    stage(Path("port"), Path("source"))
    order = subprocess.check_output([sys.executable, scripts/"dependency-map.py", "candidate", "FinalFromQRH"], text=True)
    graph = json.loads(Path("source/graph.json").read_text())
    assert {"RFH123S."+l.split()[0] for l in order.splitlines()} == {n for n in graph["edges"] if n.startswith("RFH123S.")}

if __name__ == "__main__":
    prepare()
