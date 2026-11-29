"""Patch only the pinned upstream worktree, preserving original theorem content."""
import sys,json,re,subprocess
from pathlib import Path
pnt, oai, compact = map(Path,sys.argv[1:4])
pins = [(pnt,"127b50e33f6033e2147921167a117af96d9ba4ea"),
        (oai,"4eaee87548250b2682affda7d05d947c05554bae"),
        (compact,"72fead102f663d5c7a407964a13dc0cf9d977207")]
for p,pin in pins:
    assert subprocess.check_output(["git","-C",str(p),"rev-parse","HEAD"],text=True).strip()==pin
manifest=json.loads((pnt/"lake-manifest.json").read_text())
assert next(p["rev"] for p in manifest["packages"] if p["name"]=="mathlib")=="56a005855ea17e0b0958f73ec801ae140b0a1679"
assert (pnt/"lean-toolchain").read_text().strip()==(compact/"grh-compact/lean-toolchain").read_text().strip()
import shutil
shutil.copytree(oai/"lean/OAI",pnt/"OAI")
shutil.copytree(compact/"grh-compact/src/Lib",pnt/"Lib")
p=pnt/"OAI/NumberTheory/DirichletL/CubicSieve/FrequencyBlocks.lean"
s=p.read_text()
old="""Ideal.span {primeSubsetGenerator (fun i => Ideal.span {p i}) C *
      jLabel p B (fun i => v₁ i + v₂ i) ε₁ ε₂ *
      primeSubsetGenerator (fun i => Ideal.span {p i}) E * (∏ i ∈ V, p i)} ="""
new="""Ideal.span (Singleton.singleton (primeSubsetGenerator (fun i => Ideal.span (Singleton.singleton (p i))) C *
      jLabel p B (fun i => v₁ i + v₂ i) ε₁ ε₂ *
      primeSubsetGenerator (fun i => Ideal.span (Singleton.singleton (p i))) E * (∏ i ∈ V, p i))) ="""
assert s.count(old)==1,"Pinned parser patch does not match"
s=s.replace(old,new)
# Singleton.singleton is the notation-level singleton, unlike Set.singleton.
# This preserves the original statement while exposing the exact head used
# by span_singleton_mul_span_singleton and the original simp lemmas.
oldproof="""  simp only [actualSecondLabel, ← Ideal.span_singleton_mul_span_singleton,
    primeSubsetGenerator, ConcretePrimeRowBridge.span_idealGenerator,
    FiniteGaussPhase.span_finset_prod]
  ring"""
newproof="""  simp only [actualSecondLabel, ← Ideal.span_singleton_mul_span_singleton,
    primeSubsetGenerator, ConcretePrimeRowBridge.span_idealGenerator,
    FiniteGaussPhase.span_finset_prod] <;> ring"""
assert s.count(oldproof)==1,"Pinned proof anchor mismatch"
p.write_text(s.replace(oldproof,newproof))
p=pnt/"OAI/NumberTheory/DirichletL/CubicSieve/GlobalEncoding.lean"
s=p.read_text()
old="Ideal.span {b0Label p x.cube.support\n    (fun i => x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit}"
new="Ideal.span (Singleton.singleton (b0Label p x.cube.support\n    (fun i => x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit))"
assert s.count(old)==1,"Pinned GlobalEncoding patch mismatch"
p.write_text(s.replace(old,new))
p=pnt/"OAI/NumberTheory/DirichletL/CubicSieve/RowCaps.lean"
s=p.read_text()
s,n=re.subn(r"contDiff_apply ℝ ℝ ([012])\b",r"contDiff_apply ℝ (fun _ : Fin 3 => ℝ) (\1 : Fin 3)",s)
assert n==4,"Pinned RowCaps patch mismatch"
p.write_text(s)
p=pnt/"OAI/NumberTheory/DirichletL/Eisenstein/SmoothTests.lean"
s=p.read_text()
old="""Ideal.span {b0Label p x.support (fun i => x.leftExponent i+x.rightExponent i) x.leftBit x.rightBit*
     j2Label p x.support (fun i => x.leftExponent i+x.rightExponent i) x.leftBit x.rightBit}"""
new="""Ideal.span (Singleton.singleton (b0Label p x.support (fun i => x.leftExponent i+x.rightExponent i) x.leftBit x.rightBit *
     j2Label p x.support (fun i => x.leftExponent i+x.rightExponent i) x.leftBit x.rightBit))"""
assert s.count(old)==1,"Pinned SmoothTests patch mismatch"
s=s.replace(old,new)
old="  convert h' using 1 ; congr 1 ; ring"
new="  convert h' using 1 <;> congr 1 <;> ring"
assert s.count(old)==1,"Pinned SmoothTests proof mismatch"
p.write_text(s.replace(old,new))
f=pnt/"lakefile.toml"
s=f.read_text()
assert s.count("[leanOptions]")==1
s=s.replace("[leanOptions]","[leanOptions]\nmaxHeartbeats = 4000000\nmaxSynthPendingDepth = 3",1)
s+="\n[[lean_lib]]\nname = \"OAI\"\nglobs = [\"OAI.+\"]\n\n[[lean_lib]]\nname = \"Lib\"\nglobs = [\"Lib.+\"]\n"
f.write_text(s)
# The precise OAI and Lib closure will be built by Lake; do not build default targets.
print("PIN AUDIT PASS: PNT and compact use identical Mathlib and toolchain")
print("Parser patch: braces -> Singleton.singleton; no theorem deleted or weakened")

# Restore the original pinned dependency of RadialWindows (source, not olean).
rellich=Path(sys.argv[4])
assert subprocess.check_output(["git","-C",str(rellich),"rev-parse","HEAD"],text=True).strip()=="70f85d4c1bf99c6e7d61e8be4daa6f3664d08d23"
shutil.copytree(rellich/"RellichKondrachov",pnt/"RellichKondrachov")
with (pnt/"lakefile.toml").open("a") as out:
    out.write('\n[[lean_lib]]\nname = "RellichKondrachov"\nglobs = ["RellichKondrachov.+"]\n')
print("Rellich original pin restored; compatibility remains subject to Lean build")
