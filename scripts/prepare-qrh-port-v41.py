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

# Wiener and compact's ZerosCostDegree both export a different root `nabla`.
# Rename Wiener's forward difference and its uses before compiling the port.
wiener_path = pnt / "PrimeNumberTheoremAnd/Wiener.lean"
wiener = wiener_path.read_text()
assert "def nabla [Sub E]" in wiener, "Pinned Wiener definition mismatch"
wiener, renamed = re.subn(r"(?<![\w'])nabla(?![\w'])", "pntWienerForwardDifference", wiener)
assert renamed == 26, "Pinned Wiener use count mismatch"
wiener_path.write_text(wiener)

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

# Lean 4.35 / Mathlib pinned compatibility, V41 follow-up. Only temporary copies.
# Preserve all original statements; explicit pointwise rewrites and null-measurability.
p = pnt / "RellichKondrachov/Analysis/FunctionalSpaces/Sobolev/Euclidean/L2Compactness/Kernels.lean"
s = p.read_text()
old = "    simpa [ψ] using (continuous_const.mul hf_cont)"
new = "    rw [show ψ = (fun _ : E => I⁻¹) * f by\n      funext x\n      simp only [ψ, Pi.mul_apply]]\n    exact continuous_const.mul hf_cont"
assert s.count(old) == 1, (str(p), old)
s = s.replace(old, new)
old = "    simpa [ψ, smul_eq_mul] using\n      (HasCompactSupport.smul_left (f := fun _x : E => I⁻¹) (f' := f) hf_cs)"
new = "    rw [show ψ = (fun _ : E => I⁻¹) • f by\n      funext x\n      simp only [ψ, Pi.smul_apply', smul_eq_mul]]\n    exact HasCompactSupport.smul_left (f := fun _x : E => I⁻¹) (f' := f) hf_cs"
assert s.count(old) == 1, (str(p), old)
s = s.replace(old, new)
p.write_text(s)
p = pnt / "RellichKondrachov/Analysis/FunctionalSpaces/Sobolev/Euclidean/H1.lean"
s = p.read_text()
old = "    simpa using (HasCompactSupport.smul_left (f := fun _ : E => c) hf.2)"
new = "    rw [show c • f = (fun _ : E => c) • f by\n      funext x\n      simp only [Pi.smul_apply, Pi.smul_apply']]\n    exact HasCompactSupport.smul_left (f := fun _ : E => c) hf.2"
assert s.count(old) == 1, (str(p), old)
s = s.replace(old, new)
old = "  simpa [grad] using this"
new = "  unfold grad\n  exact this"
assert s.count(old) == 1, (str(p), old)
s = s.replace(old, new)
old = "  simpa [grad] using\n    (HasCompactSupport.comp_left (f := fderiv ℝ f) (g := (InnerProductSpace.toDual ℝ E).symm)\n      hf' (by simp))"
new = "  change HasCompactSupport (⇑(InnerProductSpace.toDual ℝ E).symm ∘ fderiv ℝ f)\n  exact HasCompactSupport.comp_left (f := fderiv ℝ f) (g := (InnerProductSpace.toDual ℝ E).symm)\n      hf' (by simp)"
assert s.count(old) == 1, (str(p), old)
s = s.replace(old, new)
old = "    simpa [grad, Function.comp] using\n      (tsupport_comp_subset\n        (g := (InnerProductSpace.toDual ℝ E).symm) (hg := by simp)\n        (f := fderiv ℝ f))"
new = "    change tsupport (⇑(InnerProductSpace.toDual ℝ E).symm ∘ fderiv ℝ f) ⊆ tsupport (fderiv ℝ f)\n    exact tsupport_comp_subset\n        (g := (InnerProductSpace.toDual ℝ E).symm) (hg := by simp)\n        (f := fderiv ℝ f)"
assert s.count(old) == 1, (str(p), old)
s = s.replace(old, new)
p.write_text(s)
p = pnt / "RellichKondrachov/MeasureTheory/Function/LpSpace/Restrict.lean"
s = p.read_text()
old = "(f := fun x : α => f x) hs).2 hf"
new = "(f := fun x : α => f x) hs.nullMeasurableSet).2 hf"
assert s.count(old) == 1, (str(p), old)
s = s.replace(old, new)
old = "(f := fun x : α => f x) hs).2 (Lp.memLp f)"
new = "(f := fun x : α => f x) hs.nullMeasurableSet).2 (Lp.memLp f)"
assert s.count(old) == 1, (str(p), old)
s = s.replace(old, new)
old = "(f := fun x : α => f x) hs)\n    -- Combine"
new = "(f := fun x : α => f x) hs.nullMeasurableSet)\n    -- Combine"
assert s.count(old) == 1, (str(p), old)
s = s.replace(old, new)
old = "      simpa using (Lp.coeFn_add (μ := μ.restrict s) f g)"
new = "      filter_upwards [Lp.coeFn_add (μ := μ.restrict s) f g] with x hx\n      simpa only [Pi.add_apply] using hx"
assert s.count(old) == 1, (str(p), old)
s = s.replace(old, new)
old = "      simpa using (Lp.coeFn_smul (μ := μ.restrict s) c f)"
new = "      filter_upwards [Lp.coeFn_smul (μ := μ.restrict s) c f] with x hx\n      simpa only [Pi.smul_apply] using hx"
assert s.count(old) == 1, (str(p), old)
s = s.replace(old, new)
p.write_text(s)
print("Rellich V41 follow-up: 11 checked source anchors; no declaration removed")

# Rellich next dependency layer: exact proof-term compatibility only.
def patch_rellich_next(path, old, replacement, count):
    p = pnt / 'RellichKondrachov' / path
    s = p.read_text()
    assert s.count(old) == count, (path, old, s.count(old))
    p.write_text(s.replace(old, replacement))
patch_rellich_next("Analysis/FunctionalSpaces/Sobolev/Euclidean/Translation.lean", "  simpa [translate] using hf.comp (contDiff_id.add contDiff_const)", "  change ContDiff ℝ 1 (f ∘ fun x : E => x + a)\n  exact hf.comp (contDiff_id.add contDiff_const)", 1)
patch_rellich_next("Analysis/FunctionalSpaces/Sobolev/Euclidean/Translation.lean", "  simpa [translate] using hf.comp_homeomorph (Homeomorph.addRight a)", "  change HasCompactSupport (f ∘ (Homeomorph.addRight a))\n  exact hf.comp_homeomorph (Homeomorph.addRight a)", 1)
patch_rellich_next("Analysis/FunctionalSpaces/Sobolev/Euclidean/Translation.lean", "  simpa [translate] using (fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := x) a)", "  change fderiv ℝ (fun y : E => f (y + a)) x = fderiv ℝ f (x + a)\n  exact fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := x) a", 1)
patch_rellich_next("Analysis/FunctionalSpaces/Sobolev/Euclidean/Translation.lean", "  simpa [translateL2] using\n    (MeasureTheory.Lp.coeFn_compMeasurePreserving (g := (g : MeasureTheory.Lp F (2 : ENNReal) μ))\n      (hf := MeasureTheory.measurePreserving_add_right μ a))", "  unfold translateL2\n  exact MeasureTheory.Lp.coeFn_compMeasurePreserving (g := (g : MeasureTheory.Lp F (2 : ENNReal) μ))\n      (hf := MeasureTheory.measurePreserving_add_right μ a)", 1)
patch_rellich_next("Analysis/FunctionalSpaces/Sobolev/Euclidean/Translation.lean", "      simpa [Function.comp, Pi.add_apply] using\n        (Measure.QuasiMeasurePreserving.ae_eq_comp\n          (MeasureTheory.measurePreserving_add_right μ a).quasiMeasurePreserving hf)", "      exact Measure.QuasiMeasurePreserving.ae_eq_comp\n          (MeasureTheory.measurePreserving_add_right μ a).quasiMeasurePreserving hf", 2)
patch_rellich_next("Analysis/FunctionalSpaces/Sobolev/Euclidean/Translation.lean", "    simpa [translateC1c, translate] using\n      (memLp_of_mem_C1c (μ := μ) (E := E) (translateC1c (E := E) a f).2).coeFn_toLp", "    exact (memLp_of_mem_C1c (μ := μ) (E := E) (translateC1c (E := E) a f).2).coeFn_toLp", 1)
patch_rellich_next("Analysis/FunctionalSpaces/Sobolev/Euclidean/L2Compactness/Smoothing.lean", "(s := K) (f := fun x : E => u x) hKm).2 hu", "(s := K) (f := fun x : E => u x) hKm.nullMeasurableSet).2 hu", 2)

# Third Rellich compatibility layer, pinned sources only.
p = pnt / "RellichKondrachov/Analysis/FunctionalSpaces/Sobolev/Euclidean/L2Compactness/Compactness.lean"
s = p.read_text()
old = "simpa using this.comp continuous_subtype_val"
new = "exact this.comp continuous_subtype_val"
assert s.count(old) == 1, (str(p), old)
p.write_text(s.replace(old, new))
p = pnt / "RellichKondrachov/Analysis/FunctionalSpaces/Sobolev/Euclidean/TranslationEstimateL2.lean"
s = p.read_text()
old = "simpa [Function.comp, Pi.add_apply] using\n          (Measure.QuasiMeasurePreserving.ae_eq_comp\n            (MeasureTheory.measurePreserving_add_right μ a).quasiMeasurePreserving hf)"
new = "exact Measure.QuasiMeasurePreserving.ae_eq_comp\n          (MeasureTheory.measurePreserving_add_right μ a).quasiMeasurePreserving hf"
assert s.count(old) == 1, (str(p), old)
p.write_text(s.replace(old, new))
p = pnt / "RellichKondrachov/Analysis/FunctionalSpaces/Sobolev/Euclidean/TranslationEstimateL2.lean"
s = p.read_text()
old = "simp_rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal\n      h2_ne0 h2_netop, ENNReal.toReal_ofNat] at *"
new = "rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal h2_ne0 h2_netop,\n      MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal h2_ne0 h2_netop]\n    norm_num only [ENNReal.toReal_ofNat]\n    all_goals try first | exact (memLp_grad_of_mem_C1c (μ := μ) (E := E) f.2).aestronglyMeasurable | exact ((f.2.1.continuous.comp (continuous_id.add continuous_const)).sub f.2.1.continuous).aestronglyMeasurable"
assert s.count(old) == 1, (str(p), old)
p.write_text(s.replace(old, new))
p = pnt / "RellichKondrachov/Analysis/FunctionalSpaces/Sobolev/Euclidean/L2Compactness/Approximation.lean"
s = p.read_text()
old = "local instance instIsProbabilityMeasure_kernelMeasure"
new = "private theorem instIsProbabilityMeasure_kernelMeasure"
assert s.count(old) == 1, (str(p), old)
p.write_text(s.replace(old, new))
p = pnt / "RellichKondrachov/Analysis/FunctionalSpaces/Sobolev/Euclidean/L2Compactness/Approximation.lean"
s = p.read_text()
old = "simpa [Function.comp] using (hmp.quasiMeasurePreserving.ae_eq_comp hF_ae)"
new = "exact hmp.quasiMeasurePreserving.ae_eq_comp hF_ae"
assert s.count(old) == 1, (str(p), old)
p.write_text(s.replace(old, new))
p = pnt / "RellichKondrachov/Analysis/FunctionalSpaces/Sobolev/Euclidean/L2Compactness/Approximation.lean"
s = p.read_text()
old = "simpa using hdiff.pow_const 2"
new = "filter_upwards [hdiff] with x hx\n      exact congrArg (fun r : ℝ => r ^ 2) hx"
assert s.count(old) == 1, (str(p), old)
p.write_text(s.replace(old, new))
p = pnt / "RellichKondrachov/Analysis/FunctionalSpaces/Sobolev/Euclidean/L2Compactness/Approximation.lean"
s = p.read_text()
old = "simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hadd.comp hneg"
new = "convert hadd.comp hneg using 1\n    funext t\n    simp [Function.comp_def, sub_eq_add_neg, add_comm]"
assert s.count(old) == 1, (str(p), old)
p.write_text(s.replace(old, new))
p = pnt / "RellichKondrachov/Analysis/FunctionalSpaces/Sobolev/Euclidean/L2Compactness/Approximation.lean"
s = p.read_text()
old = "simpa using hSF_ae.pow_const 2"
new = "filter_upwards [hSF_ae] with x hx\n      exact congrArg (fun r : ℝ => r ^ 2) hx"
assert s.count(old) == 1, (str(p), old)
p.write_text(s.replace(old, new))
p = pnt / "RellichKondrachov/Analysis/FunctionalSpaces/Sobolev/Euclidean/L2Compactness/Approximation.lean"
s = p.read_text()
old = "simpa [Function.comp] using this"
new = "exact this"
assert s.count(old) == 2, (str(p), old)
p.write_text(s.replace(old, new))
p = pnt / "RellichKondrachov/Analysis/FunctionalSpaces/Sobolev/Euclidean/L2Compactness/Approximation.lean"
s = p.read_text()
old = "simpa [Measure.map_fst_prod] using hf_mem.1"
new = "simpa [Measure.map_fst_prod] using hf_mem.aestronglyMeasurable"
assert s.count(old) == 1, (str(p), old)
p.write_text(s.replace(old, new))
p = pnt / "RellichKondrachov/Analysis/FunctionalSpaces/Sobolev/Euclidean/L2Compactness/Approximation.lean"
s = p.read_text()
old = "simpa [h] using (hsub'.pow 2)"
new = "exact hsub'.pow 2"
assert s.count(old) == 1, (str(p), old)
p.write_text(s.replace(old, new))

patch_rellich_next("Analysis/FunctionalSpaces/Sobolev/Euclidean/TranslationEstimateL2.lean", "        simpa [F] using (hpow.comp hbase).aemeasurable", "        exact (hpow.comp hbase).aemeasurable", 1)

patch_rellich_next("Analysis/FunctionalSpaces/Sobolev/Euclidean/L2Compactness/ArzelaAscoli.lean", "            simpa [sub_eq_add_neg, add_assoc] using hxy", "            rw [dist_sub_right]\n            exact hxy", 1)

# V42: explicit pointwise continuity, AE subtraction and definitional support.
patch_rellich_next("Analysis/FunctionalSpaces/Sobolev/Euclidean/TranslationEstimateH1.lean", "        simpa [sub_eq_add_neg] using htr.sub hfst", "        change Continuous ((fun v : V => translateL2 (μ := μ) (F := ℝ) a v.1) - (fun v : V => v.1))\n        exact htr.sub hfst", 1)
patch_rellich_next("Analysis/FunctionalSpaces/Sobolev/Euclidean/TranslationEstimateH1.lean", "      simpa using (continuous_norm.comp hsub)", "      change Continuous ((fun z : E →₂[μ] ℝ => ‖z‖) ∘ (fun v : V => translateL2 (μ := μ) (F := ℝ) a v.1 - v.1))\n      exact continuous_norm.comp hsub", 1)
patch_rellich_next("Analysis/FunctionalSpaces/Sobolev/Euclidean/TranslationEstimateH1.lean", "      simpa [mul_assoc] using (continuous_const.mul hnorm)", "      change Continuous ((fun _ : V => ‖a‖) * (fun v : V => ‖v.2‖))\n      exact continuous_const.mul hnorm", 1)
patch_rellich_next("Analysis/FunctionalSpaces/Sobolev/Euclidean/L2Compactness/Transfer.lean", "\n        simpa [Pi.sub_apply] using hsub.trans (hu.sub hv)\n", "\n        filter_upwards [hsub, hu, hv] with x hx hux hvx\n        change (F : E → ℝ) x = (Su : E → ℝ) x - (Sv : E → ℝ) x at hx\n        exact hx.trans (congrArg₂ (· - ·) hux hvx)\n", 1)
patch_rellich_next("Analysis/FunctionalSpaces/Sobolev/Euclidean/L2Compactness/Transfer.lean", "\n          simpa [Pi.sub_apply] using hsub.trans (hu.sub hv)\n", "\n          filter_upwards [hsub, hu, hv] with x hx hux hvx\n          change (F : E → ℝ) x = (Su : E → ℝ) x - (Sv : E → ℝ) x at hx\n          exact hx.trans (congrArg₂ (· - ·) hux hvx)\n", 1)
patch_rellich_next("Analysis/FunctionalSpaces/Sobolev/Euclidean/L2Compactness/Transfer.lean", "        simpa [s] using\n          (support_smoothFun_subset_add_tsupport (E := E) (K := K) (ψ := ψ) u)", "        change Function.support (smoothFun (E := E) (K := K) ψ u) ⊆ K + tsupport ψ\n        exact support_smoothFun_subset_add_tsupport (E := E) (K := K) (ψ := ψ) u", 1)
patch_rellich_next("Analysis/FunctionalSpaces/Sobolev/Euclidean/L2Compactness/Transfer.lean", "        simpa [s] using\n          (support_smoothFun_subset_add_tsupport (E := E) (K := K) (ψ := ψ) v)", "        change Function.support (smoothFun (E := E) (K := K) ψ v) ⊆ K + tsupport ψ\n        exact support_smoothFun_subset_add_tsupport (E := E) (K := K) (ψ := ψ) v", 1)

# V43: use the same local operator-norm notation as le_opNorm.
patch_rellich_next("Analysis/FunctionalSpaces/Sobolev/Euclidean/Rellich.lean", "  let C : ℝ :=\n    (h1ToL2 (μ := (volume : Measure E)) (E := E)).opNorm", "  let C : ℝ :=\n    ‖h1ToL2 (μ := (volume : Measure E)) (E := E)‖", 1)

# V44: explicit Fin 3 projection and null-measurable indicator on pinned sources.
p = pnt / "OAI/NumberTheory/DirichletL/Eisenstein/CuspHeight.lean"
s = p.read_text()
old = "(contDiff_apply ℝ ℝ 2)"
new = "(contDiff_apply ℝ (fun _ : Fin 3 => ℝ) (2 : Fin 3))"
assert s.count(old) == 1, (str(p), old, s.count(old))
p.write_text(s.replace(old, new))
p = pnt / "OAI/NumberTheory/DirichletL/Eisenstein/CompactEnergyFamilies.lean"
s = p.read_text()
old = "((Lp.memLp f).indicator hK)"
new = "((Lp.memLp f).indicator hK.nullMeasurableSet)"
assert s.count(old) == 2, (str(p), old, s.count(old))
p.write_text(s.replace(old, new))

# V45: explicit dependent families in SeedHeight.
p = pnt / "OAI/NumberTheory/DirichletL/Eisenstein/SeedHeight.lean"
s = p.read_text()
old = "contDiff_apply ℝ ℝ 2"
new = "contDiff_apply ℝ (fun _ : Fin 3 => ℝ) (2 : Fin 3)"
assert s.count(old) == 1
s = s.replace(old, new)
old = "contDiff_apply ℝ ℂ j"
new = "contDiff_apply ℝ (fun _ : Fin 2 => ℂ) j"
assert s.count(old) == 1
s = s.replace(old, new)
p.write_text(s)

# V47: explicit projections after namespace migration.
p = pnt / "OAI/NumberTheory/DirichletL/Reciprocity/KubotaCharacter.lean"
s = p.read_text()
old = "  exact ⟨hcompact.measurable,\n    ((Measure.absolutelyContinuous_of_le_smul (cuspStrip_restrict_le_compact a b ha)).map\n      (measurable_integralOrbitProjection _)).trans hcompact.absolutelyContinuous⟩"
new = "  exact ⟨MeasureTheory.QuasiMeasurePreserving.measurable hcompact,\n    ((Measure.absolutelyContinuous_of_le_smul (cuspStrip_restrict_le_compact a b ha)).map\n      (measurable_integralOrbitProjection _)).trans\n      (MeasureTheory.QuasiMeasurePreserving.absolutelyContinuous hcompact)⟩"
assert s.count(old) == 1, (str(p), old, s.count(old))
p.write_text(s.replace(old, new))

# V48: explicit AE composition after namespace migration.
p = pnt / "OAI/NumberTheory/DirichletL/Eisenstein/ResidualFourierBounds.lean"
s = p.read_text()
old = "  have he := (kernelCuspHeight_quasiMeasurePreserving a b ha).ae_eq_comp"
new = "  have he := MeasureTheory.QuasiMeasurePreserving.ae_eq_comp\n    (kernelCuspHeight_quasiMeasurePreserving a b ha)"
assert s.count(old) == 2, (str(p), old, s.count(old))
p.write_text(s.replace(old, new))

# V49: apply AE composition explicitly to the quotient projection.
p = pnt / "OAI/NumberTheory/DirichletL/Eisenstein/ResidualFourierExpansion.lean"
s = p.read_text()
old = " := kernelProjection_quasiMeasurePreserving.ae_eq_comp"
new = " := MeasureTheory.QuasiMeasurePreserving.ae_eq_comp\n    kernelProjection_quasiMeasurePreserving"
assert s.count(old) == 2, (str(p), old, s.count(old))
p.write_text(s.replace(old, new))

# V50: qualify the moved projections and AE composition in the next cusp modules.
p = pnt / "OAI/NumberTheory/DirichletL/Eisenstein/ArbitraryCuspPullback.lean"
s = p.read_text()
old = """    ⟨hcompact.measurable,((Measure.absolutelyContinuous_of_le_smul
      (arbitraryCusp_image_restrict_le M a b ha)).map
        (measurable_integralOrbitProjection _)).trans hcompact.absolutelyContinuous⟩
  exact himage.comp (arbitraryCusp_smul_measurePreserving M a b).quasiMeasurePreserving"""
new = """    ⟨MeasureTheory.QuasiMeasurePreserving.measurable hcompact,
      ((Measure.absolutelyContinuous_of_le_smul (arbitraryCusp_image_restrict_le M a b ha)).map
        (measurable_integralOrbitProjection _)).trans
        (MeasureTheory.QuasiMeasurePreserving.absolutelyContinuous hcompact)⟩
  exact MeasureTheory.QuasiMeasurePreserving.comp himage
    (arbitraryCusp_smul_measurePreserving M a b).quasiMeasurePreserving"""
assert s.count(old) == 1, (str(p), old, s.count(old))
s = s.replace(old, new)
old = "  have he := (arbitraryCusp_quasiMeasurePreserving M a b ha).ae_eq_comp"
new = "  have he := MeasureTheory.QuasiMeasurePreserving.ae_eq_comp\n    (arbitraryCusp_quasiMeasurePreserving M a b ha)"
assert s.count(old) == 2, (str(p), old, s.count(old))
p.write_text(s.replace(old, new))

p = pnt / "OAI/NumberTheory/DirichletL/Eisenstein/PrimePowerGaussSums.lean"
s = p.read_text()
old = ":=(kernelCuspHeight_quasiMeasurePreserving a b ha).ae_eq_comp"
new = " := MeasureTheory.QuasiMeasurePreserving.ae_eq_comp\n    (kernelCuspHeight_quasiMeasurePreserving a b ha)"
assert s.count(old) == 4, (str(p), old, s.count(old))
p.write_text(s.replace(old, new))

# V51: explicit positive divisor and finite coordinate family.
p = pnt / "OAI/NumberTheory/DirichletL/Eisenstein/ConjugateCuspProfiles.lean"
s = p.read_text()
old = "(continuousAt_id.div_const 2).rpow_const (Or.inl (by positivity))"
new = "(continuousAt_id.div_const 2).rpow_const (Or.inl (ne_of_gt (half_pos hx)))"
assert s.count(old) == 2, (str(p), old, s.count(old))
s = s.replace(old, new)
old = "  (contDiff_apply ℝ ℝ 2).prodMk (spatialHorizontal_contDiff.of_le (by simp))"
new = """  (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) (2 : Fin 3)).prodMk
    (spatialHorizontal_contDiff.of_le (by simp))"""
assert s.count(old) == 1, (str(p), old, s.count(old))
p.write_text(s.replace(old, new))

# V52: make the cover map's AE composition explicit.
p = pnt / "OAI/NumberTheory/DirichletL/Eisenstein/CorrespondencePullback.lean"
s = p.read_text()
old = """    ((integralCoverMap_quasiMeasurePreserving hJK
      globalKubotaKernel_le_levelThree).ae_eq_comp hrep)"""
new = """    (MeasureTheory.QuasiMeasurePreserving.ae_eq_comp
      (integralCoverMap_quasiMeasurePreserving hJK globalKubotaKernel_le_levelThree) hrep)"""
assert s.count(old) == 1, (str(p), old, s.count(old))
p.write_text(s.replace(old, new))

# V53: Apply AE composition to the same integral cover map explicitly.
p = pnt / "OAI/NumberTheory/DirichletL/Eisenstein/CubeEigenrelation.lean"
s = p.read_text()
old = "    ((integralCoverMap_quasiMeasurePreserving hJK globalKubotaKernel_le_levelThree).ae_eq_comp hrep)"
new = "    (MeasureTheory.QuasiMeasurePreserving.ae_eq_comp\n      (integralCoverMap_quasiMeasurePreserving hJK globalKubotaKernel_le_levelThree) hrep)"
assert s.count(old) == 1, (str(p), old, s.count(old))
p.write_text(s.replace(old, new))

# V54: Pass the quotient projection's quasi-measure-preserving proof explicitly.
p = pnt / "OAI/NumberTheory/DirichletL/Eisenstein/PrimeRecurrence.lean"
s = p.read_text()
old = "    have hh:=(integralProjection_quasiMeasurePreserving H hH).ae_eq_comp he"
new = "    have hh := MeasureTheory.QuasiMeasurePreserving.ae_eq_comp\n      (integralProjection_quasiMeasurePreserving H hH) he"
assert s.count(old) == 1, (str(p), old, s.count(old))
p.write_text(s.replace(old, new))

# V55: Spell out the singleton set in the active-model ideal span.
p = pnt / "OAI/NumberTheory/DirichletL/GaussSum/ActiveReindexing.lean"
s = p.read_text()
old = "    Ideal.span {freePrimaryPrime (data q m hm rows R F hF hrows v J).movingIdeal (freeConductor q)\n      (activeModelPrimeEquiv q hq m hm rows R F hR hF hrows v e J P).val}="
new = "    Ideal.span (Set.singleton (freePrimaryPrime (data q m hm rows R F hF hrows v J).movingIdeal\n      (freeConductor q) (activeModelPrimeEquiv q hq m hm rows R F hR hF hrows v e J P).val)) ="
assert s.count(old) == 1, (str(p), old, s.count(old))
p.write_text(s.replace(old, new))

# V56: Use the singleton notation's constructor and compose the two span equalities.
p = pnt / "OAI/NumberTheory/DirichletL/GaussSum/ActiveReindexing.lean"
s = p.read_text()
old = "    Ideal.span (Set.singleton (freePrimaryPrime (data q m hm rows R F hF hrows v J).movingIdeal\n      (freeConductor q) (activeModelPrimeEquiv q hq m hm rows R F hR hF hrows v e J P).val)) =\n      Sum.elim Subtype.val Subtype.val P := by\n  rw [freePrimaryPrime_span _ _ (data q m hm rows R F hF hrows v J).movingSupported]\n  exact activeModelPrimeEquiv_prime_val q hq m hm rows R F hR hF hrows v e J P"
new = "    Ideal.span (Singleton.singleton\n      (freePrimaryPrime (data q m hm rows R F hF hrows v J).movingIdeal (freeConductor q)\n        (activeModelPrimeEquiv q hq m hm rows R F hR hF hrows v e J P).val)) =\n      Sum.elim Subtype.val Subtype.val P := by\n  exact (freePrimaryPrime_span _ _ (data q m hm rows R F hF hrows v J).movingSupported\n    (activeModelPrimeEquiv q hq m hm rows R F hR hF hrows v e J P).val).trans\n      (activeModelPrimeEquiv_prime_val q hq m hm rows R F hR hF hrows v e J P)"
assert s.count(old) == 1, (str(p), old, s.count(old))
p.write_text(s.replace(old, new))

# V57: Use the singleton constructor in the multiline maximality types.
p = pnt / "OAI/NumberTheory/DirichletL/RowCompletion/ReflectedFibers.lean"
s = p.read_text()
old = "(Ideal.span {freePrimaryPrime (data q m hm rows R F hF hrows v J).movingIdeal\n        (CanonicalCoefficientClass.fixedBaseConductor q*Ideal.span {(72:Eis)}) P.val}:Ideal Eis).IsMaximal:="
new = "(Ideal.span (Singleton.singleton (freePrimaryPrime (data q m hm rows R F hF hrows v J).movingIdeal\n        (CanonicalCoefficientClass.fixedBaseConductor q*Ideal.span {(72:Eis)}) P.val)) : Ideal Eis).IsMaximal :="
assert s.count(old) == 2, (str(p), old, s.count(old))
s = s.replace(old, new)
old = "(Ideal.span {freePrimaryPrime D.movingIdeal\n        (CanonicalCoefficientClass.fixedBaseConductor q*Ideal.span {(72:Eis)}) P}:Ideal Eis).IsMaximal:="
new = "(Ideal.span (Singleton.singleton (freePrimaryPrime D.movingIdeal\n        (CanonicalCoefficientClass.fixedBaseConductor q*Ideal.span {(72:Eis)}) P)) : Ideal Eis).IsMaximal :="
assert s.count(old) == 1, (str(p), old, s.count(old))
s = s.replace(old, new)
old = "(Ideal.span {freePrimaryPrime D.movingIdeal\n        (CanonicalCoefficientClass.fixedBaseConductor q*Ideal.span {(72:Eis)}) P.val}:Ideal Eis).IsMaximal:="
new = "(Ideal.span (Singleton.singleton (freePrimaryPrime D.movingIdeal\n        (CanonicalCoefficientClass.fixedBaseConductor q*Ideal.span {(72:Eis)}) P.val)) : Ideal Eis).IsMaximal :="
assert s.count(old) == 1, (str(p), old, s.count(old))
p.write_text(s.replace(old, new))

# V58: BranchDecoding singleton compatibility.
p = pnt / "OAI/NumberTheory/DirichletL/RowCompletion/BranchDecoding.lean"
s = p.read_text()
old = "(Ideal.span {freePrimaryPrime (data q m hm rows R F hF hrows v J).movingIdeal\n        (CanonicalCoefficientClass.fixedBaseConductor q*Ideal.span {(72:Eis)}) P.val}:Ideal Eis).IsMaximal:="
new = "(Ideal.span (Singleton.singleton (freePrimaryPrime (data q m hm rows R F hF hrows v J).movingIdeal\n        (CanonicalCoefficientClass.fixedBaseConductor q*Ideal.span {(72:Eis)}) P.val)) : Ideal Eis).IsMaximal :="
assert s.count(old) == 1, (str(p), old, s.count(old))
p.write_text(s.replace(old, new))

# V59: port four blocked modules.
p = pnt / "OAI/NumberTheory/DirichletL/Moments/FirstSectors.lean"
s = p.read_text()
old = "    congr 1\n    ext q\n    simp only [pairSector,Finset.mem_filter,Prod.mk.injEq]\n  · exact (Finset.sum_product"
new = "    congr 1\n  · exact (Finset.sum_product"
assert s.count(old) == 1, (str(p), old, s.count(old))
p.write_text(s.replace(old, new))

p = pnt / "OAI/NumberTheory/DirichletL/Descent/ActualSecondEnergy.lean"
s = p.read_text()
old = "Ideal.span {jLabel p x.cube.support\n      (fun i => x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit}"
new = "Ideal.span (Singleton.singleton (jLabel p x.cube.support\n      (fun i => x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit))"
assert s.count(old) == 1, (str(p), old, s.count(old))
s = s.replace(old, new)
old = "Ideal.span {b0Label p x.cube.support\n      (fun i => x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit}"
new = "Ideal.span (Singleton.singleton (b0Label p x.cube.support\n      (fun i => x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit))"
assert s.count(old) == 1, (str(p), old, s.count(old))
p.write_text(s.replace(old, new))

p = pnt / "OAI/NumberTheory/DirichletL/Reflection/SectorData.lean"
s = p.read_text()
old = "hxy (ULift.ext x y h)"
new = "hxy (ULift.ext h)"
assert s.count(old) == 1, (str(p), old, s.count(old))
p.write_text(s.replace(old, new))

p = pnt / "OAI/NumberTheory/DirichletL/PrimeRows/FirstWGrowth.lean"
s = p.read_text()
old = "  have hC : 0≤C := by dsimp [C,L,N];positivity"
new = "  have hC : 0 ≤ C := by\n    dsimp only [C]\n    have hL : 0 ≤ L := by dsimp [L]; positivity\n    have hN : 0 ≤ N := by dsimp [N]; positivity\n    have hCh' : 0 ≤ Ch := by linarith\n    exact mul_nonneg (mul_nonneg (mul_nonneg hL hCn.le) (mul_nonneg hCh' hN)) hprod"
assert s.count(old) == 1, (str(p), old, s.count(old))
p.write_text(s.replace(old, new))

# V60: compatibility for ZGrowth FirstJoint CommonAllocationSum and SecondCanonicalChild.
p = pnt / "OAI/NumberTheory/DirichletL/PrimeRows/ZGrowth.lean"
s = p.read_text()
old = "  refine ⟨L*(Ch*N)*(∏P:T,A P),by dsimp [N];positivity,?_⟩"
new = "  have hN : 0 ≤ N := by dsimp [N]; positivity\n  have hCh' : 0 ≤ Ch := by linarith\n  refine ⟨L*(Ch*N)*(∏P:T,A P), mul_nonneg (mul_nonneg hL (mul_nonneg hCh' hN)) hprod, ?_⟩"
assert s.count(old) == 1, (str(p), old, s.count(old))
p.write_text(s.replace(old, new))

p = pnt / "OAI/NumberTheory/DirichletL/PrimeRows/FirstJoint.lean"
s = p.read_text()
old = "  refine ⟨L*L*Cn*(Ch*N)*(∏P:T,A P),by dsimp [N];positivity,?_⟩"
new = "  have hN : 0 ≤ N := by dsimp [N]; positivity\n  have hCh' : 0 ≤ Ch := by linarith\n  refine ⟨L*L*Cn*(Ch*N)*(∏P:T,A P), ?_, ?_⟩\n  · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hL hL) hCn.le)\n      (mul_nonneg hCh' hN)) hprod"
assert s.count(old) == 1, (str(p), old, s.count(old))
p.write_text(s.replace(old, new))

p = pnt / "OAI/NumberTheory/DirichletL/Moments/CommonAllocationSum.lean"
s = p.read_text()
old = "  congr 1\n  ext v\n  simp only [sourceFiber,Finset.mem_filter,funext_iff]"
new = "  congr 1"
assert s.count(old) == 1, (str(p), old, s.count(old))
p.write_text(s.replace(old, new))

p = pnt / "OAI/NumberTheory/DirichletL/Descent/SecondCanonicalChild.lean"
s = p.read_text()
old = "Ideal.span {b0Label p x.cube.support\n      (fun i => x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit}"
new = "Ideal.span (Singleton.singleton (b0Label p x.cube.support\n      (fun i => x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit))"
assert s.count(old) == 1, (str(p), old, s.count(old))
s = s.replace(old, new)
old = "Ideal.span {jLabel p x.cube.support\n      (fun i => x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit}"
new = "Ideal.span (Singleton.singleton (jLabel p x.cube.support\n      (fun i => x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit))"
assert s.count(old) == 1, (str(p), old, s.count(old))
p.write_text(s.replace(old, new))

# V61: compatibility for row growth and multiline singleton terms.
p = pnt / "OAI/NumberTheory/DirichletL/PrimeRows/XGrowth.lean"
s = p.read_text()
old = "  refine ⟨L*B*(Ch*N)*(∏P:T,A P),by dsimp [N];positivity,?_⟩"
new = "  have hN : 0 ≤ N := by dsimp [N]; positivity\n  have hCh' : 0 ≤ Ch := by linarith\n  refine ⟨L*B*(Ch*N)*(∏P:T,A P), ?_, ?_⟩\n  · exact mul_nonneg (mul_nonneg (mul_nonneg hL hB) (mul_nonneg hCh' hN)) hprod"
assert s.count(old) == 1, (str(p), old, s.count(old))
p.write_text(s.replace(old, new))

p = pnt / "OAI/NumberTheory/DirichletL/PrimeRows/BufferedGrowth.lean"
s = p.read_text()
old = "  refine ⟨L*R*Cn*(Ch*N)*(∏P:T,A P),by dsimp [N];positivity,?_⟩"
new = "  have hN : 0 ≤ N := by dsimp [N]; positivity\n  have hCh' : 0 ≤ Ch := by linarith\n  refine ⟨L*R*Cn*(Ch*N)*(∏P:T,A P), ?_, ?_⟩\n  · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hL hR) hCn.le)\n      (mul_nonneg hCh' hN)) hprod"
assert s.count(old) == 1, (str(p), old, s.count(old))
p.write_text(s.replace(old, new))

p = pnt / "OAI/NumberTheory/DirichletL/PrimeRows/BufferedHeightGrowth.lean"
s = p.read_text()
old = "  refine ⟨L*R*Cn*(Ch*N)*(∏P:T,A P),by dsimp [N];positivity,?_⟩"
new = "  have hN : 0 ≤ N := by dsimp [N]; positivity\n  have hCh' : 0 ≤ Ch := by linarith\n  refine ⟨L*R*Cn*(Ch*N)*(∏P:T,A P), ?_, ?_⟩\n  · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hL hR) hCn.le)\n      (mul_nonneg hCh' hN)) hprod"
assert s.count(old) == 1, (str(p), old, s.count(old))
p.write_text(s.replace(old, new))

p = pnt / "OAI/NumberTheory/DirichletL/Descent/SecondSquarefree.lean"
s = p.read_text()
old = "Ideal.span {jLabel p x.cube.support\n    (fun i => x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit}"
new = "Ideal.span (Singleton.singleton (jLabel p x.cube.support\n    (fun i => x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit))"
assert s.count(old) == 1, (str(p), old, s.count(old))
p.write_text(s.replace(old, new))

p = pnt / "OAI/NumberTheory/DirichletL/Moments/AmplificationSourceDomain.lean"
s = p.read_text()
old = "Ideal.span {primeRemainder p hp (primaryGenerator I)\n    (supported_primaryGenerator_ne_zero I hI)}"
new = "Ideal.span (Singleton.singleton (primeRemainder p hp (primaryGenerator I)\n    (supported_primaryGenerator_ne_zero I hI)))"
assert s.count(old) == 1, (str(p), old, s.count(old))
p.write_text(s.replace(old, new))

# V62: SecondSquarefree hcspan singleton compatibility.
p = pnt / "OAI/NumberTheory/DirichletL/Descent/SecondSquarefree.lean"
s = p.read_text()
old = "Ideal.span {(∏ i ∈ x.firstCommon,p i)*jLabel p x.cube.support\n      (fun i => x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit}"
new = "Ideal.span (Singleton.singleton\n      ((∏ i ∈ x.firstCommon,p i)*jLabel p x.cube.support\n        (fun i => x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit))"
assert s.count(old) == 1, (str(p), old, s.count(old))
p.write_text(s.replace(old, new))

# V63: FirstMixedRightTransport and SecondPuncture singleton compatibility.
p = pnt / "OAI/NumberTheory/DirichletL/Moments/FirstMixedRightTransport.lean"
s = p.read_text()
old = "Ideal.span {primeSubsetGenerator (fun P : CommonIndex D C=>P.val)\n      (swapSubset C D E)*activeConductor D C}"
new = "Ideal.span (Singleton.singleton (primeSubsetGenerator (fun P : CommonIndex D C=>P.val)\n      (swapSubset C D E)*activeConductor D C))"
assert s.count(old) == 1, (str(p), old, s.count(old))
s = s.replace(old, new)
old = "Ideal.span {primeSubsetGenerator (fun P : CommonIndex D C=>P.val)\n        (swapSubset C D E)*activeConductor D C}"
new = "Ideal.span (Singleton.singleton (primeSubsetGenerator (fun P : CommonIndex D C=>P.val)\n        (swapSubset C D E)*activeConductor D C))"
assert s.count(old) == 1, (str(p), old, s.count(old))
p.write_text(s.replace(old, new))

p = pnt / "OAI/NumberTheory/DirichletL/Descent/SecondPuncture.lean"
s = p.read_text()
old = "Ideal.span {b0Label p x.cube.support\n    (fun i => x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit}"
new = "Ideal.span (Singleton.singleton (b0Label p x.cube.support\n    (fun i => x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit))"
assert s.count(old) == 1, (str(p), old, s.count(old))
s = s.replace(old, new)
old = "Ideal.span {b0Label p x.cube.support (fun i => x.cube.leftExponent i+x.cube.rightExponent i)\n        x.cube.leftBit x.cube.rightBit}"
new = "Ideal.span (Singleton.singleton (b0Label p x.cube.support (fun i => x.cube.leftExponent i+x.cube.rightExponent i)\n        x.cube.leftBit x.cube.rightBit))"
assert s.count(old) == 1, (str(p), old, s.count(old))
p.write_text(s.replace(old, new))

# V64: FirstRightAdmission and SecondTripleBounds singleton compatibility.
p = pnt / "OAI/NumberTheory/DirichletL/Energy/FirstRightAdmission.lean"
s = p.read_text()
old = "Ideal.span {primeSubsetGenerator (fun P : CommonIndex D C => P.val)\n          (swapSubset C D E)*activeConductor D C} ∧\n      Ready (child s D R B F.right t)"
new = "Ideal.span (Singleton.singleton (primeSubsetGenerator (fun P : CommonIndex D C => P.val)\n          (swapSubset C D E)*activeConductor D C)) ∧\n      Ready (child s D R B F.right t)"
assert s.count(old) == 1, (str(p), old, s.count(old))
s = s.replace(old, new)
old = "Ideal.span {primeSubsetGenerator (fun P : CommonIndex D C => P.val)\n          (swapSubset C D E)*activeConductor D C} ∧\n      (((∀ I : Ideal O, coefficient d Re innerL I = 0)"
new = "Ideal.span (Singleton.singleton (primeSubsetGenerator (fun P : CommonIndex D C => P.val)\n          (swapSubset C D E)*activeConductor D C)) ∧\n      (((∀ I : Ideal O, coefficient d Re innerL I = 0)"
assert s.count(old) == 1, (str(p), old, s.count(old))
p.write_text(s.replace(old, new))

p = pnt / "OAI/NumberTheory/DirichletL/Descent/SecondTripleBounds.lean"
s = p.read_text()
old = "Ideal.span {b0Label p x.cube.support\n    (fun i => x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit}"
new = "Ideal.span (Singleton.singleton (b0Label p x.cube.support\n    (fun i => x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit))"
assert s.count(old) == 1, (str(p), old, s.count(old))
p.write_text(s.replace(old, new))

# V65: SecondAdmissible and SecondCellParameters singleton and product compatibility.
p = pnt / "OAI/NumberTheory/DirichletL/Descent/SecondAdmissible.lean"
s = p.read_text()
old = "Ideal.span {b0Label p x.cube.support\n      (fun i => x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit}))*"
new = "Ideal.span (Singleton.singleton (b0Label p x.cube.support\n      (fun i => x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit))))*"
assert s.count(old) == 1, (str(p), old, s.count(old))
s = s.replace(old, new)
old = "Ideal.span {b0Label p x.cube.support\n      (fun i => x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit}) ="
new = "Ideal.span (Singleton.singleton (b0Label p x.cube.support\n      (fun i => x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit))) ="
assert s.count(old) == 1, (str(p), old, s.count(old))
p.write_text(s.replace(old, new))

p = pnt / "OAI/NumberTheory/DirichletL/Descent/SecondCellParameters.lean"
s = p.read_text()
old = "Ideal.span {jLabel p x.cube.support\n      (fun i=>x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit}"
new = "Ideal.span (Singleton.singleton (jLabel p x.cube.support\n      (fun i=>x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit))"
assert s.count(old) == 1, (str(p), old, s.count(old))
s = s.replace(old, new)
old = "      have hc0 := (primeProductNorm_pos p hp x.firstCommon).le\n      have hv0 := (primeProductNorm_pos p hp x.second.overlap).le\n      have hs0 := (dyadScale_pos (d 1)).le\n      gcongr"
new = "      have hPrefix :\n          0 ≤ ‖eisEmbedding (jLabel p x.cube.support\n            (fun i => x.cube.leftExponent i + x.cube.rightExponent i)\n            x.cube.leftBit x.cube.rightBit)‖^2 * primeProductNorm p x.firstCommon :=\n        mul_nonneg (sq_nonneg _) (primeProductNorm_pos p hp x.firstCommon).le\n      have hScale : 0 ≤ 2 * scales d 1 :=\n        mul_nonneg (by norm_num) (dyadScale_pos (d 1)).le\n      exact mul_le_mul (mul_le_mul_of_nonneg_left he hPrefix) hv\n        (primeProductNorm_pos p hp x.second.overlap).le (mul_nonneg hPrefix hScale)"
assert s.count(old) == 1, (str(p), old, s.count(old))
p.write_text(s.replace(old, new))

# V66: SecondSharpPuncture singleton compatibility.
p = pnt / "OAI/NumberTheory/DirichletL/Descent/SecondSharpPuncture.lean"
s = p.read_text()
old = "Ideal.span {b0Label p x.cube.support (fun i => x.cube.leftExponent i+x.cube.rightExponent i)\n        x.cube.leftBit x.cube.rightBit}"
new = "Ideal.span (Singleton.singleton (b0Label p x.cube.support (fun i => x.cube.leftExponent i+x.cube.rightExponent i)\n        x.cube.leftBit x.cube.rightBit))"
assert s.count(old) == 1, (str(p), old, s.count(old))
s = s.replace(old, new)
old = "Ideal.span {b0Label p x.cube.support\n    (fun i => x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit}"
new = "Ideal.span (Singleton.singleton (b0Label p x.cube.support\n    (fun i => x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit))"
assert s.count(old) == 1, (str(p), old, s.count(old))
p.write_text(s.replace(old, new))

# V67: CanonicalChildSupport singleton compatibility.
p = pnt / "OAI/NumberTheory/DirichletL/Descent/CanonicalChildSupport.lean"
s = p.read_text()
old = "Ideal.span {jLabel p x.cube.support\n    (fun i=>x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit}"
new = "Ideal.span (Singleton.singleton (jLabel p x.cube.support\n    (fun i=>x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit))"
assert s.count(old) == 1, (str(p), old, s.count(old))
p.write_text(s.replace(old, new))

# V68: InverseMarkedReferenceFiberEnergy explicit nonnegativity.
p = pnt / "OAI/NumberTheory/DirichletL/Dictionary/InverseMarkedReferenceFiberEnergy.lean"
s = p.read_text()
old = "  refine ⟨Ctotal,max (U₀ false) (U₀ true),by dsimp [Ctotal];positivity,\n    lt_max_of_lt_left (hU₀ false),?_⟩"
new = "  have hcard : 0 ≤ (Tbad.card : ℝ) := Nat.cast_nonneg _\n  have hCtotal : 0 < Ctotal := by\n    dsimp only [Ctotal]\n    exact mul_pos (pow_pos (add_pos_of_nonneg_of_pos hcard zero_lt_one) 2) hCsum\n  refine ⟨Ctotal,max (U₀ false) (U₀ true),hCtotal,\n    lt_max_of_lt_left (hU₀ false),?_⟩"
assert s.count(old) == 1, (str(p), old, s.count(old))
s = s.replace(old, new)
old = "      dsimp [Ctotal]\n      gcongr\n      nlinarith [show 0≤(Tbad.card:ℝ) by positivity]"
new = "      dsimp only [Ctotal]\n      have hcard_sq : (Tbad.card : ℝ)^2 ≤ ((Tbad.card : ℝ)+1)^2 :=\n        pow_le_pow_left₀ hcard (le_add_of_nonneg_right zero_le_one) 2\n      have hU_pow : 0 ≤ U^(1+εm) := Real.rpow_nonneg (by linarith [hUone]) _\n      exact mul_le_mul_of_nonneg_right\n        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard_sq hCsum.le) hU_pow)\n        (sq_nonneg _)"
assert s.count(old) == 1, (str(p), old, s.count(old))
p.write_text(s.replace(old, new))
