import Mathlib
import RFH123S.PrimeErrorEnvelope
/-! Pole-free contour shift, using Mathlib's Cauchy-Goursat theorem.
Limit argument adapted from PrimeNumberTheoremAnd/PerronFormula.lean
at pin 127b50e33f6033e2147921167a117af96d9ba4ea. -/
open Complex Filter MeasureTheory Set Topology
open scoped Interval
namespace RFH123S

theorem poleFree_vertical_shift {a b : ℝ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f ([[a,b]] ×ℂ Set.univ))
    (hbot : Tendsto (fun y : ℝ ↦ ∫ x : ℝ in a..b, f (x + y * I)) atBot (𝓝 0))
    (htop : Tendsto (fun y : ℝ ↦ ∫ x : ℝ in a..b, f (x + y * I)) atTop (𝓝 0))
    (ha : Integrable (fun y : ℝ ↦ f (a + y * I)))
    (hb : Integrable (fun y : ℝ ↦ f (b + y * I))) :
    (∫ y : ℝ, f (a + y * I)) = ∫ y : ℝ, f (b + y * I) := by
  let R : ℝ → ℂ := fun T ↦
    (∫ x : ℝ in a..b, f (x + (-T : ℝ) * I)) -
    (∫ x : ℝ in a..b, f (x + T * I)) +
    I • (∫ y : ℝ in -T..T, f (b + y * I)) -
    I • (∫ y : ℝ in -T..T, f (a + y * I))
  have hz : ∀ T : ℝ, R T = 0 := by
    intro T
    have H := integral_boundary_rect_eq_zero_of_differentiableOn f
      ((a : ℂ) - I * T) ((b : ℂ) + I * T) (hf.mono (by
        intro z hz
        exact ⟨by simpa using hz.1, trivial⟩))
    simpa [R, sub_re, add_re, mul_re, I_re, I_im, sub_im, add_im,
      mul_im, ofReal_re, ofReal_im] using H
  have hlim : Tendsto R atTop
      (𝓝 (I • (∫ y : ℝ, f (b + y * I)) - I • (∫ y : ℝ, f (a + y * I)))) := by
    unfold R
    rw [← zero_add (I • (∫ y : ℝ, f (b + y * I))), ← sub_self (0 : ℂ)]
    exact (((hbot.comp tendsto_neg_atTop_atBot).sub htop).add
      ((intervalIntegral_tendsto_integral hb tendsto_neg_atTop_atBot tendsto_id).const_smul I)).sub
      ((intervalIntegral_tendsto_integral ha tendsto_neg_atTop_atBot tendsto_id).const_smul I)
  have hconst : Tendsto R atTop (𝓝 (0 : ℂ)) := by
    rw [show R = fun _ ↦ (0:ℂ) from funext hz]
    exact tendsto_const_nhds
  have heq := tendsto_nhds_unique hlim hconst
  have hh : I * (∫ y : ℝ, f (b + y * I)) = I * (∫ y : ℝ, f (a + y * I)) :=
    sub_eq_zero.mp (by simpa [smul_eq_mul] using heq)
  exact (mul_left_cancel₀ I_ne_zero hh).symm

private theorem horizontalIntegral_tendsto_zero {a b C : ℝ} {f : ℂ → ℂ}
    {l : Filter ℝ} (hl : Tendsto (fun t : ℝ ↦ |t|) l atTop)
    (hbound : ∀ t : ℝ, 1 ≤ |t| → ∀ x ∈ Ι a b,
      ‖f (x + t * I)‖ ≤ C * heightEnvelope t) :
    Tendsto (fun t : ℝ ↦ ∫ x : ℝ in a..b, f (x + t * I)) l (𝓝 0) := by
  have hbase : Tendsto (fun t : ℝ ↦ 1 + |t|) l atTop :=
    tendsto_atTop_add_const_left l 1 hl
  have hpow := (_root_.tendsto_rpow_neg_atTop (by norm_num : 0 < (3/2:ℝ))).comp hbase
  have hlim : Tendsto (fun t : ℝ ↦ C * heightEnvelope t * |b - a|) l (𝓝 0) := by
    simpa [heightEnvelope, Function.comp_def] using (hpow.const_mul C).mul_const |b - a|
  refine squeeze_zero_norm' ?_ hlim
  have hlarge : ∀ᶠ t in l, 1 ≤ |t| := hl.eventually (eventually_ge_atTop (1:ℝ))
  filter_upwards [hlarge] with t ht
  exact intervalIntegral.norm_integral_le_of_norm_le_const (hbound t ht)

/-- Uniform decay of the horizontal integrand suffices for both contour limits. -/
theorem poleFree_vertical_shift_of_height_bound {a b C : ℝ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f ([[a,b]] ×ℂ Set.univ))
    (hbound : ∀ t : ℝ, 1 ≤ |t| → ∀ x ∈ Ι a b,
      ‖f (x + t * I)‖ ≤ C * heightEnvelope t)
    (ha : Integrable (fun y : ℝ ↦ f (a + y * I)))
    (hb : Integrable (fun y : ℝ ↦ f (b + y * I))) :
    (∫ y : ℝ, f (a + y * I)) = ∫ y : ℝ, f (b + y * I) :=
  poleFree_vertical_shift hf
    (horizontalIntegral_tendsto_zero tendsto_abs_atBot_atTop hbound)
    (horizontalIntegral_tendsto_zero tendsto_abs_atTop_atTop hbound) ha hb

/-- Shift the actual centered kernel after multiplication by the inverse
Laplace exponential. Vertical integrability is supplied for the kernel itself. -/
theorem centeredKernel_exp_vertical_shift (g : ℂ → ℂ) (a b v D : ℝ)
    (hab : a ≤ b) (hv : 0 ≤ v) (hD : 0 ≤ D)
    (hA : AnalyticOnNhd ℂ (centeredKernel g) {s : ℂ | s.re ∈ Icc a b})
    (hnum : ∀ x ∈ Icc a b, ∀ t : ℝ,
      ‖g ((x : ℂ)+(t : ℂ)*I)-g 1‖ ≤ D*(1+|t|)^(1/2:ℝ))
    (ha : Integrable (fun t : ℝ ↦ centeredKernel g ((a : ℂ)+(t : ℂ)*I)))
    (hb : Integrable (fun t : ℝ ↦ centeredKernel g ((b : ℂ)+(t : ℂ)*I))) :
    (∫ t : ℝ, Complex.exp ((((a : ℂ)+(t : ℂ)*I)-1)*(v : ℂ)) *
      centeredKernel g ((a : ℂ)+(t : ℂ)*I)) =
    ∫ t : ℝ, Complex.exp ((((b : ℂ)+(t : ℂ)*I)-1)*(v : ℂ)) *
      centeredKernel g ((b : ℂ)+(t : ℂ)*I) := by
  let f : ℂ → ℂ := fun z ↦ Complex.exp ((z-1)*(v : ℂ)) * centeredKernel g z
  have he : Differentiable ℂ (fun z : ℂ ↦ Complex.exp ((z-1)*(v : ℂ))) := by fun_prop
  have hf (z : ℂ) (hz : z.re ∈ Icc a b) : DifferentiableAt ℂ f z :=
    (he z).mul (hA z hz).differentiableAt
  have hd : DifferentiableOn ℂ f ([[a,b]] ×ℂ Set.univ) := by
    intro z hz
    have hr : z.re ∈ [[a,b]] := hz.1
    rw [Set.uIcc_of_le hab] at hr
    exact (hf z hr).differentiableWithinAt
  have hmem (x t : ℝ) (hx : x ∈ Icc a b) :
      ((x : ℂ)+(t : ℂ)*I).re ∈ Icc a b := by
    simpa [Complex.add_re, Complex.mul_re] using hx
  have hnorm (x t : ℝ) : ‖f ((x : ℂ)+(t : ℂ)*I)‖ =
      Real.exp ((x-1)*v) * ‖centeredKernel g ((x : ℂ)+(t : ℂ)*I)‖ := by
    change ‖Complex.exp ((((x : ℂ)+(t : ℂ)*I)-1)*(v : ℂ)) *
      centeredKernel g ((x : ℂ)+(t : ℂ)*I)‖ = _
    rw [norm_mul, Complex.norm_exp]
    simp [Complex.mul_re, Complex.sub_re, Complex.add_re]
  have hline (x : ℝ) (hx : x ∈ Icc a b)
      (hK : Integrable (fun t : ℝ ↦ centeredKernel g ((x : ℂ)+(t : ℂ)*I))) :
      Integrable (fun t : ℝ ↦ f ((x : ℂ)+(t : ℂ)*I)) := by
    have hcurve : Continuous (fun t : ℝ ↦ (x : ℂ)+(t : ℂ)*I) := by fun_prop
    have hc : Continuous (fun t : ℝ ↦ f ((x : ℂ)+(t : ℂ)*I)) := by
      refine continuous_iff_continuousAt.2 fun t ↦ ?_
      have houter : ContinuousAt f ((x : ℂ)+(t : ℂ)*I) :=
        (hf _ (hmem x t hx)).continuousAt
      have hinner : ContinuousAt (fun u : ℝ ↦ (x : ℂ)+(u : ℂ)*I) t :=
        hcurve.continuousAt
      exact ContinuousAt.comp' (f := fun u : ℝ ↦ (x : ℂ)+(u : ℂ)*I)
        (g := f) (x := t) houter hinner
    have hi := hK.norm.const_mul (Real.exp ((x-1)*v))
    exact hi.mono' hc.aestronglyMeasurable (Eventually.of_forall fun t ↦ (hnorm x t).le)
  apply poleFree_vertical_shift_of_height_bound (C := 4*D*Real.exp ((b-1)*v)) hd
  · intro t ht x hx
    rw [Set.uIoc_of_le hab] at hx
    have hK := centeredKernel_horizontal_bound g x t D ht hD (hnum x ⟨hx.1.le, hx.2⟩ t)
    have hex : Real.exp ((x-1)*v) ≤ Real.exp ((b-1)*v) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (sub_le_sub_right hx.2 1) hv)
    rw [hnorm]
    calc
      _ ≤ Real.exp ((b-1)*v) * ((4*D)*heightEnvelope t) :=
        mul_le_mul hex hK (norm_nonneg _) (Real.exp_nonneg _)
      _ = _ := by ring
  · exact hline a ⟨le_rfl, hab⟩ ha
  · exact hline b ⟨hab, le_rfl⟩ hb

#print axioms poleFree_vertical_shift
#print axioms poleFree_vertical_shift_of_height_bound
#print axioms centeredKernel_exp_vertical_shift
end RFH123S
