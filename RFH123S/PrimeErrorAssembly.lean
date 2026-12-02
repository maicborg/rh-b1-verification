import RFH123S.PrimeErrorQuantitative
import RFH123S.PrimeErrorStrip
import RFH123S.PrimeErrorTail

open Complex MeasureTheory Set
namespace RFH123S
noncomputable section

/-- Assemble the actual centered inversion, with the nonvanishing hypothesis
exposed and the constant uniform in both arithmetic parameters. -/
theorem uniformPrimeError_of_qrh
    (hqrh : ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      (7/8:ℝ) < s.re → entireL χ s ≠ 0) : UniformPrimeError := by
  obtain ⟨C, hC, hdata⟩ := logDerivMean_qrh_strip_data hqrh
  let c : ℝ := (2 * Real.pi)⁻¹
  let J : ℝ := ∫ t : ℝ, heightEnvelope t
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hJ : 0 ≤ J := integral_nonneg (fun t ↦ by
    unfold heightEnvelope
    exact Real.rpow_nonneg (by positivity) _)
  let L : ℝ := (1 + c * 2048 * J) * C
  have hL : 0 ≤ L := by dsimp [L]; positivity
  refine ⟨2 * L, by positivity, ?_⟩
  intro d M hd hM h8 hcop z hz
  let g := logDerivMean d M
  let a : ℝ := 15/16
  let A : ℝ := Real.log (2 * ((M*d : ℕ) : ℝ))
  have hq : (1:ℝ) ≤ ((M*d : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.mul_pos (NeZero.pos M) (Fact.out : d.Prime).pos)
  have hA : 0 ≤ A := Real.log_nonneg (by linarith : 1 ≤ 2*((M*d:ℕ):ℝ))
  obtain ⟨hkap, hnum, hVert⟩ := hdata d M
  obtain ⟨ha, haNorm⟩ := hVert a (Or.inl rfl)
  obtain ⟨hb, _⟩ := hVert 3 (Or.inr rfl)
  have hanalytic : AnalyticOnNhd ℂ (centeredKernel g) {s : ℂ | s.re ∈ Icc a 3} := by
    intro s hs
    have hs' : s.re ∈ Icc a 3 := hs
    have h7 : (7/8:ℝ) < s.re := by dsimp [a] at hs'; linarith [hs'.1]
    exact analyticOnNhd_centeredKernel_logDerivMean_of_qrh (d := d) (M := M) hqrh s h7
  let K : ℝ → ℂ := fun t ↦ (c : ℂ) * centeredKernel g ((a:ℂ)+(t:ℂ)*I)
  have hK : Integrable K := ha.const_mul (c : ℂ)
  have hKnorm : (∫ t : ℝ, ‖K t‖) = c * ∫ t : ℝ,
      ‖centeredKernel g ((a:ℂ)+(t:ℂ)*I)‖ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    simp [K, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
  have hB : 0 ≤ L*A := mul_nonneg hL hA
  have hkap' : |(g 1).re| ≤ L*A := hkap.trans (by
    dsimp [L]
    nlinarith only [mul_nonneg (show 0 ≤ c*2048*J by positivity) (mul_nonneg hC hA)])
  have hK' : (∫ t : ℝ, ‖K t‖) ≤ L*A := by
    rw [hKnorm]
    have h := mul_le_mul_of_nonneg_left haNorm hc
    change c * (∫ t : ℝ, ‖centeredKernel g ((a:ℂ)+(t:ℂ)*I)‖) ≤
      c * ((2048*C*A)*J) at h
    dsimp [L]
    nlinarith only [h, mul_nonneg hC hA]
  have hinv (v : ℝ) (hv : 0 ≤ v) :
      (centeredError d M v : ℂ) = (Real.exp (-v/16):ℂ) *
        ∫ t : ℝ, Complex.exp ((v:ℂ)*(t:ℂ)*I)*K t := by
    let V := fun x : ℝ ↦ ∫ t : ℝ,
      Complex.exp ((((x:ℂ)+(t:ℂ)*I)-1)*(v:ℂ)) * centeredKernel g ((x:ℂ)+(t:ℂ)*I)
    let W := fun x : ℝ ↦ ∫ t : ℝ,
      Complex.exp ((v:ℂ)*(t:ℂ)*I) * centeredKernel g ((x:ℂ)+(t:ℂ)*I)
    have hfactor (x : ℝ) : V x = (Real.exp ((x-1)*v):ℂ)*W x := by
      dsimp [V,W]
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with t
      have hex : ((((x:ℂ)+(t:ℂ)*I)-1)*(v:ℂ)) =
          (↑((x-1)*v):ℂ) + (v:ℂ)*(t:ℂ)*I := by push_cast; ring
      rw [hex, Complex.exp_add, ← Complex.ofReal_exp, mul_assoc]
    have hshift : V a = V 3 :=
      centeredKernel_exp_vertical_shift g a 3 v (2*C*A) (by norm_num [a]) hv
        (by positivity) hanalytic hnum ha hb
    have hdamp : dampedCenteredError d M v = (c:ℂ)*W 3 := by
      simpa only [c, W, g, Complex.real_smul, Complex.ofReal_ofNat] using
        dampedCenteredError_inverse_at_three h8 hcop hb v
    have hundo : (Real.exp (2*v):ℂ)*dampedCenteredError d M v =
        (centeredError d M v:ℂ) := by
      unfold dampedCenteredError
      rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
      rw [show 2*v + -2*v = 0 by ring, Real.exp_zero, Complex.ofReal_one, one_mul]
    have hW : (∫ t : ℝ, Complex.exp ((v:ℂ)*(t:ℂ)*I)*K t) = (c:ℂ)*W a := by
      dsimp [W]
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with t
      dsimp [K]
      ring
    calc
      _ = (Real.exp (2*v):ℂ)*dampedCenteredError d M v := hundo.symm
      _ = (c:ℂ)*V 3 := by
        rw [hdamp, hfactor, show ((3:ℝ)-1)*v = 2*v by ring]
        ring
      _ = (c:ℂ)*V a := congrArg (fun w : ℂ ↦ (c:ℂ)*w) hshift.symm
      _ = _ := by
        rw [hfactor, hW, show (a-1)*v = -v/16 by dsimp [a]; ring]
        ring
  have h := primeError_bound_of_shifted_inverse (d := d) (M := M) (L*A) hB
    hkap' K hK hK' hinv z hz
  simpa only [A, Nat.cast_mul, mul_assoc] using h

-- Check the uniform quantifiers and scale before composing with the seal.
#check (@uniformPrimeError_of_qrh :
  (∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    (7/8 : ℝ) < s.re → entireL χ s ≠ 0) →
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (d M : ℕ) [Fact d.Prime] [NeZero M],
    d % 8 = 7 → M.Coprime d → ∀ z : ℝ, 1 ≤ z →
    |primeError d M z| ≤ C * Real.log (2*(M:ℝ)*(d:ℝ)) * z ^ (-(1/16:ℝ)))
#print axioms uniformPrimeError_of_qrh
end
end RFH123S
