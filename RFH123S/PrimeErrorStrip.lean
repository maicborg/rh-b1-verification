import RFH123S.PrimeErrorEnvelope
import RFH123S.PrimeErrorMean

open Complex MeasureTheory Set
namespace RFH123S
noncomputable section

/-- Absorb the logarithmic height factor into the fixed square-root envelope. -/
private theorem exists_conductor_height_constant :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℝ, 1 ≤ q → ∀ t : ℝ,
      640 * Real.log (3264 * q * (6 + |t|)^2) + 1 ≤
        C * Real.log (2*q) * (1+|t|)^(1/2:ℝ) := by
  let L : ℝ := Real.log 2
  let k : ℝ := Real.log 400 + 2
  have hL : 0 < L := Real.log_pos (by norm_num)
  have hk : 0 ≤ k := by
    dsimp [k]
    linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 400)]
  let C : ℝ := 1280*(1+k/L)+1/L
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro q hq t
  let Q : ℝ := 2*q
  let y : ℝ := 1+|t|
  let u : ℝ := y^(1/2:ℝ)
  let A : ℝ := Real.log Q
  have hq0 : 0 < q := by linarith
  have hQ : 2 ≤ Q := by dsimp [Q]; linarith
  have hQpos : 0 < Q := by linarith
  have hA : L ≤ A := Real.log_le_log (by norm_num) hQ
  have hApos : 0 < A := hL.trans_le hA
  have hy : 1 ≤ y := by dsimp [y]; linarith [abs_nonneg t]
  have hy0 : 0 < y := by linarith
  have hu : 1 ≤ u := Real.one_le_rpow hy (by norm_num)
  have hu0 : 0 ≤ u := by linarith
  have hheight : 6+|t| ≤ 6*y := by dsimp [y]; linarith [abs_nonneg t]
  have hheight0 : 0 < 6+|t| := by positivity
  have hsquare : (6+|t|)^2 ≤ (6*y)^2 := by
    simpa only [pow_two] using
      mul_le_mul hheight hheight hheight0.le (by positivity : 0 ≤ 6*y)
  have hq2 : q ≤ q*q := by
    nlinarith [mul_nonneg hq0.le (sub_nonneg.mpr hq)]
  have hc : (117504:ℝ)*q ≤ (800*q)^2 := by nlinarith only [hq2, hq0.le]
  have hpoly : 3264*q*(6+|t|)^2 ≤ (400*Q*y)^2 := calc
    _ ≤ 3264*q*(6*y)^2 := mul_le_mul_of_nonneg_left hsquare (by positivity)
    _ = (117504*q)*y^2 := by ring
    _ ≤ (800*q)^2*y^2 := mul_le_mul_of_nonneg_right hc (sq_nonneg y)
    _ = _ := by dsimp [Q]; ring
  have hlog := Real.log_le_log (by positivity : 0 < 3264*q*(6+|t|)^2) hpoly
  rw [Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  have hQbig : 1 ≤ 400*Q := by nlinarith only [hQ]
  have hen : Real.log (400*Q*y) ≤ (Real.log (400*Q)+2)*u :=
    log_height_envelope (400*Q) hQbig t
  have hks : k ≤ (k/L)*A := calc
    _ = (k/L)*L := (div_mul_cancel₀ _ hL.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hA (div_nonneg hk hL.le)
  have hadd : Real.log (400*Q)+2 ≤ (1+k/L)*A := by
    rw [Real.log_mul (by norm_num : (400:ℝ) ≠ 0) hQpos.ne', add_mul, one_mul]
    change Real.log 400+A+2 ≤ A+(k/L)*A
    dsimp [k] at hks
    linarith only [hks]
  have honeA : 1 ≤ (1/L)*A := calc
    _ = (1/L)*L := by field_simp [hL.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hA (by positivity)
  have hone : 1 ≤ (1/L)*A*u := calc
    _ ≤ (1/L)*A := honeA
    _ = ((1/L)*A)*1 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hu (by positivity)
  change 640 * Real.log (3264*q*(6+|t|)^2) + 1 ≤ C*A*u
  calc
    _ ≤ 1280*Real.log (400*Q*y)+1 := by linarith only [hlog]
    _ ≤ 1280*((Real.log (400*Q)+2)*u)+1 := by linarith only [hen]
    _ ≤ 1280*((1+k/L)*A*u)+(1/L)*A*u :=
      add_le_add (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hadd hu0) (by norm_num)) hone
    _ = _ := by dsimp [C]; ring

/-- Produce the numerator majorant and L1 bounds for the actual kernel on the
two lines of the contour, with one constant for all d and M. -/
theorem logDerivMean_qrh_strip_data
    (hqrh : ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      (7/8:ℝ) < z.re → entireL χ z ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d M : ℕ) [Fact d.Prime] [NeZero M],
      let A := Real.log (2 * ((M*d : ℕ) : ℝ))
      let g := logDerivMean d M
      |(g 1).re| ≤ C*A ∧
      (∀ x ∈ Icc (15/16:ℝ) 3, ∀ t : ℝ,
        ‖g ((x : ℂ)+(t : ℂ)*I)-g 1‖ ≤ (2*C*A)*(1+|t|)^(1/2:ℝ)) ∧
      ∀ x : ℝ, x = 15/16 ∨ x = 3 →
        Integrable (fun t : ℝ ↦ centeredKernel g ((x : ℂ)+(t : ℂ)*I)) ∧
        (∫ t : ℝ, ‖centeredKernel g ((x : ℂ)+(t : ℂ)*I)‖) ≤
          (2048*C*A) * ∫ t : ℝ, heightEnvelope t := by
  obtain ⟨C, hC, hconstant⟩ := exists_conductor_height_constant
  refine ⟨C, hC, ?_⟩
  intro d M _ _
  let q : ℝ := ((M*d : ℕ) : ℝ)
  let A : ℝ := Real.log (2*q)
  let g := logDerivMean d M
  have hq : 1 ≤ q := by
    dsimp [q]
    exact_mod_cast Nat.succ_le_of_lt (Nat.mul_pos (NeZero.pos M) (Fact.out : d.Prime).pos)
  have hA : 0 ≤ A := Real.log_nonneg (by linarith : 1 ≤ 2*q)
  have hb (s : ℂ) (ha : (15/16:ℝ) ≤ s.re) (h3 : s.re ≤ 3) :
      ‖g s‖ ≤ C*A*(1+|s.im|)^(1/2:ℝ) :=
    (norm_logDerivMean_le_of_qrh_strip (d := d) (M := M) hqrh s ha h3).trans
      (hconstant q hq s.im)
  have h1 : ‖g 1‖ ≤ C*A := by
    simpa using hb 1 (by norm_num) (by norm_num)
  have hnum (x : ℝ) (hx : x ∈ Icc (15/16:ℝ) 3) (t : ℝ) :
      ‖g ((x : ℂ)+(t : ℂ)*I)-g 1‖ ≤ (2*C*A)*(1+|t|)^(1/2:ℝ) := by
    let s : ℂ := (x : ℂ)+(t : ℂ)*I
    have hr : s.re = x := by simp [s, Complex.add_re, Complex.mul_re]
    have hi : s.im = t := by simp [s, Complex.add_im, Complex.mul_im]
    have h := hb s (hr ▸ hx.1) (hr ▸ hx.2)
    rw [hi] at h
    have hu : 1 ≤ (1+|t|)^(1/2:ℝ) :=
      Real.one_le_rpow (by linarith [abs_nonneg t]) (by norm_num)
    have hCA : 0 ≤ C*A := mul_nonneg hC hA
    change ‖g s-g 1‖ ≤ _
    exact (norm_sub_le _ _).trans (by
      nlinarith [h, h1, mul_le_mul_of_nonneg_left hu hCA])
  refine ⟨(Complex.abs_re_le_norm (g 1)).trans h1, hnum, ?_⟩
  intro x hx
  have hxI : x ∈ Icc (15/16:ℝ) 3 := by rcases hx with rfl | rfl <;> norm_num
  have hx0 : (1/16:ℝ) ≤ |x| := by rcases hx with rfl | rfl <;> norm_num
  have hx1 : (1/16:ℝ) ≤ |x-1| := by rcases hx with rfl | rfl <;> norm_num
  have ha := analyticOnNhd_centeredKernel_logDerivMean_of_qrh (d := d) (M := M) hqrh
  have hcurve : Continuous (fun t : ℝ ↦ (x : ℂ)+(t : ℂ)*I) := by fun_prop
  have hcont : Continuous (fun t : ℝ ↦ centeredKernel g ((x : ℂ)+(t : ℂ)*I)) := by
    rw [continuous_iff_continuousAt]
    intro t
    have hs : (7/8:ℝ) < ((x : ℂ)+(t : ℂ)*I).re := by
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, mul_zero, sub_zero, add_zero]
      linarith [hxI.1]
    exact ContinuousAt.comp' (f := fun u : ℝ ↦ (x : ℂ)+(u : ℂ)*I)
      (g := centeredKernel g) (x := t)
      (ha _ hs).differentiableAt.continuousAt hcurve.continuousAt
  have hD : 0 ≤ 2*C*A := by positivity
  have hcoeff : (4*(2*C*A)/(1/16:ℝ)^2) = 2048*C*A := by ring
  apply centeredKernel_vertical_L1 g x (2048*C*A) (by positivity)
    hcont.aestronglyMeasurable
  intro t
  rw [← hcoeff]
  exact centeredKernel_vertical_bound g x (1/16) (2*C*A)
    (by norm_num) (by norm_num) hx0 hx1 hD (hnum x hxI) t

#print axioms logDerivMean_qrh_strip_data
end
end RFH123S
