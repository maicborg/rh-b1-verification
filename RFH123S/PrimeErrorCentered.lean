import RFH123S.PrimeErrorLaplace
import RFH123S.PrimeErrorKernel
import RFH123S.PrimeErrorFourier
import Mathlib.Analysis.Fourier.FourierTransform

open Complex MeasureTheory Set Filter
open scoped FourierTransform
namespace RFH123S
noncomputable section
variable {d M : ℕ} [Fact d.Prime] [NeZero M]

/-- Add the decaying term that makes the zero extension continuous. -/
def centeredError (d M : ℕ) [Fact d.Prime] [NeZero M] (v : ℝ) : ℝ :=
  if 0 ≤ v then primeError d M (Real.exp v) +
    (logDerivMean d M 1).re * Real.exp (-v) else 0

lemma centeredError_zero : centeredError d M 0 = 0 := by
  simp [centeredError,primeError_at_one]

lemma centeredError_nonneg_arg {v : ℝ} (hv : 0 ≤ v) :
    centeredError d M v = primeError d M (Real.exp v) +
      (logDerivMean d M 1).re * Real.exp (-v) := by simp [centeredError,hv]

private theorem centeredError_exp_split (s : ℂ) (v : ℝ) (hv : 0 ≤ v) :
    (centeredError d M v : ℂ) * Complex.exp ((1 - s) * (v : ℂ)) =
      (primeError d M (Real.exp v) : ℂ) * Complex.exp ((1 - s) * (v : ℂ)) +
      ((logDerivMean d M 1).re : ℂ) * Complex.exp (-s * (v : ℂ)) := by
  rw [centeredError_nonneg_arg hv, ofReal_add, ofReal_mul, ofReal_exp, add_mul, mul_assoc,
    ← Complex.exp_add]
  congr 3
  push_cast
  ring

/-- Exact transform of the actual centered remainder, not an arbitrary witness. -/
theorem centeredError_laplace (hd : d % 8 = 7) (hc : M.Coprime d)
    (s : ℂ) (hs : 2 < s.re) :
    centeredKernel (logDerivMean d M) s =
      ∫ v in Ioi (0 : ℝ), (centeredError d M v : ℂ) *
        Complex.exp ((1-s)*(v:ℂ)) := by
  let k := (logDerivMean d M 1).re
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
  have hs1 : s ≠ 1 := by intro h; rw [h] at hs; norm_num at hs
  have hr := logDerivMean_real_at_one hd hc
  have hL := primeError_laplace_explicit hd hc s hs
  obtain ⟨hm,C,F,hF,hbound,htransform,hA,hres⟩ := isPolar_primeError (d:=d) (M:=M) hd hc
  have hI : IntegrableOn (fun v : ℝ ↦ (primeError d M (Real.exp v):ℂ) *
      Complex.exp ((1-s)*(v:ℂ))) (Ioi 0) :=
    integrableOn_laplace_of_abs_le hm hbound hs
  have hE : IntegrableOn (fun v : ℝ ↦ Complex.exp (-s*(v:ℂ))) (Ioi 0) :=
    integrableOn_exp_mul_complex_Ioi (by simp; linarith : (-s).re < 0) 0
  have hInt : (∫ v : ℝ in Ioi 0, Complex.exp (-s*(v:ℂ))) = 1/s := by
    simpa using laplace_pow (s:=s) (by simp; linarith : (-s).re < 0) 0
  have he (v : ℝ) (hv : v ∈ Ioi (0:ℝ)) :
      (centeredError d M v : ℂ) * Complex.exp ((1-s)*(v:ℂ)) =
      (primeError d M (Real.exp v):ℂ)*Complex.exp ((1-s)*(v:ℂ)) +
      (k:ℂ)*Complex.exp (-s*(v:ℂ)) := by
    exact centeredError_exp_split s v hv.le
  rw [setIntegral_congr_fun measurableSet_Ioi he, integral_add hI (hE.const_mul _),
    integral_const_mul,hInt,← hL,centeredKernel_eq _ hs1,hr]
  convert (centered_transform_algebra (logDerivMean d M s) (k:ℂ) s hs0 hs1).symm using 1 <;> simp [k] <;> ring

/-- Continuity of the weighted sum on the positive half-line using a fixed
finite sum on a neighborhood, including at integer cutoffs. -/
theorem primeError_continuousAt {z : ℝ} (hz : 0 < z) :
    ContinuousAt (primeError d M) z := by
  obtain ⟨A,hA⟩ := exists_nat_gt z
  let f : ℝ → ℝ := fun x ↦
    (∑ n ∈ Finset.Icc 1 A, lambdaClass d M n * (A / (n:ℝ) - A / x)⁺ / A) -
      Real.log x / (M.totient:ℝ) - (logDerivMean d M 1).re
  have hf : ContinuousAt f z := by
    unfold f
    fun_prop (disch := exact hz.ne')
  apply hf.congr
  filter_upwards [Ioo_mem_nhds hz hA] with x hx
  exact (primeError_eq_sum A hx.1 hx.2.le).symm

theorem centeredError_continuous : Continuous (centeredError d M) := by
  rw [continuous_iff_continuousAt]
  intro v
  by_cases hv : 0 < v
  · have H : ContinuousAt (fun x : ℝ ↦ primeError d M (Real.exp x) +
        (logDerivMean d M 1).re * Real.exp (-x)) v := by
      exact ((primeError_continuousAt (Real.exp_pos v)).comp Real.continuous_exp.continuousAt).add (by fun_prop)
    apply H.congr
    filter_upwards [Ioi_mem_nhds hv] with x hx
    exact (centeredError_nonneg_arg hx.le).symm
  · by_cases hneg : v < 0
    · have H : ContinuousAt (fun _ : ℝ ↦ (0:ℝ)) v := continuousAt_const
      apply H.congr
      filter_upwards [Iio_mem_nhds hneg] with x hx
      have hx' : x < 0 := hx
      simp [centeredError,not_le.mpr hx']
    · have he : v = 0 := by linarith
      subst v
      have H : ContinuousAt (fun x : ℝ ↦ primeError d M (Real.exp x) +
          (logDerivMean d M 1).re * Real.exp (-x)) 0 := by
        exact ((primeError_continuousAt (Real.exp_pos 0)).comp Real.continuous_exp.continuousAt).add (by fun_prop)
      have H0 : (fun x : ℝ ↦ primeError d M (Real.exp x) +
          (logDerivMean d M 1).re * Real.exp (-x)) 0 = 0 := by simp [primeError_at_one]
      rw [Metric.continuousAt_iff] at H ⊢
      intro eps heps
      obtain ⟨δ,hδ,h⟩ := H eps heps
      refine ⟨δ,hδ,fun x hx ↦ ?_⟩
      by_cases hx0 : 0 ≤ x
      · rw [centeredError_nonneg_arg hx0,centeredError_zero]
        simpa [Real.dist_eq,primeError_at_one] using h hx
      · simp [centeredError,hx0,primeError_at_one,heps]

/-- Right-line damping for the Fourier transform of the actual centered error. -/
def dampedCenteredError (d M : ℕ) [Fact d.Prime] [NeZero M] (v : ℝ) : ℂ :=
  (Real.exp (-2 * v) : ℂ) * (centeredError d M v : ℂ)

/-- The Laplace transform on Re s = 3 is the Fourier transform at angular
frequency 2πξ. The zero extension removes the complement of (0, ∞). -/
theorem dampedCenteredError_fourier_at_three (hd : d % 8 = 7) (hc : M.Coprime d)
    (ξ : ℝ) :
    (𝓕 (dampedCenteredError d M)) ξ =
      centeredKernel (logDerivMean d M) ((3 : ℂ) + (↑(2 * Real.pi * ξ) : ℂ) * I) := by
  let s : ℂ := 3 + (↑(2 * Real.pi * ξ) : ℂ) * I
  change _ = centeredKernel (logDerivMean d M) s
  have hs : 2 < s.re := by norm_num [s, Complex.add_re, Complex.mul_re]
  rw [centeredError_laplace hd hc s hs, Real.fourier_eq',
    ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with v
  simp only [Real.inner_apply, smul_eq_mul, dampedCenteredError]
  by_cases hv : 0 < v
  · have he : ((↑(-2 * Real.pi * (v * ξ)) : ℂ) * I) + (↑(-2 * v) : ℂ) =
        (1 - s) * (v : ℂ) := by
      dsimp [s]
      push_cast
      ring
    rw [Set.indicator_of_mem (show v ∈ Ioi (0 : ℝ) from hv),
      Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add, he, mul_comm]
  · have hzero : centeredError d M v = 0 := by
      rcases lt_or_eq_of_le (le_of_not_gt hv) with hlt | he
      · simp [centeredError, not_le.mpr hlt]
      · subst v
        exact centeredError_zero
    rw [Set.indicator_of_notMem (show v ∉ Ioi (0 : ℝ) from hv), hzero]
    simp

theorem dampedCenteredError_continuous : Continuous (dampedCenteredError d M) := by
  unfold dampedCenteredError
  exact (Complex.continuous_ofReal.comp
    (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
      (Complex.continuous_ofReal.comp centeredError_continuous)

theorem dampedCenteredError_integrable (hd : d % 8 = 7) (hc : M.Coprime d) :
    Integrable (dampedCenteredError d M) := by
  let s : ℂ := 3
  have hs : 2 < s.re := by norm_num [s]
  obtain ⟨hm, _, _, _, hbound, _, _, _⟩ := isPolar_primeError (d := d) (M := M) hd hc
  have hI : IntegrableOn (fun v : ℝ ↦ (primeError d M (Real.exp v) : ℂ) *
      Complex.exp ((1 - s) * (v : ℂ))) (Ioi 0) :=
    integrableOn_laplace_of_abs_le hm hbound hs
  have hE : IntegrableOn (fun v : ℝ ↦ Complex.exp (-s * (v : ℂ))) (Ioi 0) :=
    integrableOn_exp_mul_complex_Ioi (by norm_num [s] : (-s).re < 0) 0
  have hadd := Integrable.add hI (hE.const_mul ((logDerivMean d M 1).re : ℂ))
  have hhalf : IntegrableOn (dampedCenteredError d M) (Ioi 0) := by
    refine IntegrableOn.congr_fun hadd ?_ measurableSet_Ioi
    intro v hv
    have hex : (1 - s) * (v : ℂ) = (↑(-2 * v) : ℂ) := by
      dsimp [s]
      push_cast
      ring
    change (primeError d M (Real.exp v) : ℂ) * Complex.exp ((1 - s) * (v : ℂ)) +
        ((logDerivMean d M 1).re : ℂ) * Complex.exp (-s * (v : ℂ)) =
      dampedCenteredError d M v
    rw [← centeredError_exp_split s v hv.le, hex, dampedCenteredError, Complex.ofReal_exp]
    exact mul_comm _ _
  refine ((integrable_indicator_iff measurableSet_Ioi).2 hhalf).congr ?_
  filter_upwards with v
  by_cases hv : 0 < v
  · exact Set.indicator_of_mem hv _
  · rw [Set.indicator_of_notMem (show v ∉ Ioi (0 : ℝ) from hv)]
    have hz : centeredError d M v = 0 := by
      rcases lt_or_eq_of_le (le_of_not_gt hv) with hlt | he
      · simp [centeredError, not_le.mpr hlt]
      · subst v
        exact centeredError_zero
    simp [dampedCenteredError, hz]

/-- Inversion on the line Re s = 3, with L1 of the genuine kernel on this
line as the sole analytic input beyond the original d and M hypotheses. -/
theorem dampedCenteredError_inverse_at_three (hd : d % 8 = 7) (hc : M.Coprime d)
    (hK : Integrable (fun t : ℝ ↦ centeredKernel (logDerivMean d M) (3 + (t : ℂ) * I)))
    (v : ℝ) :
    dampedCenteredError d M v = ((2 * Real.pi)⁻¹ : ℝ) •
      ∫ t : ℝ, Complex.exp ((v : ℂ) * (t : ℂ) * I) *
        centeredKernel (logDerivMean d M) (3 + (t : ℂ) * I) :=
  inverse_fourier_of_angular_spectrum (dampedCenteredError d M)
    (fun t : ℝ ↦ centeredKernel (logDerivMean d M) (3 + (t : ℂ) * I))
    (dampedCenteredError_integrable hd hc) hK
    (dampedCenteredError_fourier_at_three hd hc) v
    (dampedCenteredError_continuous (d := d) (M := M)).continuousAt

#print axioms centeredError_zero
#print axioms centeredError_laplace
#print axioms primeError_continuousAt
#print axioms centeredError_continuous
#print axioms dampedCenteredError_fourier_at_three
#print axioms dampedCenteredError_continuous
#print axioms dampedCenteredError_integrable
#print axioms dampedCenteredError_inverse_at_three
end
end RFH123S
