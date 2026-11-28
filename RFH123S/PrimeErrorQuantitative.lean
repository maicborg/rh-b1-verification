import RFH123S.PrimeErrorCentered
import RFH123S.PrimeErrorContour
import RFH123S.PrimeErrorFourier

open Complex MeasureTheory Set
namespace RFH123S
noncomputable section
variable {d M : ℕ} [Fact d.Prime] [NeZero M]

/-- Quantitative last step once the shifted inverse transform is obtained.
The shifted identity is an explicit hypothesis, not a proved producer. -/
theorem primeError_bound_of_shifted_inverse
    (B : ℝ) (hB : 0 ≤ B)
    (hk : |(logDerivMean d M 1).re| ≤ B)
    (K : ℝ → ℂ) (hK : Integrable K)
    (hKn : (∫ t : ℝ, ‖K t‖) ≤ B)
    (hinv : ∀ v : ℝ, 0 ≤ v →
      (centeredError d M v : ℂ) =
        (Real.exp (-v/16):ℂ) *
          ∫ t : ℝ, Complex.exp ((v:ℂ)*(t:ℂ)*I) * K t)
    (z : ℝ) (hz : 1 ≤ z) :
    |primeError d M z| ≤ 2*B*z^(-(1/16:ℝ)) := by
  let v := Real.log z
  have hv : 0 ≤ v := Real.log_nonneg hz
  have hz0 : 0 < z := by linarith
  have hex : Real.exp v = z := Real.exp_log hz0
  have hmod (t : ℝ) : ‖Complex.exp ((v:ℂ)*(t:ℂ)*I)‖ = 1 := by
    rw [Complex.norm_exp]
    simp [Complex.mul_re,Complex.mul_im]
  have hI : ‖∫ t : ℝ, Complex.exp ((v:ℂ)*(t:ℂ)*I)*K t‖ ≤ B := by
    apply (norm_integral_le_integral_norm _).trans
    have he : (∫ t : ℝ, ‖Complex.exp ((v:ℂ)*(t:ℂ)*I)*K t‖) = ∫ t : ℝ, ‖K t‖ := by
      apply integral_congr_ae
      filter_upwards with t
      rw [norm_mul,hmod,one_mul]
    rw [he]
    exact hKn
  have hr : |centeredError d M v| ≤ B * Real.exp (-v/16) := by
    have h := congrArg norm (hinv v hv)
    rw [Complex.norm_real,Real.norm_eq_abs,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.exp_nonneg _)] at h
    rw [h,mul_comm B]
    exact mul_le_mul_of_nonneg_left hI (Real.exp_nonneg _)
  have he : Real.exp (-v) ≤ Real.exp (-v/16) := Real.exp_le_exp.mpr (by linarith)
  have hr' : |primeError d M z| ≤ 2*B*Real.exp (-v/16) := by
    rw [centeredError_nonneg_arg hv,hex] at hr
    have hsub := abs_sub (primeError d M z + (logDerivMean d M 1).re * Real.exp (-v))
      ((logDerivMean d M 1).re * Real.exp (-v))
    rw [add_sub_cancel_right,abs_mul,abs_of_nonneg (Real.exp_nonneg _)] at hsub
    nlinarith [mul_le_mul hk he (Real.exp_nonneg _) hB]
  convert hr' using 1
  rw [Real.rpow_def_of_pos hz0]
  congr 2
  dsimp [v]
  ring

#print axioms primeError_bound_of_shifted_inverse
end
end RFH123S
