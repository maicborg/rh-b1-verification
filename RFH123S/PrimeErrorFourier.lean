import Mathlib
open Complex MeasureTheory
open scoped FourierTransform
namespace RFH123S

/-- Actual Fourier inversion, with the normalization of Mathlib. -/
theorem inverse_fourier_real_integral (f : ℝ → ℂ)
    (hf : Integrable f) (hF : Integrable (𝓕 f)) (v : ℝ)
    (hv : ContinuousAt f v) :
    f v = ∫ t : ℝ, Complex.exp ((↑(2 * Real.pi * (v * t)) : ℂ) * I) * (𝓕 f) t := by
  have H := hf.fourierInv_fourier_eq hF hv
  rw [Real.fourierInv_eq'] at H
  simpa [Real.inner_apply, smul_eq_mul, mul_assoc] using H.symm

/-- The inverse transform gives a direct L1 bound, with no residue calculation. -/
theorem norm_le_integral_fourier (f : ℝ → ℂ)
    (hf : Integrable f) (hF : Integrable (𝓕 f)) (v : ℝ)
    (hv : ContinuousAt f v) : ‖f v‖ ≤ ∫ t : ℝ, ‖(𝓕 f) t‖ := by
  rw [inverse_fourier_real_integral f hf hF v hv]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply integral_congr_ae
  filter_upwards with t
  rw [norm_mul, Complex.norm_exp]
  simp

/-- Invert a spectrum supplied at angular frequency, with the Jacobian of
the change of variables from Mathlib's frequency convention. -/
theorem inverse_fourier_of_angular_spectrum (f H : ℝ → ℂ)
    (hf : Integrable f) (hH : Integrable H)
    (hF : ∀ ξ : ℝ, (𝓕 f) ξ = H ((2 * Real.pi) * ξ))
    (v : ℝ) (hv : ContinuousAt f v) :
    f v = ((2 * Real.pi)⁻¹ : ℝ) •
      ∫ t : ℝ, Complex.exp ((v : ℂ) * (t : ℂ) * I) * H t := by
  let c : ℝ := 2 * Real.pi
  have hc : 0 < c := by dsimp [c]; positivity
  have hFi : Integrable (𝓕 f) := by
    rw [show (𝓕 f) = (fun ξ : ℝ => H (c * ξ)) from funext hF]
    exact hH.comp_mul_left' hc.ne'
  let G : ℝ → ℂ := fun t => Complex.exp ((v : ℂ) * (t : ℂ) * I) * H t
  calc
    f v = ∫ ξ : ℝ, G (c * ξ) := by
      rw [inverse_fourier_real_integral f hf hFi v hv]
      apply integral_congr_ae
      filter_upwards with ξ
      have he : (↑(2 * Real.pi * (v * ξ)) : ℂ) * I =
          (v : ℂ) * (↑(c * ξ) : ℂ) * I := by
        dsimp [c]
        push_cast
        ring
      simp only [G, hF ξ, he, c]
    _ = |c⁻¹| • ∫ t : ℝ, G t := Measure.integral_comp_mul_left G c
    _ = _ := by rw [abs_of_pos (inv_pos.mpr hc)] <;> rfl

#print axioms inverse_fourier_real_integral
#print axioms norm_le_integral_fourier
#print axioms inverse_fourier_of_angular_spectrum
end RFH123S
