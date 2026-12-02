import RFH123S.PrimeErrorKernel
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

open Complex MeasureTheory Filter
namespace RFH123S
noncomputable section

/-- Exact real-variable majorant for the logarithmic height factor. -/
lemma log_le_two_rpow_half (x : ℝ) (hx : 0 < x) :
    Real.log x ≤ 2*x^(1/2:ℝ) := by
  have h := Real.log_le_self (x := x^(1/2:ℝ)) (Real.rpow_nonneg hx.le _)
  rw [Real.log_rpow hx] at h
  linarith

lemma log_height_envelope (Q : ℝ) (hQ : 1 ≤ Q) (t : ℝ) :
    Real.log (Q*(1+|t|)) ≤ (Real.log Q+2)*(1+|t|)^(1/2:ℝ) := by
  have hpos : 0 < 1+|t| := by positivity
  have h0 : 0 ≤ Real.log Q := Real.log_nonneg hQ
  have h1 : 1 ≤ (1+|t|)^(1/2:ℝ) := Real.one_le_rpow (by linarith [abs_nonneg t]) (by norm_num)
  rw [Real.log_mul (by linarith : Q ≠ 0) hpos.ne']
  nlinarith [log_le_two_rpow_half (1+|t|) hpos, mul_le_mul_of_nonneg_left h1 h0]

/-- On either boundary of the strip, no small denominator occurs.
The two imaginary parts give quadratic decay in height. -/
lemma vertical_denominator (a t c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1)
    (ha : c ≤ |a|) (ha1 : c ≤ |a-1|) :
    c^2/4*(1+|t|)^2 ≤ ‖((a:ℂ)+(t:ℂ)*I)*((a:ℂ)+(t:ℂ)*I-1)‖ := by
  let s : ℂ := (a:ℂ)+(t:ℂ)*I
  have hA : c ≤ ‖s‖ := ha.trans (by
    simpa [s,Complex.add_re,Complex.mul_re] using Complex.abs_re_le_norm s)
  have hB : c ≤ ‖s-1‖ := ha1.trans (by
    simpa [s,Complex.sub_re,Complex.add_re,Complex.mul_re] using Complex.abs_re_le_norm (s-1))
  have htA : |t| ≤ ‖s‖ := by simpa [s,Complex.add_im,Complex.mul_im] using Complex.abs_im_le_norm s
  have htB : |t| ≤ ‖s-1‖ := by simpa [s,Complex.sub_im,Complex.add_im,Complex.mul_im] using Complex.abs_im_le_norm (s-1)
  have hprod1 : c*c ≤ ‖s‖*‖s-1‖ := mul_le_mul hA hB hc.le (norm_nonneg _)
  have hprod2 : |t| * |t| ≤ ‖s‖*‖s-1‖ := mul_le_mul htA htB (abs_nonneg _) (norm_nonneg _)
  have hc2 : c^2 ≤ 1 := by nlinarith
  have hprod3 : c^2 * |t|^2 ≤ ‖s‖*‖s-1‖ := by
    calc
      _ ≤ 1 * |t|^2 := mul_le_mul_of_nonneg_right hc2 (sq_nonneg _)
      _ ≤ _ := by nlinarith
  change _ ≤ ‖s*(s-1)‖
  rw [norm_mul]
  have hshape : (1+|t|)^2 ≤ 2*(1+|t|^2) := by nlinarith [sq_nonneg (|t|-1)]
  have hh := mul_le_mul_of_nonneg_left hshape (show 0 ≤ c^2/4 by positivity)
  nlinarith

/-- Far enough up or down the strip, the height controls both factors
uniformly in the real coordinate, even when it equals 0 or 1. -/
theorem horizontal_denominator (a t : ℝ) (ht : 1 ≤ |t|) :
    1/4*(1+|t|)^2 ≤ ‖((a:ℂ)+(t:ℂ)*I)*((a:ℂ)+(t:ℂ)*I-1)‖ := by
  let s : ℂ := (a:ℂ)+(t:ℂ)*I
  have htA : |t| ≤ ‖s‖ := by
    simpa [s, Complex.add_im, Complex.mul_im] using Complex.abs_im_le_norm s
  have htB : |t| ≤ ‖s-1‖ := by
    simpa [s, Complex.sub_im, Complex.add_im, Complex.mul_im] using Complex.abs_im_le_norm (s-1)
  have hprod := mul_le_mul htA htB (abs_nonneg t) (norm_nonneg s)
  have hsum : 1 + |t| ≤ 2 * |t| := by linarith
  have hsq := mul_le_mul hsum hsum (by positivity : 0 ≤ 1 + |t|)
    (by positivity : 0 ≤ 2 * |t|)
  change _ ≤ ‖s*(s-1)‖
  rw [norm_mul]
  nlinarith only [hprod, hsq]

/-- Fixed, integrable envelope, independent of modulus and character. -/
def heightEnvelope (t : ℝ) : ℝ := (1+|t|)^(-(3/2:ℝ))

theorem integrable_heightEnvelope : Integrable heightEnvelope := by
  have h := integrable_one_add_norm (E:=ℝ) (μ:=volume) (r:=3/2) (by simp; norm_num)
  unfold heightEnvelope
  simpa only [Real.norm_eq_abs] using h

private theorem centeredKernel_bound_of_denominator (g : ℂ → ℂ) (a t c D : ℝ)
    (hc : 0 < c) (hs : (a:ℂ)+(t:ℂ)*I ≠ 1) (hD : 0 ≤ D)
    (hden : c^2/4*(1+|t|)^2 ≤ ‖((a:ℂ)+(t:ℂ)*I)*((a:ℂ)+(t:ℂ)*I-1)‖)
    (hnum : ‖g ((a:ℂ)+(t:ℂ)*I)-g 1‖ ≤ D*(1+|t|)^(1/2:ℝ)) :
    ‖centeredKernel g ((a:ℂ)+(t:ℂ)*I)‖ ≤ (4*D/c^2)*heightEnvelope t := by
  let s : ℂ := (a:ℂ)+(t:ℂ)*I
  have hdenpos : 0 < c^2/4*(1+|t|)^2 := by positivity
  rw [centeredKernel_eq _ hs,norm_div]
  calc
    _ ≤ (D*(1+|t|)^(1/2:ℝ))/(c^2/4*(1+|t|)^2) :=
      calc
        _ ≤ (D*(1+|t|)^(1/2:ℝ)) / ‖s*(s-1)‖ :=
          div_le_div_of_nonneg_right hnum (norm_nonneg _)
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hdenpos hden
    _ = _ := by
      unfold heightEnvelope
      have hp : 0 < 1+|t| := by positivity
      have he : (1+|t|)^(1/2:ℝ) = (1+|t|)^(-(3/2:ℝ))*(1+|t|)^2 := by
        rw [← Real.rpow_natCast (1+|t|) 2, ← Real.rpow_add hp]
        norm_num
      rw [he]
      field_simp [hc.ne',hp.ne'] <;> ring

/-- A square-root growth bound for the numerator of the exact centered
kernel implies an integrable vertical majorant. -/
theorem centeredKernel_vertical_bound (g : ℂ → ℂ) (a c D : ℝ)
    (hc : 0 < c) (hc1 : c ≤ 1) (ha : c ≤ |a|) (ha1 : c ≤ |a-1|)
    (hD : 0 ≤ D)
    (hnum : ∀ t : ℝ, ‖g ((a:ℂ)+(t:ℂ)*I)-g 1‖ ≤ D*(1+|t|)^(1/2:ℝ)) (t : ℝ) :
    ‖centeredKernel g ((a:ℂ)+(t:ℂ)*I)‖ ≤ (4*D/c^2)*heightEnvelope t := by
  let s : ℂ := (a:ℂ)+(t:ℂ)*I
  have hs : s ≠ 1 := by
    intro he
    have hr := congrArg Complex.re he
    simp [s,Complex.add_re,Complex.mul_re] at hr
    rw [hr] at ha1
    norm_num at ha1
    linarith
  exact centeredKernel_bound_of_denominator g a t c D hc hs hD
    (vertical_denominator a t c hc hc1 ha ha1) (hnum t)

/-- The same envelope applies on horizontal contour segments beyond height 1,
uniformly in their real coordinates. -/
theorem centeredKernel_horizontal_bound (g : ℂ → ℂ) (a t D : ℝ)
    (ht : 1 ≤ |t|) (hD : 0 ≤ D)
    (hnum : ‖g ((a:ℂ)+(t:ℂ)*I)-g 1‖ ≤ D*(1+|t|)^(1/2:ℝ)) :
    ‖centeredKernel g ((a:ℂ)+(t:ℂ)*I)‖ ≤ (4*D)*heightEnvelope t := by
  have hs : (a:ℂ)+(t:ℂ)*I ≠ 1 := by
    intro he
    have him := congrArg Complex.im he
    simp [Complex.add_im, Complex.mul_im] at him
    norm_num [him] at ht
  have hden : (1:ℝ)^2/4*(1+|t|)^2 ≤
      ‖((a:ℂ)+(t:ℂ)*I)*((a:ℂ)+(t:ℂ)*I-1)‖ := by
    simpa only [one_pow] using horizontal_denominator a t ht
  simpa only [one_pow, div_one] using
    centeredKernel_bound_of_denominator g a t 1 D (by norm_num) hs hD hden hnum

/-- The uniform L1 estimate is now a standard domination theorem. -/
theorem centeredKernel_vertical_L1 (g : ℂ → ℂ) (a C : ℝ) (hC : 0 ≤ C)
    (hm : AEStronglyMeasurable (fun t : ℝ ↦ centeredKernel g ((a:ℂ)+(t:ℂ)*I)))
    (hb : ∀ t : ℝ, ‖centeredKernel g ((a:ℂ)+(t:ℂ)*I)‖ ≤ C*heightEnvelope t) :
    Integrable (fun t : ℝ ↦ centeredKernel g ((a:ℂ)+(t:ℂ)*I)) ∧
    (∫ t : ℝ, ‖centeredKernel g ((a:ℂ)+(t:ℂ)*I)‖) ≤ C*∫ t : ℝ, heightEnvelope t := by
  have henv := integrable_heightEnvelope.const_mul C
  have hi : Integrable (fun t : ℝ ↦ centeredKernel g ((a:ℂ)+(t:ℂ)*I)) :=
    henv.mono' hm (Eventually.of_forall hb)
  refine ⟨hi,?_⟩
  rw [← integral_const_mul]
  exact integral_mono hi.norm henv hb

#print axioms log_le_two_rpow_half
#print axioms log_height_envelope
#print axioms vertical_denominator
#print axioms horizontal_denominator
#print axioms integrable_heightEnvelope
#print axioms centeredKernel_vertical_bound
#print axioms centeredKernel_horizontal_bound
#print axioms centeredKernel_vertical_L1
end
end RFH123S
