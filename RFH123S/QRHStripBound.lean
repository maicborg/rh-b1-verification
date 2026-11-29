import RFH123S.QRHLogBound

open Complex Real Metric Set DirichletCharacter
open scoped Classical ArithmeticFunction.Moebius
noncomputable section
namespace RFH123S.Growth
theorem entireL_anchor_right {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (z : ℂ) (hz : (17/16:ℝ) ≤ z.re) :
    1/272 ≤ ‖entireL χ z‖ := by
  have hs : 1 < z.re := by linarith
  let a : ℕ → ℂ := (fun n : ℕ ↦ χ n) * (fun n : ℕ ↦ (ArithmeticFunction.moebius n : ℂ))
  have ha (n : ℕ) : ‖a n‖ ≤ 1 := by
    have hm : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
      norm_cast
      exact ArithmeticFunction.abs_moebius_le_one
    change ‖χ n * (ArithmeticFunction.moebius n : ℂ)‖ ≤ 1
    rw [norm_mul]
    simpa using mul_le_mul (χ.norm_le_one n) hm (norm_nonneg _) zero_le_one
  have hA : ‖LSeries a z‖ ≤ 17 := by
    have h := norm_LSeries_bounded_le a ha (s := z) (A := 16) (by norm_num) (by linarith)
    norm_num at h ⊢
    exact h
  have hprod : LSeries (fun n : ℕ ↦ χ n) z * LSeries a z = 1 := by
    exact LSeries.mul_mu_eq_one χ hs
  have hp := congrArg norm hprod
  rw [norm_mul,norm_one] at hp
  have hL : 1/17 ≤ ‖LSeries (fun n : ℕ ↦ χ n) z‖ := by
    nlinarith [mul_le_mul_of_nonneg_left hA (norm_nonneg (LSeries (fun n : ℕ ↦ χ n) z))]
  rw [← χ.LFunction_eq_LSeries hs] at hL
  by_cases hc : χ = 1
  · subst χ
    have hz1 : z ≠ 1 := by intro h; rw [h] at hz; norm_num at hz
    have hzN : 1/16 ≤ ‖z-1‖ := by
      have hh := Complex.re_le_norm (z-1)
      simp only [Complex.sub_re,Complex.one_re] at hh
      linarith
    change 1/272 ≤ ‖entireL (1 : DirichletCharacter ℂ N) z‖
    have he : entireL (1 : DirichletCharacter ℂ N) z = (z-1) * (1 : DirichletCharacter ℂ N).LFunction z := by
      simp [entireL, LFunctionTrivChar₁, Function.update_of_ne hz1, hz1]
    rw [he,norm_mul]
    calc
      (1/272:ℝ) = (1/16)*(1/17) := by norm_num
      _ ≤ _ := mul_le_mul hzN hL (by norm_num) (norm_nonneg (z-1))
  · have hr : entireL χ z = χ.LFunction z := by simp [entireL,hc]
    change 1/272 ≤ ‖entireL χ z‖
    rw [hr]
    linarith

#print axioms entireL_anchor_right
end RFH123S.Growth
namespace RFH123S
theorem logDeriv_bound_of_qrh_strip {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q)
    (hqrh : ∀ z : ℂ, (7/8:ℝ) < z.re → entireL χ z ≠ 0)
    (z : ℂ) (hz1 : (15/16:ℝ) ≤ z.re) (hz2 : z.re ≤ 3) :
    ‖logDeriv (entireL χ) z‖ ≤
      320*Real.log (3264*(q:ℝ)*(6+|z.im|)^2) := by
  let A : ℝ := max (17/16:ℝ) z.re
  let a : ℂ := (A:ℂ)+(z.im:ℂ)*I
  let B : ℝ := 12*(q:ℝ)*(6+|z.im|)^2
  have ha : a.re = A := by simp [a,add_re,mul_re]
  have hA1 : (17/16:ℝ) ≤ A := le_max_left _ _
  have hA2 : A ≤ 3 := max_le (by norm_num) hz2
  have hAz : z.re ≤ A := le_max_right _ _
  have hAz' : A ≤ z.re+1/8 := max_le (by linarith) (by linarith)
  have hq : (1:ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hB : 1/272 < B := by
    unfold B
    nlinarith [abs_nonneg z.im, sq_nonneg (6+|z.im|),
      mul_nonneg (sub_nonneg.mpr hq) (sq_nonneg (6+|z.im|))]
  have hnorma : ‖a‖ ≤ 3+|z.im| := by
    have h := norm_add_le (A:ℂ) ((z.im:ℂ)*I)
    change ‖a‖ ≤ 3+|z.im|
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ A),norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one] at h
    linarith
  have hd (w : ℂ) (hw : w ∈ ball a (3*(1/8:ℝ)/2)) :
      (7/8:ℝ) < w.re ∧ ‖w‖ ≤ 4+|z.im| := by
    have hdist : ‖w-a‖ < 3/16 := by norm_num [mem_ball,dist_eq_norm] at hw ⊢; exact hw
    have hreal := Complex.abs_re_le_norm (w-a)
    have hn := norm_add_le (w-a) a
    rw [sub_add_cancel] at hn
    simp only [sub_re,ha] at hreal
    constructor
    · linarith [(abs_le.mp hreal).1]
    · linarith
  have hbound (w : ℂ) (hw : w ∈ ball a (3*(1/8:ℝ)/2)) :
      ‖entireL χ w‖ ≤ B := by
    have h := RFH123S.Growth.entireL_growth χ (s := w) (by linarith [(hd w hw).1])
    apply h.trans
    unfold B
    have hh : 2+‖w‖ ≤ 6+|z.im| := by linarith [(hd w hw).2]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hh 2) (by positivity)
  have hdz : dist z a ≤ (1/8:ℝ) := by
    have he : z-a = ((z.re-A:ℝ):ℂ) := by
      apply Complex.ext <;> simp [a,add_re,mul_re,sub_re,add_im,mul_im,sub_im]
    rw [dist_eq_norm,he,Complex.norm_real,Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have H := norm_logDeriv_le_small_disk (entireL χ) a z (δ := 1/8) (B := B) (b := 1/272)
    (by norm_num) (by norm_num) hB
    (fun w hw ↦ (analyticAt_entireL χ w).differentiableAt.differentiableWithinAt)
    (fun w hw ↦ hqrh w (hd w hw).1) hbound
    (RFH123S.Growth.entireL_anchor_right χ a (by rw [ha]; exact hA1)) hdz
  convert H using 1
  rw [show B/(1/272:ℝ) = 3264*(q:ℝ)*(6+|z.im|)^2 by unfold B; ring]
  ring

#print axioms logDeriv_bound_of_qrh_strip
end RFH123S
