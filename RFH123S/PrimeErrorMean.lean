import New.Endgame.PrimeError
import RFH123S.QRHStripBound
import RFH123S.PrimeErrorKernel
open Complex Finset DirichletCharacter Nat
namespace RFH123S
variable {d M : ℕ} [Fact d.Prime] [NeZero M]

/-- The totient cancels the number of characters. No growth in the
number of summands is lost in logDerivMean. -/
theorem norm_logDerivMean_le (s : ℂ) (B : ℝ) (hB : 0 ≤ B)
    (h1 : ∀ χ : DirichletCharacter ℂ M, ‖logDeriv (entireL χ) s‖ ≤ B)
    (h2 : ∀ χ : DirichletCharacter ℂ M, ‖logDeriv (entireL (quadTwist χ d)) s‖ ≤ B) :
    ‖logDerivMean d M s‖ ≤ 2*B + 1 := by
  have hp : (0:ℝ) < M.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos M)
  have hcard : Fintype.card (DirichletCharacter ℂ M) = M.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ M
  unfold logDerivMean
  rw [norm_div]
  have hh : ‖(∑ χ : DirichletCharacter ℂ M,
      (logDeriv (entireL (quadTwist χ d)) s - logDeriv (entireL χ) s))‖ ≤
      (M.totient:ℝ)*(2*B) := calc
    _ ≤ ∑ χ : DirichletCharacter ℂ M,
        ‖logDeriv (entireL (quadTwist χ d)) s - logDeriv (entireL χ) s‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _χ : DirichletCharacter ℂ M, 2*B := Finset.sum_le_sum (by
      intro χ _
      exact (norm_sub_le _ _).trans (by linarith [h1 χ,h2 χ]))
    _ = _ := by simp [hcard, nsmul_eq_mul]
  have ht := norm_sub_le (∑ χ : DirichletCharacter ℂ M,
      (logDeriv (entireL (quadTwist χ d)) s - logDeriv (entireL χ) s)) (1:ℂ)
  rw [Complex.norm_natCast]
  apply (div_le_iff₀ hp).2
  have hp1 : (1:ℝ) ≤ M.totient := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (Nat.totient_pos.mpr (NeZero.pos M)))
  simp only [norm_one] at ht
  nlinarith

/-- Use one conductor scale for the untwisted and twisted characters. -/
theorem norm_logDerivMean_le_of_qrh_strip
    (hqrh : ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      (7/8:ℝ) < z.re → entireL χ z ≠ 0)
    (s : ℂ) (ha : (15/16:ℝ) ≤ s.re) (hb : s.re ≤ 3) :
    ‖logDerivMean d M s‖ ≤ 640 * Real.log (3264 * ((M * d : ℕ) : ℝ) *
      (6 + |s.im|)^2) + 1 := by
  have hdpos : 0 < d := (Fact.out : d.Prime).pos
  have hMdpos : 0 < M * d := Nat.mul_pos (NeZero.pos M) hdpos
  letI : NeZero (M * d) := ⟨hMdpos.ne'⟩
  have hMpos : 0 < (M : ℝ) := by exact_mod_cast NeZero.pos M
  have hMd : 1 ≤ ((M * d : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hMdpos
  have hMle : (M : ℝ) ≤ ((M * d : ℕ) : ℝ) := by
    exact_mod_cast (show M ≤ M * d from calc
      M = M * 1 := (Nat.mul_one M).symm
      _ ≤ M * d := Nat.mul_le_mul_left M (Nat.succ_le_of_lt hdpos))
  let y : ℝ := 6 + |s.im|
  have hy : 6 ≤ y := by dsimp [y]; linarith [abs_nonneg s.im]
  have hy2 : (6:ℝ)^2 ≤ y^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ y + 6 by linarith)]
  have harg : 1 ≤ 3264 * ((M * d : ℕ) : ℝ) * y^2 := by
    calc
      1 ≤ 3264 * (1:ℝ) * 6^2 := by norm_num
      _ ≤ 3264 * ((M * d : ℕ) : ℝ) * y^2 := mul_le_mul
        (mul_le_mul_of_nonneg_left hMd (by norm_num)) hy2 (by norm_num) (by positivity)
  have hypos : 0 < y := by linarith
  have hargM : 0 < 3264 * (M : ℝ) * y^2 := by positivity
  have hmono : 3264 * (M : ℝ) * y^2 ≤ 3264 * ((M * d : ℕ) : ℝ) * y^2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMle (by norm_num)) (sq_nonneg y)
  let B : ℝ := 320 * Real.log (3264 * ((M * d : ℕ) : ℝ) * y^2)
  have hB : 0 ≤ B := mul_nonneg (by norm_num) (Real.log_nonneg harg)
  have hU (χ : DirichletCharacter ℂ M) : ‖logDeriv (entireL χ) s‖ ≤ B := by
    exact (logDeriv_bound_of_qrh_strip χ (hqrh χ) s ha hb).trans
      (mul_le_mul_of_nonneg_left (Real.log_le_log hargM hmono) (by norm_num))
  have hT (χ : DirichletCharacter ℂ M) : ‖logDeriv (entireL (quadTwist χ d)) s‖ ≤ B :=
    logDeriv_bound_of_qrh_strip (quadTwist χ d) (hqrh (quadTwist χ d)) s ha hb
  have h := norm_logDerivMean_le (d := d) (M := M) s B hB hU hT
  dsimp [B, y] at h
  convert h using 1 <;> ring

/-- Nonvanishing of every constituent gives analyticity of the genuine mean. -/
theorem analyticOnNhd_logDerivMean_of_qrh
    (hqrh : ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      (7/8:ℝ) < z.re → entireL χ z ≠ 0) :
    AnalyticOnNhd ℂ (logDerivMean d M) {s : ℂ | (7/8:ℝ) < s.re} := by
  intro s hs
  have hs' : (7/8:ℝ) < s.re := hs
  have hdpos : 0 < d := (Fact.out : d.Prime).pos
  letI : NeZero (M * d) := ⟨(Nat.mul_pos (NeZero.pos M) hdpos).ne'⟩
  have hL {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
      AnalyticAt ℂ (logDeriv (entireL χ)) s := by
    change AnalyticAt ℂ (deriv (entireL χ) / entireL χ) s
    exact (analyticAt_entireL χ s).deriv.div (analyticAt_entireL χ s) (hqrh χ s hs')
  have hU (χ : DirichletCharacter ℂ M) : AnalyticAt ℂ (logDeriv (entireL χ)) s :=
    hL χ
  have hT (χ : DirichletCharacter ℂ M) :
      AnalyticAt ℂ (logDeriv (entireL (quadTwist χ d))) s := hL (quadTwist χ d)
  have hsum : AnalyticAt ℂ (fun z : ℂ ↦ ∑ χ : DirichletCharacter ℂ M,
      (logDeriv (entireL (quadTwist χ d)) z - logDeriv (entireL χ) z)) s := by
    fun_prop (disch := assumption)
  unfold logDerivMean
  exact (hsum.sub analyticAt_const).div_const

/-- The centered kernel is analytic across s = 1 on the same half-plane. -/
theorem analyticOnNhd_centeredKernel_logDerivMean_of_qrh
    (hqrh : ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      (7/8:ℝ) < z.re → entireL χ z ≠ 0) :
    AnalyticOnNhd ℂ (centeredKernel (logDerivMean d M))
      {s : ℂ | (7/8:ℝ) < s.re} := by
  let U : Set ℂ := {s : ℂ | (7/8:ℝ) < s.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hg : AnalyticOnNhd ℂ (logDerivMean d M) U :=
    analyticOnNhd_logDerivMean_of_qrh hqrh
  intro s hs
  have hs0 : s ≠ 0 := by
    have hs' : (7/8:ℝ) < s.re := hs
    intro he
    rw [he] at hs'
    norm_num at hs'
  exact centeredKernel_analyticAt _ hU hg hs hs0

#print axioms norm_logDerivMean_le
#print axioms norm_logDerivMean_le_of_qrh_strip
#print axioms analyticOnNhd_logDerivMean_of_qrh
#print axioms analyticOnNhd_centeredKernel_logDerivMean_of_qrh
end RFH123S
