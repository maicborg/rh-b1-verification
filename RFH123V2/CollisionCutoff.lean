import Mathlib

namespace RFH123V2

/-- Bomba VII. The least natural scaling exponent that keeps the corrected
unmarked gauge within the marked branch's error allowance. -/
theorem collision_cutoff_le_iff (collision loss : ℝ) (s : ℕ) :
    ⌈collision - loss⌉₊ ≤ s ↔ loss + collision - (s : ℝ) ≤ 2 * loss := by
  rw [Nat.ceil_le]
  constructor <;> intro h <;> linarith

/-- A sufficient condition for scalar repair within the local index budget. -/
theorem collision_scalar_repair (collision loss : ℝ)
    (hloss : 0 ≤ loss) (hcollision : collision ≤ 4 * loss - 1) :
    let s := ⌈collision - loss⌉₊
    loss + collision - (s : ℝ) ≤ 2 * loss ∧ (s : ℝ) ≤ 3 * loss := by
  dsimp only
  constructor
  · exact (collision_cutoff_le_iff collision loss _).mp le_rfl
  · by_cases h : collision ≤ loss
    · have hzero : ⌈collision - loss⌉₊ = 0 := Nat.ceil_eq_zero.mpr (sub_nonpos.mpr h)
      rw [hzero, Nat.cast_zero]
      linarith
    · have hs := Nat.ceil_lt_add_one (sub_nonneg.mpr (le_of_lt (lt_of_not_ge h)))
      linarith

/-- The least natural scaling exponent required by a specified valuation target. -/
theorem collision_scalar_target_cutoff (collision loss gain target : ℝ) (s : ℕ) :
    ⌈target - (gain - loss - collision)⌉₊ ≤ s ↔
      target ≤ gain - loss - collision + (s : ℝ) := by
  rw [Nat.ceil_le]
  constructor <;> intro h <;> linarith

/-- Exact feasibility of scalar repair for every integer target admitted by
the nonsplit branch of the local divisibility statement. -/
theorem collision_uniform_scalar_budget_iff (collision loss gain : ℝ) (hloss : 0 ≤ loss) :
    (∃ s : ℕ, (s : ℝ) ≤ 3 * loss ∧
      ∀ β : ℤ, (β : ℝ) < gain - 3 * loss + 1 →
        (β : ℝ) ≤ gain - loss - collision + (s : ℝ)) ↔
      collision ≤ gain - loss - (⌈gain - 3 * loss⌉ : ℝ) + (⌊3 * loss⌋₊ : ℝ) := by
  have hcap : 0 ≤ 3 * loss := by linarith
  constructor
  · rintro ⟨s, hs, htargets⟩
    have hsNat : s ≤ ⌊3 * loss⌋₊ := (Nat.le_floor_iff hcap).2 hs
    have hsReal : (s : ℝ) ≤ (⌊3 * loss⌋₊ : ℝ) := Nat.cast_le.mpr hsNat
    have htop := htargets ⌈gain - 3 * loss⌉ (Int.ceil_lt_add_one _)
    linarith
  · intro h
    refine ⟨⌊3 * loss⌋₊, Nat.floor_le hcap, ?_⟩
    intro β hβ
    have hβInt : β ≤ ⌈gain - 3 * loss⌉ := Int.le_ceil_iff.mpr (by linarith)
    have hβReal : (β : ℝ) ≤ (⌈gain - 3 * loss⌉ : ℝ) := Int.cast_le.mpr hβInt
    linarith

/-- Upper bound for the contribution to the jet exponent at one place and depth.
At a collision the height-one term vanishes. The error concerns the remaining boxes. -/
theorem coupling_residual_le
    (q a t r r' t' b b' k u u' E : ℝ)
    (collision : Prop) [Decidable collision]
    (hq : 1 ≤ q) (ha : 0 ≤ a) (ht : 0 ≤ t) (hr : 0 ≤ r)
    (hr' : 0 ≤ r') (ht' : 0 ≤ t') (hk : 0 ≤ k) (hE : 0 ≤ E)
    (hb : b ≤ k * u + E) (hb' : k * u' ≤ b')
    (hcollision : collision → t = a ∧ t' = a) :
    (a + b) / q - (min (t / q) (r' + t') + r / q + min (b / q) b') ≤
      (if collision then 0 else a / q) + k * max (u / q - u') 0 + E := by
  have hqpos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hheight : a / q - min (t / q) (r' + t') ≤
      (if collision then 0 else a / q) := by
    by_cases hc : collision
    · obtain ⟨htop, htop'⟩ := hcollision hc
      have hdiv : a / q ≤ a := (div_le_iff₀ hqpos).2 (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hq ha)
      rw [if_pos hc, htop, htop', min_eq_left (show a / q ≤ r' + a by linarith)]
      exact le_of_eq (sub_self _)
    · rw [if_neg hc]
      have hmin := le_min (div_nonneg ht hqpos.le) (add_nonneg hr' ht')
      linarith
  have hlow : b / q - min (b / q) b' ≤ k * max (u / q - u') 0 + E := by
    by_cases h : b / q ≤ b'
    · rw [min_eq_left h, sub_self]
      exact add_nonneg (mul_nonneg hk (le_max_right _ _)) hE
    · rw [min_eq_right (le_of_lt (lt_of_not_ge h))]
      have herror : E / q ≤ E := (div_le_iff₀ hqpos).2 (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hq hE)
      have hbox := div_le_div_of_nonneg_right hb hqpos.le
      rw [add_div] at hbox
      have hweight : k * u / q - k * u' ≤ k * max (u / q - u') 0 := by
        rw [mul_div_assoc, ← mul_sub]
        exact mul_le_mul_of_nonneg_left (le_max_left _ _) hk
      linarith
  rw [add_div]
  have hdiv := div_nonneg hr hqpos.le
  linarith

#print axioms collision_cutoff_le_iff
#print axioms coupling_residual_le
#print axioms collision_scalar_repair
#print axioms collision_scalar_target_cutoff
#print axioms collision_uniform_scalar_budget_iff

end RFH123V2
