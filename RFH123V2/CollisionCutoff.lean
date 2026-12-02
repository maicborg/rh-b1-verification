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

#print axioms collision_cutoff_le_iff
#print axioms collision_scalar_repair
#print axioms collision_scalar_target_cutoff
#print axioms collision_uniform_scalar_budget_iff

end RFH123V2
