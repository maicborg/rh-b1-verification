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

#print axioms collision_cutoff_le_iff
#print axioms collision_scalar_repair

end RFH123V2
