import Mathlib

open scoped BigOperators

namespace RFH123V2

/-- Scalar telescoping of the positive triangle weights (Bomba III).
No global Gram identity or geometric producer is assumed here. -/
theorem triangle_weight_telescope (w : ℕ → ℝ)
    (hw : ∀ n, 0 < w n) (m : ℕ) :
    (∏ n ∈ Finset.range m, (w n * w 1 / w (n + 1))) =
      w 0 * w 1 ^ m / w m := by
  induction m with
  | zero =>
    simp [ne_of_gt (hw 0)]
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, pow_succ]
    have hm : w m ≠ 0 := ne_of_gt (hw m)
    have hs : w (m + 1) ≠ 0 := ne_of_gt (hw (m + 1))
    field_simp
    <;> ring

#print axioms triangle_weight_telescope
end RFH123V2
