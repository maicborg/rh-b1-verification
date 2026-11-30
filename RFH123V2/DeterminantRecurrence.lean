import Mathlib
open scoped BigOperators
namespace RFH123V2

/-- Scalar iteration of the determinant recurrence of Bomba III.
The local geometric identity is an explicit input, not a producer. -/
theorem determinant_recurrence_product
    (V : ℕ → ℕ → ℝ) (s : ℕ → ℝ) (q : ℕ → ℕ → ℝ)
    (D : ℕ) (hzero : ∀ i, V i 0 = 1)
    (hstep : ∀ i n, V i (n+1) = V (i+1) n * s i * q i n ^ D)
    (i m : ℕ) :
    V i m = ∏ j ∈ Finset.range m, (s (i+j) * q (i+j) (m-1-j) ^ D) := by
  induction m generalizing i with
  | zero => simp [hzero]
  | succ m ih =>
    rw [hstep, ih (i+1), Finset.prod_range_succ']
    have hprod :
        (∏ j ∈ Finset.range m, (s (i+1+j) * q (i+1+j) (m-1-j) ^ D)) =
        ∏ j ∈ Finset.range m, (s (i+(j+1)) * q (i+(j+1)) (m+1-1-(j+1)) ^ D) := by
      apply Finset.prod_congr rfl
      intro j hj
      have ha : i+1+j = i+(j+1) := by omega
      have hb : m-1-j = m+1-1-(j+1) := by omega
      rw [ha, hb]
    rw [hprod]
    simp only [Nat.add_zero, Nat.add_sub_cancel, Nat.sub_zero]
    <;> ring

#print axioms determinant_recurrence_product
end RFH123V2
