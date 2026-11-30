import Mathlib
namespace RFH123V2

/-- The order of a finite p-group contributes zero valuation at
every distinct prime l. The cardinality formula is an explicit input. -/
theorem radical_order_unit (l p k U : ℕ)
    [Fact l.Prime] [Fact p.Prime] (hne : l ≠ p)
    (hU : U = p ^ k) : padicValNat l U = 0 := by
  rw [hU]
  exact padicValNat_prime_prime_pow k hne

#print axioms radical_order_unit
end RFH123V2
