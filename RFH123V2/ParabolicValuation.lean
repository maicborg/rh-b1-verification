import Mathlib
namespace RFH123V2

/-- Bomba II: the Levi order gives the entire off-characteristic
valuation, independently of the exponent of the unipotent radical.
The order factorization remains an explicit input. -/
theorem parabolic_order_valuation
    (l p G T B m k : ℕ) [Fact l.Prime] [Fact p.Prime]
    (hne : l ≠ p) (hG : G ≠ 0) (hT : T ≠ 0)
    (hB : B = G * T ^ m * p ^ k) :
    padicValNat l B = padicValNat l G + m * padicValNat l T := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  rw [hB, padicValNat.mul (mul_ne_zero hG (pow_ne_zero _ hT)) (pow_ne_zero _ hp),
    padicValNat.mul hG (pow_ne_zero _ hT),
    padicValNat.pow T m, padicValNat_prime_prime_pow k hne, add_zero]

#print axioms parabolic_order_valuation
end RFH123V2
