import Mathlib
namespace RFH123V2
/-- Bomba II: rational valuation of a Levi order times a radical p-power.
The order factorization is an explicit input. -/
theorem parabolic_order_rat_valuation
    (l p G T B m k : ℕ) [Fact l.Prime] [Fact p.Prime]
    (hne : l ≠ p) (hG : G ≠ 0) (hT : T ≠ 0)
    (hB : B = G * T ^ m * p ^ k) :
    padicValRat l (B : ℚ) =
      padicValRat l (G : ℚ) + (m : ℤ) * padicValRat l (T : ℚ) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have h : padicValNat l B = padicValNat l G + m * padicValNat l T := by
    rw [hB, padicValNat.mul (mul_ne_zero hG (pow_ne_zero _ hT)) (pow_ne_zero _ hp),
      padicValNat.mul hG (pow_ne_zero _ hT),
      padicValNat.pow T m, padicValNat_prime_prime_pow k hne, add_zero]
  rw [padicValRat.of_nat, padicValRat.of_nat, padicValRat.of_nat]
  exact_mod_cast h
#print axioms parabolic_order_rat_valuation
end RFH123V2
