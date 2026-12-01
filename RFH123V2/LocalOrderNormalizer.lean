import Mathlib
namespace RFH123V2
/-- Bomba II: combine the local order factorizations without computing
the radical exponents. The genuine group order identities remain inputs. -/
theorem local_order_normalizer_unit
    (l p G T m k1 km e : ℕ) [Fact l.Prime] [Fact p.Prime]
    (hne : l ≠ p) (hG : G ≠ 0) (hT : T ≠ 0) :
    padicValRat l ((((G : ℚ) * T * (p : ℚ)^k1)^m * G) /
      (((G : ℚ) * (T : ℚ)^m * (p : ℚ)^km) * (G : ℚ)^m * (p : ℚ)^e)) = 0 := by
  have hg : (G : ℚ) ≠ 0 := by exact_mod_cast hG
  have ht : (T : ℚ) ≠ 0 := by exact_mod_cast hT
  have hp : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hv : padicValRat l (p : ℚ) = 0 := by
    rw [padicValRat.of_nat, padicValNat_primes hne] <;> norm_num
  rw [padicValRat.div (mul_ne_zero (pow_ne_zero _ (mul_ne_zero (mul_ne_zero hg ht) (pow_ne_zero _ hp))) hg)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hg (pow_ne_zero _ ht)) (pow_ne_zero _ hp)) (pow_ne_zero _ hg)) (pow_ne_zero _ hp))]
  simp only [padicValRat.mul (pow_ne_zero _ (mul_ne_zero (mul_ne_zero hg ht) (pow_ne_zero _ hp))) hg,
    padicValRat.mul (mul_ne_zero (mul_ne_zero (mul_ne_zero hg (pow_ne_zero _ ht)) (pow_ne_zero _ hp)) (pow_ne_zero _ hg)) (pow_ne_zero _ hp),
    padicValRat.mul (mul_ne_zero (mul_ne_zero hg (pow_ne_zero _ ht)) (pow_ne_zero _ hp)) (pow_ne_zero _ hg),
    padicValRat.mul (mul_ne_zero hg (pow_ne_zero _ ht)) (pow_ne_zero _ hp),
    padicValRat.mul hg (pow_ne_zero _ ht),
    padicValRat.mul (mul_ne_zero hg ht) (pow_ne_zero _ hp),
    padicValRat.mul hg ht, padicValRat.pow, hv]
  ring
#print axioms local_order_normalizer_unit
end RFH123V2
