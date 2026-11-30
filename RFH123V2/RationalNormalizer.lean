import Mathlib
namespace RFH123V2
/-- Rational normalizer of Bomba II, with the local valuation inputs explicit. -/
theorem rational_normalizer_unit
    (l m : ℕ) [Fact l.Prime] (g b1 bm q : ℚ)
    (hg : g ≠ 0) (h1 : b1 ≠ 0) (hm : bm ≠ 0) (hq : q ≠ 0)
    (t : ℤ)
    (hv1 : padicValRat l b1 = padicValRat l g + t)
    (hvm : padicValRat l bm = padicValRat l g + (m : ℤ) * t)
    (hvq : padicValRat l q = 0) :
    padicValRat l ((b1 ^ m * g) / (bm * g ^ m * q)) = 0 := by
  rw [padicValRat.div (mul_ne_zero (pow_ne_zero _ h1) hg)
    (mul_ne_zero (mul_ne_zero hm (pow_ne_zero _ hg)) hq),
    padicValRat.mul (pow_ne_zero _ h1) hg,
    padicValRat.mul (mul_ne_zero hm (pow_ne_zero _ hg)) hq,
    padicValRat.mul hm (pow_ne_zero _ hg),
    padicValRat.pow, padicValRat.pow, hv1, hvm, hvq]
  ring
#print axioms rational_normalizer_unit
end RFH123V2
