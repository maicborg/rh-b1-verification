import Mathlib
namespace RFH123V2

/-- Additive valuation cancellation for the Levi factors of the local
normalizer in Bomba II. The parabolic valuation formula and the
residue-characteristic unit are explicit inputs. -/
theorem local_normalizer_valuation
    (g t b1 bm q : ℤ) (m : ℕ)
    (h1 : b1 = g + t)
    (hm : bm = g + (m : ℤ) * t)
    (hq : q = 0) :
    (m : ℤ) * b1 + (1 - (m : ℤ)) * g - bm - q = 0 := by
  rw [h1, hm, hq]
  ring

#print axioms local_normalizer_valuation
end RFH123V2
