import Mathlib

/-! RFH 123 V2: elementary budget interface from the paper derivation.
This is not a producer of the hypotheses, nor a proof of RH. -/

namespace RFH123V2

/-- Eliminate the common height term with a controlled dimension deficit.
The geometric inputs remain explicit hypotheses. -/
theorem budget_of_deficit
    (d n m rem H V delta E L I K rho : ℝ)
    (hd : 0 < d)
    (hdef0 : 0 ≤ d - n)
    (hdef : d - n ≤ rho * d)
    (hK : 0 ≤ K)
    (hneg : -(H - m * rem + L) ≤ K)
    (hC : d * (H - E) ≤ V + 2 * delta)
    (hV : V ≤ n * (H - m * rem + L))
    (hI : delta ≤ d * I) :
    m * rem ≤ E + L + rho * K + 2 * I := by
  have hmul : (d - n) * (-(H - m * rem + L)) ≤ (rho * d) * K :=
    calc
      _ ≤ (d - n) * K := mul_le_mul_of_nonneg_left hneg hdef0
      _ ≤ _ := mul_le_mul_of_nonneg_right hdef hK
  have hjoin : d * (H - E) ≤ n * (H - m * rem + L) + 2 * (d * I) := by
    linarith only [hC, hV, hI]
  have htotal : d * (m * rem) ≤ d * (E + L + rho * K + 2 * I) := by
    nlinarith only [hjoin, hmul]
  by_contra hn
  have hlt : E + L + rho * K + 2 * I < m * rem := lt_of_not_ge hn
  exact (not_lt_of_ge htotal) (mul_lt_mul_of_pos_left hlt hd)

#print axioms budget_of_deficit
end RFH123V2
