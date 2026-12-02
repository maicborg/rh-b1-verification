import OAI.NumberTheory.DirichletL.Detector.FinalAssemblyUnconditional
import Lib.Analytic.Landau.PolarLandau

-- The two original theorems must still be present, with their full statements.
#check OAI.SevenEighths.ProbeFinalAssemblyUnconditional.dirichlet_nonzero
#print axioms OAI.SevenEighths.ProbeFinalAssemblyUnconditional.dirichlet_nonzero
#check analyticAt_entireL
#print axioms analyticAt_entireL

namespace RFH123S
/-- QRH nonvanishing for the exact compact entireL, including the removable
principal pole. This is a theorem, not an imported axiom. -/
theorem entireL_ne_zero_qrh_v33 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (s : ℂ)
    (hs : (7/8:ℝ) < s.re) : entireL χ s ≠ 0 := by
  by_cases hc : χ = 1
  · subst χ
    by_cases h1 : s = 1
    · subst s
      exact entireL_ne_zero 1 (by norm_num)
    · have h := OAI.SevenEighths.ProbeFinalAssemblyUnconditional.dirichlet_nonzero
        q (NeZero.ne q) (1 : DirichletCharacter ℂ q) s hs (by simp [h1])
      rw [entireL]
      simpa [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne h1, h1] using
        mul_ne_zero (sub_ne_zero.mpr h1) h
  · have h := OAI.SevenEighths.ProbeFinalAssemblyUnconditional.dirichlet_nonzero
      q (NeZero.ne q) χ s hs (by simp [hc])
    simpa [entireL, hc] using h

-- Ascribe the exact interface consumed by the analytic producers.
#check (@entireL_ne_zero_qrh_v33 :
  ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    (7/8 : ℝ) < s.re → entireL χ s ≠ 0)
#print axioms entireL_ne_zero_qrh_v33
end RFH123S
