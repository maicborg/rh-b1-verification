import RFH123S.PrimeErrorAssembly
import RFH123S.UniformErrorSeal

namespace RFH123S

/-- The arithmetic and analytic assemblies use the same zero-free input. -/
theorem rh_of_qrh_halfplane
    (hqrh : ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      (7/8:ℝ) < s.re → entireL χ s ≠ 0) : RiemannZetaZerosOnLine :=
  rh_of_uniformPrimeError (uniformPrimeError_of_qrh hqrh)

#print axioms rh_of_qrh_halfplane
end RFH123S
