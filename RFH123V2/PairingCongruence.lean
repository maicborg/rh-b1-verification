import Mathlib

namespace RFH123V2

/-- Subtracting the component in the image of a split frame preserves the
congruence given by a common matrix of constraints. -/
theorem pairing_residual_constraints {O α d h : Type*} [CommRing O]
    [Fintype α] [Fintype d] [DecidableEq d] (Q M : Matrix α d O)
    (R : Matrix d α O) (L : Matrix h α O) (g : O) (X Y : Matrix h d O)
    (hRQ : R * Q = 1) (hQ : L * Q = g • X) (hM : L * M = g • Y) :
    let P := M - Q * (R * M)
    R * P = 0 ∧ L * P = g • (Y - X * (R * M)) := by
  dsimp only
  constructor
  · rw [Matrix.mul_sub, ← Matrix.mul_assoc R Q (R * M), hRQ, Matrix.one_mul, sub_self]
  · rw [Matrix.mul_sub, ← Matrix.mul_assoc L Q (R * M), hQ, hM, Matrix.smul_mul, smul_sub]

private def stackRows {O i j d : Type*} (X : Matrix i d O) (Y : Matrix j d O) :
    Matrix (i ⊕ j) d O :=
  fun k l => Sum.elim (fun a => X a l) (fun b => Y b l) k

/-- If the constraint matrix has a left-invertible pivot block, a solution
modulo g is the product of a matrix on the free rows and its free row block,
up to an explicit multiple of g. -/
theorem pairing_congruence_of_unit_pivot {O i j d : Type*} [CommRing O]
    [Fintype i] [Fintype j] [DecidableEq i] [DecidableEq j]
    (A Ainv : Matrix i i O) (B : Matrix i j O) (P : Matrix (i ⊕ j) d O)
    (W : Matrix i d O) (g : O) (hInv : Ainv * A = 1)
    (h : A * P.submatrix Sum.inl id + B * P.submatrix Sum.inr id = g • W) :
    ∃ U : Matrix (i ⊕ j) j O, ∃ E : Matrix (i ⊕ j) d O,
      P = U * P.submatrix Sum.inr id + g • E := by
  let X := P.submatrix Sum.inl id
  let Y := P.submatrix Sum.inr id
  change A * X + B * Y = g • W at h
  have htop : X = (-(Ainv * B)) * Y + g • (Ainv * W) := by
    calc
      X = Ainv * (A * X + B * Y) - (Ainv * B) * Y := by
        rw [Matrix.mul_add, ← Matrix.mul_assoc Ainv A X, hInv, Matrix.one_mul,
          ← Matrix.mul_assoc Ainv B Y, add_sub_cancel_right]
      _ = _ := by
        rw [h, Matrix.mul_smul, Matrix.neg_mul, sub_eq_add_neg, add_comm]
  refine ⟨stackRows (-(Ainv * B)) (1 : Matrix j j O),
    stackRows (Ainv * W) (0 : Matrix j d O), ?_⟩
  ext k l
  cases k with
  | inl k =>
    change X k l = ((-(Ainv * B)) * Y) k l + g * (Ainv * W) k l
    exact congrFun (congrFun htop k) l
  | inr k =>
    change Y k l = ((1 : Matrix j j O) * Y) k l + g * 0
    rw [Matrix.one_mul, mul_zero, add_zero]

/-- If the constraint map is surjective, adding the frame coordinates
preserves surjectivity when the frame lands in its kernel. -/
theorem pairing_constraints_surjective {K V C D : Type*} [Semiring K]
    [AddCommGroup V] [AddCommGroup C] [AddCommGroup D]
    [Module K V] [Module K C] [Module K D]
    (L : V →ₗ[K] C) (R : V →ₗ[K] D) (Q : D →ₗ[K] V)
    (hL : Function.Surjective L) (hLQ : L.comp Q = 0)
    (hRQ : R.comp Q = LinearMap.id) : Function.Surjective (L.prod R) := by
  rintro ⟨c, d⟩
  obtain ⟨v, hv⟩ := hL c
  have hc : L (Q (d - R v)) = 0 := DFunLike.congr_fun hLQ _
  have hd : R (Q (d - R v)) = d - R v := DFunLike.congr_fun hRQ _
  refine ⟨v + Q (d - R v), Prod.ext ?_ ?_⟩
  · change L (v + Q (d - R v)) = c
    rw [map_add, hv, hc, add_zero]
  · change R (v + Q (d - R v)) = d
    rw [map_add, hd, add_comm, sub_add_cancel]

/-- A matrix which is onto over the residue field has a square column
submatrix with an integral left inverse. -/
theorem pairing_unit_pivot_of_residue_surjective {O i j : Type*}
    [CommRing O] [IsLocalRing O] [Fintype i] [Fintype j] [DecidableEq i]
    (J : Matrix i j O)
    (h : Function.Surjective (J.map (IsLocalRing.residue O)).mulVecLin) :
    ∃ e : i → j, Function.Injective e ∧
      ∃ U : Matrix i i O, U * J.submatrix id e = 1 := by
  let k := IsLocalRing.ResidueField O
  let A := J.map (IsLocalRing.residue O)
  have htop : LinearMap.range A.mulVecLin = ⊤ := LinearMap.range_eq_top.mpr h
  have hs : ⊤ ≤ Submodule.span k (Set.range A.col) := by
    simp only [← Matrix.range_mulVecLin, htop, le_refl]
  let b₀ := Module.Basis.ofSpan hs
  let std := Pi.basisFun k i
  let b := b₀.reindex (b₀.indexEquiv std)
  have hb (x : i) : b x ∈ Set.range A.col := by
    apply Module.Basis.ofSpan_subset hs
    refine ⟨(b₀.indexEquiv std).symm x, ?_⟩
    change b₀ _ = b x
    exact (Module.Basis.reindex_apply b₀ (b₀.indexEquiv std) x).symm
  choose e he using hb
  have he' : Function.Injective e := by
    intro x y hxy
    apply b.injective
    rw [← he x, ← he y, hxy]
  have hm : A.submatrix id e = std.toMatrix b := by
    ext x y
    change A x (e y) = std.repr (b y) x
    simp only [← he y, std, Pi.basisFun_repr, Matrix.col_apply]
  have hdet : (A.submatrix id e).det ≠ 0 := by
    rw [hm]
    exact Matrix.det_ne_zero_of_left_inverse (b.toMatrix_mul_toMatrix_flip std)
  let B : Matrix i i O := J.submatrix id e
  have hunit : IsUnit B.det := (IsLocalRing.residue_ne_zero_iff_isUnit B.det).mp (by
    rw [RingHom.map_det]
    change (A.submatrix id e).det ≠ 0
    exact hdet)
  exact ⟨e, he', B⁻¹, Matrix.nonsing_inv_mul B hunit⟩

#print axioms pairing_residual_constraints
#print axioms pairing_congruence_of_unit_pivot
#print axioms pairing_constraints_surjective
#print axioms pairing_unit_pivot_of_residue_surjective

end RFH123V2
