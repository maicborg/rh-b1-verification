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

#print axioms pairing_residual_constraints
#print axioms pairing_congruence_of_unit_pivot

end RFH123V2
