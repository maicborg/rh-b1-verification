import Mathlib

open scoped BigOperators Pointwise

namespace RFH123V2

private def rowCombination {O V ι : Type*} [CommRing O] [AddCommGroup V]
    [Module O V] [Fintype ι] (family : ι → V) (A : Matrix ι ι O) (i : ι) : V :=
  ∑ j, A i j • family j

private theorem rowCombination_updateRow {O V ι : Type*} [CommRing O] [AddCommGroup V]
    [Module O V] [Fintype ι] [DecidableEq ι] (family : ι → V)
    (A : Matrix ι ι O) (i : ι) (c : ι → O) :
    rowCombination family (A.updateRow i (∑ j, c j • A j)) i =
      ∑ j, c j • rowCombination family A j := by
  simp only [rowCombination, Matrix.updateRow_self, Finset.sum_apply, Pi.smul_apply,
    Finset.sum_smul, Finset.smul_sum, smul_smul, smul_eq_mul]
  rw [Finset.sum_comm]

section Valuation

variable {K Γ₀ V ι : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
  [AddCommGroup V] [Module K V]
  (v : Valuation K Γ₀) [Module v.valuationSubring V] [IsScalarTower v.valuationSubring K V]

/-- Divide a nontrivial relation by a coefficient of maximal valuation to obtain an
integral relation with a coefficient equal to one. -/
private theorem integral_relation (w : ι → V) (S : Finset ι)
    (hdep : ¬ LinearIndepOn K w (S : Set ι)) :
    ∃ i ∈ S, ∃ c : ι → v.valuationSubring, c i = 1 ∧ ∑ j ∈ S, c j • w j = 0 := by
  classical
  have hex : ∃ a : ι → K, (∑ j ∈ S, a j • w j = 0) ∧ ∃ j ∈ S, a j ≠ 0 := by
    by_contra hn
    apply hdep
    apply linearIndepOn_finset_iff.mpr
    intro a ha j hj
    by_contra hne
    exact hn ⟨a, ha, j, hj, hne⟩
  obtain ⟨a, ha, j, hj, hne⟩ := hex
  obtain ⟨i, hi, hmax⟩ := S.exists_max_image (fun k => v (a k)) ⟨j, hj⟩
  have hpos : 0 < v (a i) := (v.pos_iff.mpr hne).trans_le (hmax j hj)
  have hai : a i ≠ 0 := v.pos_iff.mp hpos
  let c (k : ι) : v.valuationSubring :=
    if hk : k ∈ S then ⟨a k / a i, (v.mem_valuationSubring_iff _).mpr (by
      rw [v.map_div]
      exact (div_le_one₀ hpos).mpr (hmax k hk))⟩ else 0
  have hc (k : ι) (hk : k ∈ S) : (c k : K) = a k / a i := by
    simp [c, hk]
  refine ⟨i, hi, c, ?_, ?_⟩
  · apply Subtype.ext
    change (c i : K) = 1
    rw [hc i hi, div_self hai]
  · calc
      (∑ k ∈ S, c k • w k) = ∑ k ∈ S, (a k / a i) • w k := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [← hc k hk]
        exact (IsScalarTower.algebraMap_smul K (c k) (w k)).symm
      _ = (a i)⁻¹ • (∑ k ∈ S, a k • w k) := by
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [smul_smul, div_eq_mul_inv, mul_comm (a k)]
      _ = 0 := by rw [ha, smul_zero]

/-- A determinant-one row operation leaves a field-independent family of nonzero rows. -/
private theorem independent_row_compression [Fintype ι] [DecidableEq ι] (family : ι → V) :
    ∃ S : Finset ι, ∃ A : Matrix ι ι v.valuationSubring,
      A.det = 1 ∧ (∀ i ∉ S, rowCombination family A i = 0) ∧
        LinearIndepOn K (rowCombination family A) (S : Set ι) := by
  classical
  let P (n : ℕ) := ∃ S : Finset ι, S.card = n ∧ ∃ A : Matrix ι ι v.valuationSubring,
    A.det = 1 ∧ ∀ i ∉ S, rowCombination family A i = 0
  have hP : ∃ n, P n := ⟨(Finset.univ : Finset ι).card, Finset.univ, rfl, 1, Matrix.det_one, by simp⟩
  obtain ⟨S, hS, A, hA, hzero⟩ := Nat.find_spec hP
  refine ⟨S, A, hA, hzero, ?_⟩
  by_contra hdep
  obtain ⟨i, hi, c, hci, hrel⟩ := integral_relation v (rowCombination family A) S hdep
  let B := A.updateRow i (∑ j, c j • A j)
  have hB : B.det = 1 := by
    change (A.updateRow i (∑ j, c j • A j)).det = 1
    rw [Matrix.det_updateRow_sum, hci, one_smul, hA]
  have hzeroB (j : ι) (hj : j ∉ S.erase i) : rowCombination family B j = 0 := by
    by_cases hji : j = i
    · subst j
      change rowCombination family (A.updateRow i (∑ k, c k • A k)) i = 0
      rw [rowCombination_updateRow]
      have hsum : (∑ k ∈ S, c k • rowCombination family A k) =
          ∑ k, c k • rowCombination family A k := by
        apply Finset.sum_subset (Finset.subset_univ S)
        intro k _ hk
        rw [hzero k hk, smul_zero]
      exact hsum.symm.trans hrel
    · have hnot : j ∉ S := fun hjS => hj (Finset.mem_erase.mpr ⟨hji, hjS⟩)
      simpa only [B, rowCombination, Matrix.updateRow_ne hji] using hzero j hnot
  have hsmall : P (S.erase i).card := ⟨S.erase i, rfl, B, hB, hzeroB⟩
  exact (not_le_of_gt (Finset.card_erase_lt_of_mem hi)) (hS.trans_le (Nat.find_min' hP hsmall))

/-- The finite-family matrix witness in Alpöge's scalar `IndexDvd` condition.
Only the independent rows contribute powers of the scale to the determinant. -/
theorem scalar_index_dvd [Module.Finite K V] (M : Submodule v.valuationSubring V)
    (a : v.valuationSubring) (n : ℕ) (family : Fin n → V) (hf : ∀ i, family i ∈ M) :
    ∃ B : Matrix (Fin n) (Fin n) v.valuationSubring,
      B.det ∣ a ^ Module.finrank K V ∧ ∀ i, (∑ j, B i j • family j) ∈ a • M := by
  classical
  obtain ⟨S, A, hA, hzero, hindep⟩ := independent_row_compression v family
  have hcard : S.card ≤ Module.finrank K V := by
    have h : LinearIndependent K (fun i : S => rowCombination family A i) := hindep
    simpa using h.fintype_card_le_finrank
  let scale (i : Fin n) : v.valuationSubring := if i ∈ S then a else 1
  refine ⟨Matrix.diagonal scale * A, ?_, ?_⟩
  · have hprod : (∏ i, scale i) = a ^ S.card := by
      dsimp only [scale]
      rw [← Finset.prod_filter (s := Finset.univ) (fun i => i ∈ S) (fun _ => a)]
      have hfilter : Finset.univ.filter (fun i => i ∈ S) = S := by
        ext i
        simp
      rw [hfilter, Finset.prod_const]
    simpa only [Matrix.det_mul, Matrix.det_diagonal, hA, mul_one, hprod] using
      (pow_dvd_pow a hcard)
  · intro i
    simp only [Matrix.diagonal_mul, mul_smul, ← Finset.smul_sum]
    change scale i • rowCombination family A i ∈ a • M
    by_cases hi : i ∈ S
    · have hmem : rowCombination family A i ∈ M :=
        M.sum_mem fun j _ => M.smul_mem _ (hf j)
      rw [show scale i = a by simp [scale, hi]]
      exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨_, hmem, rfl⟩
    · rw [hzero i hi, smul_zero]
      exact (a • M).zero_mem

/-- Scalar index witness with the exponent and budget used by the nonsplit branch
of `Data.exists_indexDvd_Bmu_divisible`. -/
theorem scalar_index_dvd_with_budget [Module.Finite K V]
    (M : Submodule v.valuationSubring V) (p : v.valuationSubring) (s : ℕ)
    {loss : ℝ} (hs : (s : ℝ) ≤ 3 * loss) :
    ∃ l : ℕ, (l : ℝ) ≤ 3 * loss * Module.finrank K V ∧
      ∀ n : ℕ, ∀ family : Fin n → V, (∀ i, family i ∈ M) →
        ∃ B : Matrix (Fin n) (Fin n) v.valuationSubring,
          B.det ∣ p ^ l ∧ ∀ i, (∑ j, B i j • family j) ∈ (p ^ s) • M := by
  refine ⟨s * Module.finrank K V, ?_, ?_⟩
  · rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _)
  · intro n family hf
    simpa only [← pow_mul] using scalar_index_dvd v M (p ^ s) n family hf

#print axioms scalar_index_dvd
#print axioms scalar_index_dvd_with_budget

end Valuation

end RFH123V2
