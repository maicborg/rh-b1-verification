import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
RH5: local row recovery, DOC-20261213-64d0b06cd1.
This verifies the arithmetic and geometric lemmas, not the full counting engine.
-/
namespace RH5.RowRecovery

theorem floor_gap {g s C i j : ℕ}
    (hs : 0 < s) (hC : C * s ≤ g) (hij : i < j) :
    i * g / s + C ≤ j * g / s := by
  apply (Nat.le_div_iff_mul_le hs).2
  calc
    (i * g / s + C) * s = i * g / s * s + C * s := Nat.add_mul _ _ _
    _ ≤ i * g + g := Nat.add_le_add (Nat.div_mul_le_self _ _) hC
    _ = (i + 1) * g := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ j * g := Nat.mul_le_mul_right g (by omega)

def colour (g C a : ℕ) : ℕ := (g - 1 - a) / C

theorem colour_separated {g C a c : ℕ} (hC : 0 < C)
    (hc : c < g) (hgap : a + C ≤ c) :
    colour g C a ≠ colour g C c := by
  intro he
  unfold colour at he
  have h : (g - 1 - c) + C ≤ g - 1 - a := by omega
  have hm : ((g - 1 - c) / C + 1) * C ≤ g - 1 - a := by
    calc
      ((g - 1 - c) / C + 1) * C = (g - 1 - c) / C * C + C := by
        rw [Nat.add_mul, Nat.one_mul]
      _ ≤ (g - 1 - c) + C := Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
      _ ≤ g - 1 - a := h
  have ht := (Nat.le_div_iff_mul_le hC).2 hm
  omega

theorem stage_distinct {g s C i j : ℕ} (hg : 0 < g) (hs : 0 < s)
    (hC : 0 < C) (hsize : C * s ≤ g) (hij : i < j) (hj : j < s) :
    colour g C (i * g / s) ≠ colour g C (j * g / s) := by
  apply colour_separated hC
  · apply (Nat.div_lt_iff_lt_mul hs).2
    calc
      j * g < s * g := Nat.mul_lt_mul_of_pos_right hj hg
      _ = g * s := Nat.mul_comm _ _
  · exact floor_gap hs hsize hij

theorem recover {R : Type*} [CommRing R] (a v z x : R)
    (ha : a * v = 1) :
    v * ((z + a * x) - z) = x := by
  calc
    v * ((z + a * x) - z) = (a * v) * x := by ring
    _ = x := by rw [ha, one_mul]

theorem row_unique {R : Type*} [CommRing R] (a v z x y : R)
    (ha : a * v = 1) (h : z + a * x = z + a * y) : x = y := by
  calc
    x = v * ((z + a * x) - z) := (recover a v z x ha).symm
    _ = v * ((z + a * y) - z) := by rw [h]
    _ = y := recover a v z y ha

theorem fermat_pow_neg_one (j : ℕ) :
    (2 : ZMod (2 ^ (j + 1) + 1)) ^ (j + 1) = -1 := by
  have h : (2 : ZMod (2 ^ (j + 1) + 1)) ^ (j + 1) + 1 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
      (ZMod.natCast_self (2 ^ (j + 1) + 1))
  calc
    (2 : ZMod (2 ^ (j + 1) + 1)) ^ (j + 1) =
        ((2 : ZMod (2 ^ (j + 1) + 1)) ^ (j + 1) + 1) - 1 := by ring
    _ = -1 := by rw [h, zero_sub]

theorem fermat_two_inverse (j : ℕ) :
    (2 : ZMod (2 ^ (j + 1) + 1)) * (-((2 : ZMod (2 ^ (j + 1) + 1)) ^ j)) = 1 := by
  calc
    (2 : ZMod (2 ^ (j + 1) + 1)) * (-((2 : ZMod (2 ^ (j + 1) + 1)) ^ j)) =
        -((2 : ZMod (2 ^ (j + 1) + 1)) ^ (j + 1)) := by rw [pow_succ]; ring
    _ = 1 := by rw [fermat_pow_neg_one, neg_neg]

theorem fermat_coefficient_inverse (j k : ℕ) :
    (2 : ZMod (2 ^ (j + 1) + 1)) ^ k *
      (-((2 : ZMod (2 ^ (j + 1) + 1)) ^ j)) ^ k = 1 := by
  rw [← mul_pow, fermat_two_inverse, one_pow]

theorem fermat_limb_unique (j k x y : ℕ)
    (hx : x < 2 ^ (j + 1) + 1) (hy : y < 2 ^ (j + 1) + 1)
    (z : ZMod (2 ^ (j + 1) + 1))
    (h : z + 2 ^ k * (x : ZMod (2 ^ (j + 1) + 1)) =
         z + 2 ^ k * (y : ZMod (2 ^ (j + 1) + 1))) : x = y := by
  have he : (x : ZMod (2 ^ (j + 1) + 1)) = (y : ZMod (2 ^ (j + 1) + 1)) :=
    row_unique _ _ _ _ _ (fermat_coefficient_inverse j k) h
  have hm := (ZMod.natCast_eq_natCast_iff' x y (2 ^ (j + 1) + 1)).1 he
  simpa only [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using hm

-- Explicit composite Fermat modulus regression: no field hypothesis.
example (x y : ℕ) (hx : x < 2^32+1) (hy : y < 2^32+1)
    (h : (17 : ZMod (2^32+1)) + 2^19 * x =
         (17 : ZMod (2^32+1)) + 2^19 * y) : x = y :=
  fermat_limb_unique 31 19 x y hx hy 17 h

#print axioms stage_distinct
#print axioms recover
#print axioms fermat_coefficient_inverse
#print axioms fermat_limb_unique

end RH5.RowRecovery


namespace RH5.RowRecovery

/- Exact formulas for the row and its logical endpoints, isolated from the
   upstream descriptor. No assumption that the Fermat modulus is prime. -/
def cluster (g s i : ℕ) : ℕ := i * g / s

theorem stage_inj {g C s i j : ℕ} (hg : 0 < g) (hs : 0 < s)
    (hC : 0 < C) (hsize : C*s ≤ g) (hi : i < s) (hj : j < s)
    (he : colour g C (cluster g s i) = colour g C (cluster g s j)) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim ((stage_distinct hg hs hC hsize h hj) he)
  · exact h
  · exact False.elim ((stage_distinct hg hs hC hsize h hi) he.symm)

-- The endpoint relocation is the exact lohi rule in Factoring/Params.lean.
def endpoints (g a c : ℕ) : ℕ × ℕ :=
  if a < c then (a,c) else if c < a then (c,a)
  else if a+1 < g then (a,a+1) else (0,a)

def crosses (g C a c : ℕ) : Prop :=
  colour g C (endpoints g a c).1 ≠ colour g C (endpoints g a c).2

theorem crosses_of_distinct {g C a c : ℕ}
    (h : colour g C a ≠ colour g C c) : crosses g C a c := by
  rcases lt_trichotomy a c with hlt | he | hgt
  · simpa [crosses, endpoints, hlt] using h
  · exact False.elim (h (congrArg (colour g C) he))
  · simpa [crosses, endpoints, show ¬ a < c by omega, hgt] using Ne.symm h

theorem same_colour_of_not_crosses {g C a c : ℕ}
    (h : ¬ crosses g C a c) : colour g C a = colour g C c := by
  by_contra hn
  exact h (crosses_of_distinct hn)

-- Blocks.enc [2,t] [sigma,s] = sigma + 2*s.
def colCluster (g t sigma s : ℕ) := cluster g (2*t) (sigma+2*s)

theorem two_frequency_boundary {g C t sigma a G : ℕ}
    (hg : 0 < g) (hC : 0 < C) (ht : 2 ≤ t) (hσ : sigma < 2)
    (hsize : C*(2*t) ≤ g) (ha : colour g C a = G) :
    ∃ s, s < 2 ∧ s < t ∧ crosses g C a (colCluster g t sigma s) := by
  have hn : colour g C (colCluster g t sigma 0) ≠
      colour g C (colCluster g t sigma 1) := by
    unfold colCluster cluster
    apply stage_distinct hg (by omega) hC hsize
    · omega
    · omega
  by_cases h0 : colour g C (colCluster g t sigma 0) = G
  · refine ⟨1, by omega, by omega, crosses_of_distinct ?_⟩
    intro he
    exact hn (h0.trans (ha.symm.trans he))
  · refine ⟨0, by omega, by omega, crosses_of_distinct ?_⟩
    intro he
    exact h0 (he.symm.trans ha)

def sumRow (m l : ℕ) (e x : ℕ → ℕ) : ZMod m :=
  ((List.range l).map fun i => (2 : ZMod m)^e i * (x i : ZMod m)).sum

theorem sumRow_succ (m l : ℕ) (e x : ℕ → ℕ) :
    sumRow m (l+1) e x = sumRow m l e x +
      (2 : ZMod m)^e l * (x l : ZMod m) := by
  simp [sumRow, List.range_succ, List.map_append, List.sum_append]

theorem sumRow_congr {m l : ℕ} (e x y : ℕ → ℕ)
    (h : ∀ i < l, x i = y i) : sumRow m l e x = sumRow m l e y := by
  unfold sumRow
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  rw [h i (List.mem_range.1 hi)]

theorem sumRow_one_difference {m l u : ℕ} (e x y : ℕ → ℕ)
    (hu : u < l) (h : ∀ i < l, i ≠ u → x i = y i) :
    sumRow m l e x - sumRow m l e y =
      (2 : ZMod m)^e u * ((x u : ZMod m) - (y u : ZMod m)) := by
  induction l with
  | zero => omega
  | succ l ih =>
    rw [sumRow_succ, sumRow_succ]
    by_cases he : u = l
    · subst u
      rw [sumRow_congr e x y (fun i hi => h i (by omega) (by omega))]
      ring
    · rw [h l (by omega) (Ne.symm he)]
      calc
        _ = sumRow m l e x - sumRow m l e y := by ring
        _ = _ := ih (by omega) (fun i hi hn => h i (by omega) hn)

-- Natural-number row check, with the exponent-table lookup reduced mod t.
def rowExponent (J t s i : ℕ) := (2*(J+1)/t) * ((i*s)%t)
def natRow (J l t s : ℕ) (x : ℕ → ℕ) : ℕ :=
  ((List.range l).map fun i => x i * 2^rowExponent J t s i).sum %
    (2^(J+1)+1)

theorem cast_map_sum (m : ℕ) (f : ℕ → ℕ) (xs : List ℕ) :
    ((xs.map f).sum : ZMod m) = (xs.map fun i => (f i : ZMod m)).sum := by
  induction xs with
  | nil => simp
  | cons i xs ih => simp [List.map_cons, List.sum_cons, Nat.cast_add, ih]

theorem natRow_cast (J l t s : ℕ) (x : ℕ → ℕ) :
    (natRow J l t s x : ZMod (2^(J+1)+1)) =
      sumRow (2^(J+1)+1) l (rowExponent J t s) x := by
  unfold natRow sumRow
  rw [ZMod.natCast_mod, cast_map_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_comm _ _

theorem natRow_unique {J l t s u : ℕ} (x y : ℕ → ℕ)
    (hu : u < l) (hx : x u < 2^(J+1)+1) (hy : y u < 2^(J+1)+1)
    (hother : ∀ i < l, i ≠ u → x i = y i)
    (he : natRow J l t s x = natRow J l t s y) : x u = y u := by
  have he' : sumRow (2^(J+1)+1) l (rowExponent J t s) x =
      sumRow (2^(J+1)+1) l (rowExponent J t s) y := by
    rw [← natRow_cast, ← natRow_cast, he]
  have hdiff := sumRow_one_difference (m := 2^(J+1)+1)
    (rowExponent J t s) x y hu hother
  rw [he', sub_self] at hdiff
  apply fermat_limb_unique J (rowExponent J t s u) (x u) (y u) hx hy 0
  simp only [zero_add]
  calc
    (2 : ZMod (2^(J+1)+1)) ^ rowExponent J t s u * (x u : ZMod (2^(J+1)+1)) =
      (2 : ZMod (2^(J+1)+1)) ^ rowExponent J t s u * (y u : ZMod (2^(J+1)+1)) +
      (2 : ZMod (2^(J+1)+1)) ^ rowExponent J t s u *
        ((x u : ZMod (2^(J+1)+1)) - (y u : ZMod (2^(J+1)+1))) := by ring
    _ = _ := by rw [← hdiff, add_zero]

-- cellR for a valid variable operand; out-of-level copies are zero.
def limbIndex (l i2 i : ℕ) := i+l*i2
def copyCluster (g vsize l i2 i : ℕ) :=
  if limbIndex l i2 i < vsize then cluster g vsize (limbIndex l i2 i)
  else cluster g (l*l) (limbIndex l i2 i)

theorem covered_limb_unique
    {g C vsize l t sigma i2 u J a G : ℕ}
    (X Y R S A B : ℕ → ℕ)
    (hg : 0 < g) (hC : 0 < C) (hl : 0 < l)
    (ht : 2 ≤ t) (hσ : sigma < 2)
    (hsize : C*vsize ≤ g) (hcols : C*(2*t) ≤ g)
    (hu : u < l) (huv : limbIndex l i2 u < vsize)
    (hG : colour g C (cluster g vsize (limbIndex l i2 u)) = G)
    (hx : X (limbIndex l i2 u) < 2^(J+1)+1)
    (hy : Y (limbIndex l i2 u) < 2^(J+1)+1)
    (hcopyX : ∀ i < l, colour g C (copyCluster g vsize l i2 i) = G →
      R i = if limbIndex l i2 i < vsize then X (limbIndex l i2 i) else 0)
    (hcopyY : ∀ i < l, colour g C (copyCluster g vsize l i2 i) = G →
      S i = if limbIndex l i2 i < vsize then Y (limbIndex l i2 i) else 0)
    (hrowX : colour g C a = G → ∀ s < t, A s = natRow J l t s R)
    (hrowY : colour g C a = G → ∀ s < t, B s = natRow J l t s S)
    (hRb : ∀ i < l, crosses g C (copyCluster g vsize l i2 i) a → R i = S i)
    (hAb : ∀ s < t, crosses g C a (colCluster g t sigma s) → A s = B s) :
    X (limbIndex l i2 u) = Y (limbIndex l i2 u) := by
  have hcu : colour g C (copyCluster g vsize l i2 u) = G := by
    simpa [copyCluster, huv] using hG
  have hru : R u = X (limbIndex l i2 u) := by
    simpa [huv] using hcopyX u hu hcu
  have hsu : S u = Y (limbIndex l i2 u) := by
    simpa [huv] using hcopyY u hu hcu
  by_cases hb : crosses g C (copyCluster g vsize l i2 u) a
  · exact hru.symm.trans ((hRb u hu hb).trans hsu)
  · have ha : colour g C a = G :=
      (same_colour_of_not_crosses hb).symm.trans hcu
    have hother : ∀ i < l, i ≠ u → R i = S i := by
      intro i hi hne
      by_cases hc : crosses g C (copyCluster g vsize l i2 i) a
      · exact hRb i hi hc
      · have hcG := (same_colour_of_not_crosses hc).trans ha
        by_cases hiv : limbIndex l i2 i < vsize
        · have hci : colour g C (cluster g vsize (limbIndex l i2 i)) = G := by
            simpa [copyCluster, hiv] using hcG
          have he := stage_inj hg (by omega : 0 < vsize) hC hsize hiv huv
            (hci.trans hG.symm)
          unfold limbIndex at he
          exact False.elim (hne (by omega))
        · have hr : R i = 0 := by simpa [hiv] using hcopyX i hi hcG
          have hs : S i = 0 := by simpa [hiv] using hcopyY i hi hcG
          exact hr.trans hs.symm
    obtain ⟨s, hs2, hst, hcross⟩ := two_frequency_boundary hg hC ht hσ hcols ha
    have he := (hrowX ha s hst).symm.trans ((hAb s hst hcross).trans (hrowY ha s hst))
    have hr := natRow_unique R S hu (hru.symm ▸ hx) (hsu.symm ▸ hy) hother he
    exact hru.symm.trans (hr.trans hsu)

#print axioms two_frequency_boundary
#print axioms natRow_unique
#print axioms covered_limb_unique

end RH5.RowRecovery

