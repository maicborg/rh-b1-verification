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

