/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Word.AdjacentMass

/-! # Positions and lengths of intersections of marked intervals -/

@[expose] public section

namespace Burnside495

/-- Length of the intersection of two half-open intervals of letter positions. -/
def intersection (a b x y : ℕ) : ℕ := min b y - max a x

/-- The two inner pieces of marks crossing a common seam are disjoint
subintervals of their mutual overlap when the endpoints have matching order. -/
theorem crossing_parts_le_overlap {a b c d x y z : ℕ}
    (ha : a ≤ c) (hb : b ≤ d) (hc : c ≤ y) (hy : y ≤ b) :
    intersection a b y z + intersection c d x y ≤ intersection a b c d := by
  unfold intersection
  rw [min_eq_left hb, max_eq_right ha]
  omega

/-- In a family of three marks the middle mark must extend to both ends of the
paired pieces. Otherwise it shares sixteen periods beyond one end with the
exterior mark on that side. -/
theorem central_spans_pair {a b c d e f x y z p q s : ℕ}
    (hxy : x ≤ y) (hyz : y ≤ z)
    (hab : x < b) (hby : b ≤ y) (hcy : c < y) (hyd : y < d)
    (hye : y ≤ e) (hez : e < z)
    (hA : 47 * p ≤ b - a) (hB : 47 * q ≤ d - c) (hC : 47 * s ≤ f - e)
    (hal : intersection a b x y < 15 * p) (hbl : intersection c d x y < 15 * q)
    (hbr : intersection c d y z < 15 * q) (hcr : intersection e f y z < 15 * s)
    (hABp : intersection a b c d < 16 * p) (hABq : intersection a b c d < 16 * q)
    (hBCq : intersection c d e f < 16 * q) (hBCs : intersection c d e f < 16 * s) :
    c ≤ x ∧ z ≤ d := by
  have hax : a ≤ x := by
    by_contra! h
    unfold intersection at hal
    rw [min_eq_left hby, max_eq_left h.le] at hal
    omega
  have hzf : z ≤ f := by
    by_contra! h
    unfold intersection at hcr
    rw [min_eq_left h.le, max_eq_left hye] at hcr
    omega
  have had : b ≤ d := hby.trans hyd.le
  have hce : c ≤ e := hcy.le.trans hye
  simp only [intersection, min_eq_left hby, max_eq_right hax, min_eq_right hzf,
    max_eq_left hye, min_eq_right hyd.le, max_eq_right hcy.le, min_eq_left had,
    max_eq_right hce] at hal hbl hbr hcr hABp hABq hBCq hBCs
  constructor
  · by_contra! h
    rw [max_eq_left h.le] at hbl
    have hzd : z ≤ d := by
      by_contra! hh
      rw [min_eq_left hh.le] at hbr
      omega
    rw [min_eq_right hzd] at hbr
    rcases le_total d f with hdf | hfd
    · rw [min_eq_left hdf] at hBCq
      omega
    · rw [min_eq_right hfd] at hBCs
      omega
  · by_contra! h
    rw [min_eq_left h.le] at hbr
    have hcx : c ≤ x := by
      by_contra! hh
      rw [max_eq_left hh.le] at hbl
      omega
    rw [max_eq_right hcx] at hbl
    rcases le_total a c with hac | hca
    · rw [max_eq_right hac] at hABq
      omega
    · rw [max_eq_left hca] at hABp
      omega

/-- For the three-mark configuration classify all charges using the actual
letter positions and the two overlap bounds available for each pair. -/
theorem three_mark_mass {a b c d e f x y z p q s : ℕ}
    (ha : a ≤ c) (hf : d ≤ f) (hxy : x ≤ y) (hyz : y ≤ z)
    (hab : x < b) (hby : b ≤ y) (hcy : c < y) (hyd : y < d)
    (hye : y ≤ e) (hez : e < z) (hp : 0 < p) (hq : 0 < q) (hs : 0 < s)
    (hA : 47 * p ≤ b - a) (hB : 47 * q ≤ d - c) (hC : 47 * s ≤ f - e)
    (hal : intersection a b x y < 15 * p) (hbl : intersection c d x y < 15 * q)
    (hbr : intersection c d y z < 15 * q) (hcr : intersection e f y z < 15 * s)
    (hABp : intersection a b c d < 16 * p) (hABq : intersection a b c d < 16 * q)
    (hBCq : intersection c d e f < 16 * q) (hBCs : intersection c d e f < 16 * s) :
    (intersection a b x y : ℚ) / p +
      ((intersection c d x y : ℚ) + intersection c d y z) / q +
      (intersection e f y z : ℚ) / s ≤ 45 := by
  obtain ⟨hcx, hzd⟩ := central_spans_pair hxy hyz hab hby hcy hyd hye hez hA hB hC
    hal hbl hbr hcr hABp hABq hBCq hBCs
  have hleft : intersection a b x y + (x - c) = intersection a b c d := by
    unfold intersection
    omega
  have hright : (d - z) + intersection e f y z = intersection c d e f := by
    unfold intersection
    omega
  have hwhole : x - c + (intersection c d x y + intersection c d y z) + (d - z) = d - c := by
    unfold intersection
    omega
  apply three_crossing_charge (l := ((x - c : ℕ) : ℚ)) (r := ((d - z : ℕ) : ℚ))
    (Nat.cast_nonneg' _) (Nat.cast_nonneg' _) (Nat.cast_nonneg' _) (Nat.cast_nonneg' _)
    (Nat.cast_pos'.mpr hp) (Nat.cast_pos'.mpr hq) (Nat.cast_pos'.mpr hs)
  · exact_mod_cast hleft.le.trans hABp.le
  · exact_mod_cast hleft.le.trans hABq.le
  · exact_mod_cast hright.le.trans hBCq.le
  · exact_mod_cast hright.le.trans hBCs.le
  · apply (div_le_iff₀ (Nat.cast_pos'.mpr hq)).mpr
    exact_mod_cast hbl.le
  · apply (div_le_iff₀ (Nat.cast_pos'.mpr hq)).mpr
    exact_mod_cast hbr.le
  · apply (le_div_iff₀ (Nat.cast_pos'.mpr hq)).mpr
    exact_mod_cast hB.trans hwhole.ge

end Burnside495
