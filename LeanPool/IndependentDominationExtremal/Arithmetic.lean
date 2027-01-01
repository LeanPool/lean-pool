/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import Std

/-!
Arithmetic for the independent domination bound. The count D is directed,
so each unordered edge contributes twice. The proof uses no division.
-/

namespace MaxInd

private theorem gapIdentity (r m d D Q : Int) :
    D * ((r-m)*(r-m)) * (3*(r+m) - 128*Q) =
        (r*d + m*(r-d)) * ((r-5*m)*(r-5*m)) * (3*r-5*m)
      + 32*m * (r*r - 2*(r*d + m*(r-d))) * (m*(r-2*m) + (r-m)*d)
      + ((r-m)*(r-m)) * (3*(r+m)*(D-(r*d + m*(r-d)))
                         + 64*(m*(d*d) - 2*D*Q)) := by
  grind

private theorem diffIdentity (r m d : Int) :
    (r-m)*(r-d) = r*r - (r*d + m*(r-d)) := by
  grind

private theorem linearIdentity (r m d : Int) :
    r*(r-2*m) = r*r - 2*(r*d + m*(r-d)) + 2*((r-m)*d) := by
  grind

private theorem massIdentity (r m d : Int) :
    r*d + m*(r-d) = m*r + (r-m)*d := by
  grind

private theorem sqNonneg (x : Int) : 0 ≤ x*x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

private theorem sqPositive (x : Int) (hx : x ≠ 0) : 0 < x*x := by
  by_cases h : 0 < x
  · exact Int.mul_pos h h
  · have hn : x < 0 := by omega
    exact Int.mul_pos_of_neg_of_neg hn hn

private theorem sharpIntAux (r m d D Q : Int)
    (hr : 2 ≤ r) (hm : 1 ≤ m) (hd : 0 ≤ d) (hdr : d ≤ r) (he : 0 < D)
    (ha : r*d + m*(r-d) ≤ D) (hb : 2*D ≤ r*r) (hc : 2*D*Q ≤ m*(d*d)) :
    128*Q ≤ 3*(r+m) ∧ (128*Q = 3*(r+m) → r = 5*m) := by
  have hrp : 0 < r := by omega
  have hmp : 0 < m := by omega
  have hrd : 0 ≤ r-d := by omega
  have hp : 0 < r-m := by
    by_cases h : r-m ≤ 0
    · have hn := Int.mul_nonpos_of_nonpos_of_nonneg h hrd
      have hdiff := diffIdentity r m d
      omega
    · omega
  have hpd := Int.mul_nonneg (Int.le_of_lt hp) hd
  have h2 : 0 ≤ r-2*m := by
    have hid := linearIdentity r m d
    have hz : 0 ≤ r*(r-2*m) := by omega
    exact Int.nonneg_of_mul_nonneg_right hz hrp
  have hmass : 0 < r*d + m*(r-d) := by
    rw [massIdentity]
    exact Int.add_pos_of_pos_of_nonneg (Int.mul_pos hmp hrp) hpd
  have hcoef : 0 < 3*r-5*m := by omega
  have hmid : 0 ≤ 32*m * (r*r - 2*(r*d + m*(r-d))) * (m*(r-2*m) + (r-m)*d) := by
    exact Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega))
      (Int.add_nonneg (Int.mul_nonneg (Int.le_of_lt hmp) h2) hpd)
  have hlast : 0 ≤ ((r-m)*(r-m)) * (3*(r+m)*(D-(r*d + m*(r-d)))
                                    + 64*(m*(d*d) - 2*D*Q)) := by
    exact Int.mul_nonneg (sqNonneg _)
      (Int.add_nonneg (Int.mul_nonneg (by omega) (by omega))
        (Int.mul_nonneg (by omega) (by omega)))
  constructor
  · have hprod : 0 ≤ D * ((r-m)*(r-m)) * (3*(r+m) - 128*Q) := by
      rw [gapIdentity]
      refine Int.add_nonneg (Int.add_nonneg ?_ hmid) hlast
      exact Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt hmass) (sqNonneg _))
        (Int.le_of_lt hcoef)
    have hsign := Int.nonneg_of_mul_nonneg_right hprod
      (Int.mul_pos he (Int.mul_pos hp hp))
    omega
  · intro heq
    by_cases h : r = 5*m
    · exact h
    · have hs := sqPositive (r-5*m) (by omega)
      have hprod : 0 < D * ((r-m)*(r-m)) * (3*(r+m) - 128*Q) := by
        rw [gapIdentity]
        exact Int.add_pos_of_pos_of_nonneg
          (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (Int.mul_pos hmass hs) hcoef) hmid)
          hlast
      have hzero : 3*(r+m) - 128*Q = 0 := by omega
      rw [hzero, Int.mul_zero] at hprod
      omega

private theorem sharpNatAux (r m d D Q : Nat)
    (hr : 2 ≤ r) (hm : 1 ≤ m) (hd : d ≤ r) (he : 0 < D)
    (ha : r*d + m*(r-d) ≤ D) (hb : 2*D ≤ r*r) (hc : 2*D*Q ≤ m*(d*d)) :
    128*Q ≤ 3*(r+m) ∧ (128*Q = 3*(r+m) → r = 5*m) := by
  have a := Int.ofNat_le.mpr ha
  have b := Int.ofNat_le.mpr hb
  have c := Int.ofNat_le.mpr hc
  simp only [Int.natCast_mul, Int.natCast_add, Int.ofNat_sub hd] at a
  simp only [Int.natCast_mul, Int.cast_ofNat_Int] at b c
  have h := sharpIntAux r m d D Q (by omega) (by omega) (by omega)
    (by omega) (by omega) a b c
  constructor
  · apply Int.ofNat_le.mp
    simp only [Int.natCast_mul, Int.natCast_add, Int.cast_ofNat_Int]
    exact h.1
  · intro heq
    have e := Int.ofNat_inj.mpr heq
    simp only [Int.natCast_mul, Int.natCast_add, Int.cast_ofNat_Int] at e
    apply Int.ofNat_inj.mp
    simp only [Int.natCast_mul, Int.cast_ofNat_Int]
    exact h.2 e

/-- The sharp numerical bound from the directed edge counts. -/
public theorem sharpNat (r m d D Q : Nat)
    (hr : 2 ≤ r) (hm : 1 ≤ m) (hd : d ≤ r) (he : 0 < D)
    (ha : r*d + m*(r-d) ≤ D) (hb : 2*D ≤ r*r) (hc : 2*D*Q ≤ m*(d*d)) :
    128*Q ≤ 3*(r+m) :=
  (sharpNatAux r m d D Q hr hm hd he ha hb hc).1

/-- Equality forces the ratio of the two vertex classes. -/
public theorem sharpNat_eq (r m d D Q : Nat)
    (hr : 2 ≤ r) (hm : 1 ≤ m) (hd : d ≤ r) (he : 0 < D)
    (ha : r*d + m*(r-d) ≤ D) (hb : 2*D ≤ r*r) (hc : 2*D*Q ≤ m*(d*d))
    (heq : 128*Q = 3*(r+m)) : r = 5*m :=
  (sharpNatAux r m d D Q hr hm hd he ha hb hc).2 heq

end MaxInd
