/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring

/-!
# Finite Fock matrices for C174

A configuration records the occupation of each ordered mode. Matrices act on
configuration columns. The sign of a ladder entry is the product of the
occupation signs at modes preceding the toggled mode.
-/

open scoped BigOperators Matrix

@[expose] public section

namespace C174Fock

/-- The occupation-bit configurations in the full momentum Fock basis. -/
abbrev Config (N : ℕ) := Fin N → Bool
/-- The complex matrix algebra on the full Fock basis. -/
abbrev Op (N : ℕ) := Matrix (Config N) (Config N) ℂ

variable {N : ℕ}

/-- Toggle the occupation bit of one ordered mode. -/
def flip (i : Fin N) (q : Config N) : Config N :=
  fun k => if k = i then !q k else q k

@[simp] theorem flip_apply_self (i : Fin N) (q : Config N) :
    flip i q i = !q i := by
  simp [flip]

theorem flip_apply_of_ne {k i : Fin N} (h : k ≠ i) (q : Config N) :
    flip i q k = q k := by
  simp [flip, h]

@[simp] theorem flip_flip (i : Fin N) (q : Config N) : flip i (flip i q) = q := by
  funext k
  by_cases h : k = i <;> simp [flip, h]

theorem flip_comm_of_ne {i j : Fin N} (h : i ≠ j) (q : Config N) :
    flip i (flip j q) = flip j (flip i q) := by
  funext k
  by_cases hi : k = i <;> by_cases hj : k = j <;> simp [flip, hi, hj, h, Ne.symm h]

/-- The parity sign of one occupation bit. -/
def bitSign (b : Bool) : ℂ := if b = true then -1 else 1

private theorem bitSign_not (b : Bool) : bitSign (!b) = -bitSign b := by
  cases b <;> simp [bitSign]

private theorem bitSign_mul_self (b : Bool) : bitSign b * bitSign b = 1 := by
  cases b <;> simp [bitSign]

private theorem star_bitSign (b : Bool) : star (bitSign b) = bitSign b := by
  cases b <;> simp [bitSign]

/-- The Jordan–Wigner sign from all modes preceding the toggled mode. -/
def jwSign (i : Fin N) (q : Config N) : ℂ :=
  ∏ k : Fin N, if k < i then bitSign (q k) else 1

private theorem signProduct_flip (mask : Fin N → Prop) [DecidablePred mask]
    (j : Fin N) (q : Config N) :
    (∏ k : Fin N, if mask k then bitSign (flip j q k) else 1) =
      if mask j then -(∏ k : Fin N, if mask k then bitSign (q k) else 1)
      else ∏ k : Fin N, if mask k then bitSign (q k) else 1 := by
  by_cases hm : mask j
  · rw [ite_eq_left hm]
    calc
      (∏ k : Fin N, if mask k then bitSign (flip j q k) else 1) =
          ∏ k : Fin N,
            (if k = j then (-1 : ℂ) else 1) * (if mask k then bitSign (q k) else 1) := by
        apply Finset.prod_congr rfl
        intro k _
        by_cases hk : k = j
        · subst k
          simp [hm, bitSign_not]
        · simp [hk, flip_apply_of_ne hk]
      _ = _ := by rw [Finset.prod_mul_distrib]; simp
  · rw [ite_eq_right hm]
    apply Finset.prod_congr rfl
    intro k _
    by_cases hk : k = j
    · subst k
      simp [hm]
    · rw [flip_apply_of_ne hk]

theorem jwSign_flip (i j : Fin N) (q : Config N) :
    jwSign i (flip j q) = if j < i then -jwSign i q else jwSign i q :=
  signProduct_flip (fun k => k < i) j q

@[simp] theorem jwSign_flip_self (i : Fin N) (q : Config N) :
    jwSign i (flip i q) = jwSign i q := by
  simp [jwSign_flip]

@[simp] theorem jwSign_sq (i : Fin N) (q : Config N) :
    jwSign i q * jwSign i q = 1 := by
  simp only [jwSign, ← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro k _
  by_cases h : k < i <;> simp [h, bitSign_mul_self]

theorem jwSign_ne_zero (i : Fin N) (q : Config N) : jwSign i q ≠ 0 := by
  intro h
  have hs := jwSign_sq i q
  simp [h] at hs

@[simp] theorem star_jwSign (i : Fin N) (q : Config N) :
    star (jwSign i q) = jwSign i q := by
  change starRingEnd ℂ (∏ k : Fin N, if k < i then bitSign (q k) else 1) = _
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro k _
  by_cases h : k < i <;> simp [h, starRingEnd_apply, star_bitSign]

private def ladderWeight (i : Fin N) (b : Bool) (q : Config N) : ℂ :=
  if q i = b then jwSign i q else 0

/-- The ladder with source occupation `b`: annihilation for true, creation for false. -/
def ladder (i : Fin N) (b : Bool) : Op N :=
  fun p q => if p = flip i q then (if q i = b then jwSign i q else 0) else 0

/-- The signed annihilation matrix of one momentum mode. -/
def ann (i : Fin N) : Op N := ladder i true
/-- The signed creation matrix of one momentum mode. -/
def cre (i : Fin N) : Op N := ladder i false

/-- The diagonal projection onto the configurations occupied at mode `i`. -/
def occ (i : Fin N) : Op N := Matrix.diagonal fun q => if q i = true then 1 else 0

theorem ladder_apply (i : Fin N) (b : Bool) (p q : Config N) :
    ladder i b p q = if p = flip i q then (if q i = b then jwSign i q else 0) else 0 :=
  rfl

private theorem ladderWeight_apply (i : Fin N) (b : Bool) (q : Config N) :
    (if q i = b then jwSign i q else 0) = ladderWeight i b q := rfl

private theorem ladder_mul_apply (i j : Fin N) (b c : Bool) (p q : Config N) :
    (ladder i b * ladder j c) p q =
      if p = flip i (flip j q) then ladderWeight i b (flip j q) * ladderWeight j c q
      else 0 := by
  simp only [Matrix.mul_apply, ladder_apply, ladderWeight_apply]
  rw [Finset.sum_eq_single (flip j q)]
  · by_cases hp : p = flip i (flip j q) <;> simp [hp]
  · intro k _ hk
    simp [hk]
  · simp

theorem ladder_conjTranspose (i : Fin N) (b : Bool) :
    (ladder i b)ᴴ = ladder i (!b) := by
  ext p q
  rw [Matrix.conjTranspose_apply, ladder_apply, ladder_apply]
  by_cases h : p = flip i q
  · subst p
    cases b <;> cases hq : q i <;> simp [hq]
  · have h' : q ≠ flip i p := by
      intro h'
      apply h
      rw [h', flip_flip]
    simp [h, h']

theorem ann_conjTranspose (i : Fin N) : (ann i)ᴴ = cre i :=
  ladder_conjTranspose i true

theorem cre_conjTranspose (i : Fin N) : (cre i)ᴴ = ann i :=
  ladder_conjTranspose i false

theorem ladder_mul_same (i : Fin N) (b c : Bool) :
    ladder i b * ladder i c =
      Matrix.diagonal (fun q => if b = !c ∧ q i = c then 1 else 0) := by
  ext p q
  rw [ladder_mul_apply, flip_flip]
  by_cases hp : p = q
  · subst p
    cases b <;> cases c <;> cases hq : q i <;> simp [ladderWeight, hq]
  · simp [hp]

theorem cre_mul_ann (i : Fin N) : cre i * ann i = occ i := by
  simp [cre, ann, ladder_mul_same, occ]

theorem ann_mul_cre (i : Fin N) : ann i * cre i = 1 - occ i := by
  rw [ann, cre, ladder_mul_same]
  ext p q
  by_cases hp : p = q
  · subst p
    cases hq : q i <;> simp [occ, hq]
  · simp [occ, hp]

theorem ann_mul_ann (i : Fin N) : ann i * ann i = 0 := by
  simp [ann, ladder_mul_same]

theorem cre_mul_cre (i : Fin N) : cre i * cre i = 0 := by
  simp [cre, ladder_mul_same]

theorem ann_mul_cre_add_cre_mul_ann (i : Fin N) :
    ann i * cre i + cre i * ann i = 1 := by
  rw [ann_mul_cre, cre_mul_ann, sub_add_cancel]

private theorem ladder_weights_skew {i j : Fin N} (h : i ≠ j)
    (b c : Bool) (q : Config N) :
    ladderWeight i b (flip j q) * ladderWeight j c q +
      ladderWeight j c (flip i q) * ladderWeight i b q = 0 := by
  by_cases hb : q i = b <;> by_cases hc : q j = c
  · simp only [ladderWeight, flip_apply_of_ne h, flip_apply_of_ne (Ne.symm h),
      hb, hc, ite_true]
    rw [jwSign_flip i j q, jwSign_flip j i q]
    rcases lt_or_gt_of_ne h with hij | hji
    · rw [ite_eq_right (not_lt_of_ge hij.le), ite_eq_left hij]
      ring
    · rw [ite_eq_left hji, ite_eq_right (not_lt_of_ge hji.le)]
      ring
  · simp [ladderWeight, flip_apply_of_ne h, flip_apply_of_ne (Ne.symm h), hb, hc]
  · simp [ladderWeight, flip_apply_of_ne h, flip_apply_of_ne (Ne.symm h), hb, hc]
  · simp [ladderWeight, flip_apply_of_ne h, flip_apply_of_ne (Ne.symm h), hb, hc]

theorem ladder_anticommute_of_ne {i j : Fin N} (h : i ≠ j) (b c : Bool) :
    ladder i b * ladder j c + ladder j c * ladder i b = 0 := by
  ext p q
  change (ladder i b * ladder j c) p q + (ladder j c * ladder i b) p q = 0
  rw [ladder_mul_apply, ladder_mul_apply, flip_comm_of_ne h q]
  by_cases hp : p = flip j (flip i q)
  · simpa only [ite_eq_left hp] using ladder_weights_skew h b c q
  · simp [hp]

theorem car_ann_ann (i j : Fin N) : ann i * ann j + ann j * ann i = 0 := by
  rcases eq_or_ne i j with rfl | h
  · rw [ann_mul_ann, add_zero]
  · exact ladder_anticommute_of_ne h _ _

theorem car_cre_cre (i j : Fin N) : cre i * cre j + cre j * cre i = 0 := by
  rcases eq_or_ne i j with rfl | h
  · rw [cre_mul_cre, add_zero]
  · exact ladder_anticommute_of_ne h _ _

theorem car_ann_cre (i j : Fin N) :
    ann i * cre j + cre j * ann i = if i = j then 1 else 0 := by
  rcases eq_or_ne i j with rfl | h
  · simpa using ann_mul_cre_add_cre_mul_ann i
  · simpa only [ite_eq_right h, ann, cre] using ladder_anticommute_of_ne h true false

/-- Eigenvalue of total fermion parity on a configuration. -/
def paritySign (q : Config N) : ℂ := ∏ k : Fin N, bitSign (q k)

/-- The total fermion parity operator in the occupation basis. -/
def parity (N : ℕ) : Op N := Matrix.diagonal paritySign

@[simp] theorem paritySign_flip (i : Fin N) (q : Config N) :
    paritySign (flip i q) = -paritySign q := by
  simpa only [ite_true, paritySign] using signProduct_flip (fun _ : Fin N => True) i q

@[simp] theorem paritySign_sq (q : Config N) : paritySign q * paritySign q = 1 := by
  simp [paritySign, ← Finset.prod_mul_distrib, bitSign_mul_self]

@[simp] theorem star_paritySign (q : Config N) : star (paritySign q) = paritySign q := by
  change starRingEnd ℂ (∏ k : Fin N, bitSign (q k)) = _
  simp [map_prod, paritySign, starRingEnd_apply, star_bitSign]

@[simp] theorem parity_mul_parity (N : ℕ) : parity N * parity N = 1 := by
  simp [parity]

@[simp] theorem parity_conjTranspose (N : ℕ) : (parity N)ᴴ = parity N := by
  ext p q
  rw [Matrix.conjTranspose_apply]
  by_cases h : p = q
  · subst p
    simp [parity]
  · simp [parity, h, Ne.symm h]

theorem parity_ladder_skew (i : Fin N) (b : Bool) :
    parity N * ladder i b = -(ladder i b * parity N) := by
  ext p q
  change (parity N * ladder i b) p q = - (ladder i b * parity N) p q
  rw [parity, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : p = flip i q
  · subst p
    rw [paritySign_flip]
    ring
  · simp [ladder_apply, h]

end C174Fock

end
