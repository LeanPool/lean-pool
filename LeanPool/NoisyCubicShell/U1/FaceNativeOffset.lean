/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.FaceLiveRefinement
public import Mathlib.Tactic.ComputeDegree

/-! # Face Native Offset -/

@[expose] public section

namespace U1.OpenFace
open Finset
noncomputable section

variable {K : Type*} [Field K]

/-- The low-bit pair attached to the four parity classes in the order 1,x,z,xz. -/
def parityOffset (i : Fin 4) : ℤ × ℤ :=
  ((i.val % 2 : ℕ), (i.val / 2 : ℕ))

/-- The fine lattice displacement represented by a coarse shift in a chosen parity class. -/
def fineOffset (i : Fin 4) (p : ℤ × ℤ) : ℤ × ℤ :=
  let b := parityOffset i
  (2 * p.1 + b.1, 2 * p.2 + b.2)

/--
Laurent label on the translated open face, where the y factor has been absorbed into the functional.
-/
def faceLabel (x : K) (p : ℤ × ℤ) : K :=
  x ^ p.1 * (zVar x) ^ p.2

/-- Positive dyadic dilation of both face exponents. -/
def dilateOffset (s : ℕ) (p : ℤ × ℤ) : ℤ × ℤ :=
  (s * p.1, s * p.2)

theorem parityFactor_eq_label (x : K) (i : Fin 4) :
    parityFactor x i = faceLabel x (parityOffset i) := by
  fin_cases i <;> norm_num [parityFactor, faceLabel, parityOffset]

theorem faceLabel_add (x : K) (hx : x ≠ 0) (hz : zVar x ≠ 0) (p q : ℤ × ℤ) :
    faceLabel x (p.1 + q.1, p.2 + q.2) = faceLabel x p * faceLabel x q :=
  by
  unfold faceLabel
  rw [zpow_add₀ hx, zpow_add₀ hz]
  ring

theorem faceLabel_dilate (x : K) (s : ℕ) (p : ℤ × ℤ) :
    faceLabel x (dilateOffset s p) = (faceLabel x p) ^ s :=
  by
  simp only [faceLabel, dilateOffset, mul_pow]
  rw [mul_comm (s : ℤ) p.1, mul_comm (s : ℤ) p.2, zpow_mul, zpow_mul]
  simp

theorem fineOffset_label (x : K) (hx : x ≠ 0) (hz : zVar x ≠ 0) (i : Fin 4) (p : ℤ × ℤ) :
    coarseMonomial x p * parityFactor x i = faceLabel x (fineOffset i p) :=
  by
  rw [parityFactor_eq_label]
  unfold fineOffset
  rw [faceLabel_add x hx hz (2 * p.1, 2 * p.2) (parityOffset i)]
  congr 1
  simp only [coarseMonomial, faceLabel, zpow_mul]
  norm_num

theorem fineOffset_box (i : Fin 4) (p : ℤ × ℤ) (h : SmallOffset p) :
    -5 ≤ (fineOffset i p).1 ∧
      (fineOffset i p).1 ≤ 5 ∧ -5 ≤ (fineOffset i p).2 ∧ (fineOffset i p).2 ≤ 5 :=
  by fin_cases i <;> simp [fineOffset, parityOffset, SmallOffset] at * <;> omega

theorem fineOffset_mod_two_inj (i j : Fin 4) (p q : ℤ × ℤ)
    (h₁ : (fineOffset i p).1 % 2 = (fineOffset j q).1 % 2)
    (h₂ : (fineOffset i p).2 % 2 = (fineOffset j q).2 % 2) : i = j := by
  fin_cases i <;> fin_cases j <;> simp [fineOffset, parityOffset] at *

theorem rational_zVar_ne : zVar (RatFunc.X : U1.Chi.RF) ≠ 0 :=
  by
  have hp : ((Polynomial.X : Polynomial (ZMod 2)) ^ 2 + Polynomial.X + 1) ≠ 0 :=
    by
    intro h
    have hd := congrArg (fun p : Polynomial (ZMod 2) => p.natDegree) h
    have hj : ((Polynomial.X : Polynomial (ZMod 2)) ^ 2 + Polynomial.X + 1).natDegree = 2 :=
      by compute_degree; norm_num
    simp [hj] at hd
  have hh := RatFunc.algebraMap_ne_zero hp
  simpa only [zVar, map_add, map_pow, RatFunc.algebraMap_X, map_one] using hh

variable [χ : CharP K 2]

include χ in
/-- Every live node in the decoder produces three distinct parity classes of actual face
columns, whose displacements in each coordinate are bounded by five times the current scale.
-/
theorem actual_three_parity_children (x : K) (hx : x ≠ 0) (hz : zVar x ≠ 0)
    (evaluator : K →+ ZMod 2) (m : K) (n : ℕ) (e : Bool)
    (h : evaluator (m * residualFactor x e ^ (2 ^ n : ℕ)) ≠ 0) :
    letI := Classical.propDecidable
    3 ≤
      (univ.filter fun i : Fin 4 =>
          ∃ p : ℤ × ℤ,
            SmallOffset p ∧
              evaluator (m * faceLabel x (dilateOffset (2 ^ n) (fineOffset i p))) ≠ 0).card :=
  by
  classical
  convert three_live_parities x hx hz evaluator m n e h using 2
  ext i
  simp only [mem_filter, mem_univ, true_and, LiveParity, faceLabel_dilate,
    fineOffset_label x hx hz]

end
end U1.OpenFace
