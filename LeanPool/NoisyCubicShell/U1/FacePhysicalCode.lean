/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.FaceCenterExpansion
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Tactic.ComputeDegree

/-! # Face Physical Code -/

@[expose] public section

namespace U1.OpenFace
open Finset
noncomputable section

/-- The finite bottom coefficients obtained by evaluating the actual physical label field. -/
def bottomOfForm (N : ℕ) (ell : U1.Chi.RF →+ Bit) : Child N := fun i =>
  ell ((RatFunc.X : U1.Chi.RF) ^ i.val)

theorem readout_bottomOfForm (N : ℕ) (ell : U1.Chi.RF →+ Bit) (p : ↥(triangleGrid N)) :
    triangleReadout (bottomOfForm N ell) p =
      ell ((RatFunc.X : U1.Chi.RF) ^ p.val.1 * (zVar RatFunc.X) ^ p.val.2) :=
  by
  change
    decodeTriangleRow (finitelySupported (bottomOfForm N ell)) p.val.2 p.val.1 =
      triangleRows (RatFunc.X : U1.Chi.RF) ell p.val.2 p.val.1
  rw [triangleRows_agree_decode]
  apply decode_prefix _ _ N _ _ ((mem_triangleGrid N p.val).1 p.property)
  intro i hi
  unfold finitelySupported bottomOfForm
  rw [dite_eq_left (by omega : i < N + 1)]

theorem codeEvaluation_bottomOfForm (N : ℕ) (ell : U1.Chi.RF →+ Bit) (p : Polynomial Bit)
    (hp : p.natDegree ≤ N) :
    codeEvaluation (bottomOfForm N ell) p = ell (algebraMap (Polynomial Bit) U1.Chi.RF p) :=
  by
  rw [codeEvaluation_apply]
  let x : U1.Chi.RF := RatFunc.X
  let f : Polynomial Bit →ₗ[Bit] U1.Chi.RF :=
    (IsScalarTower.toAlgHom Bit (Polynomial Bit) U1.Chi.RF).toLinearMap
  let e := ell.toZModLinearMap 2
  change (∑ i : Fin (N + 1), ell (x ^ i.val) * p.coeff i.val) = e (f p)
  calc
    _ = ∑ k ∈ range (N + 1), ell (x ^ k) * p.coeff k := Fin.sum_univ_eq_sum_range _ _
    _ = e (f (∑ k ∈ range (N + 1), Polynomial.C (p.coeff k) * Polynomial.X ^ k)) :=
      by
      rw [map_sum, map_sum]
      apply sum_congr rfl
      intro k _
      have he : f (Polynomial.C (p.coeff k) * Polynomial.X ^ k) = p.coeff k • x ^ k :=
        by
        rw [← Polynomial.smul_eq_C_mul, map_smul]
        change
          p.coeff k • algebraMap (Polynomial Bit) U1.Chi.RF (Polynomial.X ^ k) =
            p.coeff k • x ^ k
        rw [map_pow, RatFunc.algebraMap_X]
      rw [he, map_smul, mul_comm]
      rfl
    _ = _ := by rw [← p.as_sum_range_C_mul_X_pow' (by omega : p.natDegree < N + 1)]

theorem targetPolynomial_degree (r : ℕ) : (targetPolynomial r).natDegree ≤ 4 * r :=
  by
  unfold targetPolynomial
  have h₁ : (Polynomial.X : Polynomial Bit).natDegree = 1 := Polynomial.natDegree_X
  have h₂ : ((Polynomial.X : Polynomial Bit) ^ 2 + Polynomial.X + 1).natDegree = 2 := by
    compute_degree; norm_num
  have h₃ : ((Polynomial.X : Polynomial Bit) + 1).natDegree = 1 := by simp
  exact
    (Polynomial.natDegree_mul_le).trans
        (add_le_add
          ((Polynomial.natDegree_mul_le).trans
            (add_le_add (Polynomial.natDegree_pow_le.trans_eq (by rw [h₁]))
              (Polynomial.natDegree_pow_le.trans_eq (by rw [h₂]))))
          (Polynomial.natDegree_pow_le.trans_eq (by rw [h₃]))) |>.trans_eq
      (by omega)

theorem codeTargetBit_bottomOfForm (r N : ℕ) (hN : 4 * r ≤ N) (ell : U1.Chi.RF →+ Bit) :
    codeTargetBit r (bottomOfForm N ell) =
      ell (((RatFunc.X : U1.Chi.RF) ^ r * (zVar RatFunc.X) ^ r) * (yVar RatFunc.X) ^ r) :=
  by
  rw [codeTargetBit, codeEvaluation_bottomOfForm _ _ _ ((targetPolynomial_degree r).trans hN)]
  simp only [targetPolynomial, map_mul, map_pow, map_add, map_one, RatFunc.algebraMap_X, zVar,
    yVar]

/-- Move the linear functional to the lower corner of the local triangle. -/
def shiftedForm (ell : U1.Chi.RF →+ Bit) (r : ℕ) (I J : ℤ) : U1.Chi.RF →+ Bit :=
  scaleEvaluator ell ((RatFunc.X : U1.Chi.RF) ^ (I - r) * (zVar RatFunc.X) ^ (J - r))

theorem shifted_targetBit (r N : ℕ) (hN : 4 * r ≤ N) (I J : ℤ) (ell : U1.Chi.RF →+ Bit) :
    codeTargetBit r (bottomOfForm N (shiftedForm ell r I J)) =
      ell ((RatFunc.X : U1.Chi.RF) ^ I * (zVar RatFunc.X) ^ J * (yVar RatFunc.X) ^ r) :=
  by
  rw [codeTargetBit_bottomOfForm _ _ hN]
  change
    ell
        (((RatFunc.X : U1.Chi.RF) ^ (I - r) * (zVar RatFunc.X) ^ (J - r)) *
          (RatFunc.X ^ r * (zVar RatFunc.X) ^ r * yVar RatFunc.X ^ r)) =
      _
  congr 1
  rw [← zpow_natCast (RatFunc.X : U1.Chi.RF) r, ←
    zpow_natCast (zVar (RatFunc.X : U1.Chi.RF)) r]
  have h₁ : (RatFunc.X : U1.Chi.RF) ^ (I - r) * RatFunc.X ^ (r : ℤ) = RatFunc.X ^ I := by
    rw [← zpow_add₀ RatFunc.X_ne_zero, sub_add_cancel]
  have h₂ :
    (zVar (RatFunc.X : U1.Chi.RF)) ^ (J - r) * (zVar RatFunc.X) ^ (r : ℤ) =
      (zVar RatFunc.X) ^ J :=
    by rw [← zpow_add₀ rational_zVar_ne, sub_add_cancel]
  rw [show
      (RatFunc.X : U1.Chi.RF) ^ (I - r) * (zVar RatFunc.X) ^ (J - r) *
          (RatFunc.X ^ (r : ℤ) * (zVar RatFunc.X) ^ (r : ℤ) * yVar RatFunc.X ^ r) =
        (RatFunc.X ^ (I - r) * RatFunc.X ^ (r : ℤ)) *
            ((zVar RatFunc.X) ^ (J - r) * (zVar RatFunc.X) ^ (r : ℤ)) *
          yVar RatFunc.X ^ r
      by ring,
    h₁, h₂]

/-- A clean field g reprised as the translated negative-face field ℓ(P)=g(y⁻ᴿP). -/
def faceForm (g : U1.Chi.RF →+ Bit) (R : ℕ) : U1.Chi.RF →+ Bit :=
  scaleEvaluator g ((yVar (RatFunc.X : U1.Chi.RF)) ^ (-(R : ℤ)))

theorem faceForm_target (g : U1.Chi.RF →+ Bit) (R : ℕ) :
    faceForm g R ((yVar (RatFunc.X : U1.Chi.RF)) ^ R) = g 1 :=
  by
  have hy : yVar (RatFunc.X : U1.Chi.RF) ≠ 0 :=
    by
    have hp : ((Polynomial.X : Polynomial Bit) + 1) ≠ 0 :=
      by
      intro h
      have := congrArg Polynomial.natDegree h
      simp at this
    simpa only [yVar, map_add, map_one, RatFunc.algebraMap_X] using
      RatFunc.algebraMap_ne_zero hp
  change g ((yVar (RatFunc.X : U1.Chi.RF)) ^ (-(R : ℤ)) * (yVar RatFunc.X) ^ R) = g 1
  rw [← zpow_natCast (yVar (RatFunc.X : U1.Chi.RF)) R, ← zpow_add₀ hy, neg_add_cancel,
    zpow_zero]

theorem clean_grid_agrees_site (g : U1.Chi.RF →+ Bit) (R r N : ℕ) (I J : ℤ)
    (p : ↥(triangleGrid N)) :
    triangleReadout (bottomOfForm N (shiftedForm (faceForm g R) r I J)) p =
      g (U1.Chi.siteM (placedTriangleSite R r I J p.val)) :=
  by
  rw [readout_bottomOfForm]
  change
    g
        ((yVar (RatFunc.X : U1.Chi.RF)) ^ (-(R : ℤ)) *
          ((RatFunc.X ^ (I - r) * (zVar RatFunc.X) ^ (J - r)) *
            (RatFunc.X ^ p.val.1 * (zVar RatFunc.X) ^ p.val.2))) =
      _
  change
    g (_ : U1.Chi.RF) =
      g
        ((RatFunc.X : U1.Chi.RF) ^ (I - r + p.val.1) * (yVar RatFunc.X) ^ (-(R : ℤ)) *
          (zVar RatFunc.X) ^ (J - r + p.val.2))
  congr 1
  rw [zpow_add₀ (RatFunc.X_ne_zero (K := Bit)), zpow_add₀ rational_zVar_ne,
    zpow_natCast (RatFunc.X : U1.Chi.RF), zpow_natCast (zVar (RatFunc.X : U1.Chi.RF))]
  ring

end
end U1.OpenFace
