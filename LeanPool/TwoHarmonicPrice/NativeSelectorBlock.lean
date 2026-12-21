/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeSelectorMatrixEntropy
public import Mathlib.Data.Matrix.Block

/-! # The literal selector block and zero selector flux -/

@[expose] public section

noncomputable section

open Matrix
open scoped Matrix

namespace C201.AppendixB.Selector

variable {n : Type*} [Fintype n]

/-- The added scalar selector block has mobility density gamma and no cross-terms. -/
def selectorBlock (A : Matrix n n ℝ) (γ : ℝ) : Matrix (n ⊕ Unit) (n ⊕ Unit) ℝ :=
  Matrix.fromBlocks A 0 0 (Matrix.of fun _ _ ↦ γ)

/-- The selector has zero current density. -/
def selectorFlux (J : n → ℝ) : n ⊕ Unit → ℝ :=
  Sum.elim J 0

private theorem selectorBlock_mulVec (A : Matrix n n ℝ) (γ : ℝ) (z : n ⊕ Unit → ℝ) :
    (selectorBlock A γ).mulVec z =
      Sum.elim (A.mulVec (z ∘ Sum.inl)) (fun _ ↦ γ * z (Sum.inr ())) := by
  rw [selectorBlock, Matrix.fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec, add_zero, zero_add]
  congr 1
  ext i
  simp [Matrix.mulVec, dotProduct]

omit [Fintype n] in
theorem selectorBlock_posDef [Finite n] {A : Matrix n n ℝ} (hA : A.PosDef) {γ : ℝ} (hγ : 0 < γ) :
    (selectorBlock A γ).PosDef := by
  let := Fintype.ofFinite n
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · change (selectorBlock A γ)ᴴ = selectorBlock A γ
    rw [selectorBlock, Matrix.fromBlocks_conjTranspose, hA.isHermitian.eq]
    have hconstant :
      (Matrix.of fun (_ _ : Unit) ↦ γ : Matrix Unit Unit ℝ)ᴴ = (Matrix.of fun _ _ ↦ γ) := by
      ext i j
      simp [Matrix.conjTranspose_apply]
    rw [hconstant]
    simp only [Matrix.conjTranspose_zero]
  · intro z hz
    have hform :
      dotProduct z ((selectorBlock A γ).mulVec z) =
        dotProduct (z ∘ Sum.inl) (A.mulVec (z ∘ Sum.inl)) + γ * z (Sum.inr ()) ^ 2 := by
      have hzsplit : Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z := by
        ext i
        cases i <;> rfl
      calc
        _ =
            dotProduct (Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr))
              (Sum.elim (A.mulVec (z ∘ Sum.inl)) (fun _ ↦ γ * z (Sum.inr ()))) :=
          by rw [hzsplit, selectorBlock_mulVec]
        _ = _ := by
          rw [sumElim_dotProduct_sumElim]
          simp [dotProduct, Function.comp_def]
          ring
    rw [star_trivial, hform]
    by_cases hx : z ∘ Sum.inl = 0
    · have hs : z (Sum.inr ()) ≠ 0 := by
        intro hs
        apply hz
        funext i
        cases i with
        | inl i => exact congrFun hx i
        | inr i => cases i; exact hs
      simp only [hx, Matrix.mulVec_zero, zero_dotProduct, zero_add]
      exact mul_pos hγ (sq_pos_of_ne_zero hs)
    · exact
        add_pos_of_pos_of_nonneg
          (by simpa only [star_trivial] using hA.dotProduct_mulVec_pos hx)
          (mul_nonneg hγ.le (sq_nonneg _))

variable [DecidableEq n]

/-- The weighted inverse-mobility energy of the actual `(M,v)`, with
`M = selectorBlock A γ / ρ` and `v = selectorFlux J / ρ`, is the horizontal cost. -/
theorem selectorBlock_weighted_cost {A : Matrix n n ℝ} (hA : A.PosDef) (J : n → ℝ) {γ ρ : ℝ}
    (hγ : 0 < γ) (hρ : 0 < ρ) :
    ρ * fluxCost (ρ⁻¹ • selectorBlock A γ) (ρ⁻¹ • selectorFlux J) = fluxCost A J := by
  let w := selectorFlux ((A⁻¹).mulVec J)
  have hw : (selectorBlock A γ).mulVec w = selectorFlux J := by
    rw [selectorBlock_mulVec]
    change Sum.elim (A.mulVec ((A⁻¹).mulVec J)) (fun _ ↦ γ * 0) = Sum.elim J 0
    simp only [mulVec_inv_solution hA, mul_zero]
    rfl
  have hw' : (ρ⁻¹ • selectorBlock A γ).mulVec w = ρ⁻¹ • selectorFlux J := by
    rw [Matrix.smul_mulVec, hw]
  have hM : (ρ⁻¹ • selectorBlock A γ).PosDef :=
    (selectorBlock_posDef hA hγ).smul (inv_pos.mpr hρ)
  unfold fluxCost
  rw [inv_mulVec_eq_of_solution hM hw', smul_dotProduct, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hρ.ne', one_mul]
  simp only [selectorFlux, w, sumElim_dotProduct_sumElim, zero_dotProduct, add_zero]

end C201.AppendixB.Selector
