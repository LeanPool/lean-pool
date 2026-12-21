/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.Star.Real

/-! # Appendix B convexity of the inverse-mobility flux cost -/

@[expose] public section

noncomputable section

open Matrix
open scoped Matrix

namespace C201.AppendixB.Selector

variable {ι n : Type*} [Fintype ι] [Fintype n]

/-- The mobility-density block of the physical selector. -/
def mixedMatrix (c : ι → ℝ) (A : ι → Matrix n n ℝ) : Matrix n n ℝ :=
  ∑ i, c i • A i

/-- The current-density vector of the physical selector. -/
def mixedFlux (c : ι → ℝ) (J : ι → n → ℝ) : n → ℝ :=
  ∑ i, c i • J i

/-- The inverse-mobility flux quadratic. -/
def fluxCost [DecidableEq n] (A : Matrix n n ℝ) (J : n → ℝ) : ℝ :=
  dotProduct J ((A⁻¹).mulVec J)

omit [Fintype n] in
theorem mixedMatrix_posDef [Finite n] {c : ι → ℝ} (A : ι → Matrix n n ℝ) (hc : ∀ i, 0 ≤ c i)
    (hcs : 0 < ∑ i, c i) (hA : ∀ i, (A i).PosDef) : (mixedMatrix c A).PosDef := by
  let := Fintype.ofFinite n
  have hm : (mixedMatrix c A).PosSemidef :=
    Matrix.posSemidef_sum _ (fun i _ ↦ (hA i).posSemidef.smul (hc i))
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hm.isHermitian (fun x hx ↦ ?_)
  simp only [star_trivial, mixedMatrix, Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum,
    dotProduct_smul, smul_eq_mul]
  obtain ⟨i, hi, hci⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ ↦ hc i)).1 hcs
  have hnonneg (j : ι) : 0 ≤ c j * dotProduct x ((A j).mulVec x) :=
    mul_nonneg (hc j)
      (by simpa only [star_trivial] using (hA j).posSemidef.dotProduct_mulVec_nonneg x)
  exact
    (Finset.sum_pos_iff_of_nonneg (fun j _ ↦ hnonneg j)).2
      ⟨i, hi,
        mul_pos hci (by simpa only [star_trivial] using (hA i).dotProduct_mulVec_pos hx)⟩

variable [DecidableEq n]

/-- The inverse of a positive definite matrix solves its actual linear system. -/
theorem mulVec_inv_solution {A : Matrix n n ℝ} (hA : A.PosDef) (J : n → ℝ) :
    A.mulVec ((A⁻¹).mulVec J) = J := by
  rw [Matrix.mulVec_mulVec, A.mul_nonsing_inv ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit),
    Matrix.one_mulVec]

/-- An explicitly presented solution is the actual matrix-inverse solution. -/
theorem inv_mulVec_eq_of_solution {A : Matrix n n ℝ} (hA : A.PosDef) {J w : n → ℝ}
    (hw : A.mulVec w = J) : (A⁻¹).mulVec J = w :=
  hA.mulVec_injective ((mulVec_inv_solution hA J).trans hw.symm)

/-- Completing the square simultaneously for each constant cell proves the
pointwise bound for the actual inverse of the mixed mobility-density block. -/
theorem mixedFluxCost_le (c : ι → ℝ) (A : ι → Matrix n n ℝ) (J : ι → n → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hcs : 0 < ∑ i, c i) (hA : ∀ i, (A i).PosDef) :
    fluxCost (mixedMatrix c A) (mixedFlux c J) ≤ ∑ i, c i * fluxCost (A i) (J i) := by
  let w := ((mixedMatrix c A)⁻¹).mulVec (mixedFlux c J)
  let u := fun i ↦ ((A i)⁻¹).mulVec (J i)
  have hw : (mixedMatrix c A).mulVec w = mixedFlux c J :=
    mulVec_inv_solution (mixedMatrix_posDef A hc hcs hA) _
  have hu (i : ι) : (A i).mulVec (u i) = J i := mulVec_inv_solution (hA i) _
  have hcross (i : ι) : dotProduct (u i) ((A i).mulVec w) = dotProduct w (J i) := by
    simpa only [star_trivial, hu i] using
      (hA i).isHermitian.star_dotProduct_mulVec_comm (u i) w
  have hgap (i : ι) :
    dotProduct (u i - w) ((A i).mulVec (u i - w)) =
      fluxCost (A i) (J i) - 2 * dotProduct w (J i) + dotProduct w ((A i).mulVec w) := by
    have hdiag : dotProduct (u i) (J i) = fluxCost (A i) (J i) := dotProduct_comm _ _
    simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, hu i, hdiag, hcross i]
    ring
  have hJ : (∑ i, c i * dotProduct w (J i)) = dotProduct w (mixedFlux c J) := by
    simp only [mixedFlux, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  have hAw : (∑ i, c i * dotProduct w ((A i).mulVec w)) = dotProduct w (mixedFlux c J) := by
    rw [← hw]
    simp only [mixedMatrix, Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum,
      dotProduct_smul, smul_eq_mul]
  have hnonneg : 0 ≤ ∑ i, c i * dotProduct (u i - w) ((A i).mulVec (u i - w)) := by
    exact
      Finset.sum_nonneg
        (fun i _ ↦
          mul_nonneg (hc i)
            (by
              simpa only [star_trivial] using
                (hA i).posSemidef.dotProduct_mulVec_nonneg (u i - w)))
  simp only [hgap, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib] at hnonneg
  have htwo : (∑ i, c i * (2 * dotProduct w (J i))) = 2 * dotProduct w (mixedFlux c J) := by
    rw [← hJ, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
  rw [htwo, hAw] at hnonneg
  change dotProduct (mixedFlux c J) w ≤ _
  rw [dotProduct_comm (mixedFlux c J) w]
  linarith

end C201.AppendixB.Selector
