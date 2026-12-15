/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.HalflineCapacityBounds.C112HermiteCrossBlock
public import LeanPool.HalflineCapacityBounds.C112HermiteBasis
import Mathlib.Tactic.LinearCombination

/-! The spatial sign is a unitary map between the actual even and odd Hermite sectors. -/

@[expose] public section


noncomputable section

open InnerProductSpace ContinuousLinearMap MeasureTheory Set Polynomial
open scoped InnerProductSpace

namespace C112.Hermite

private theorem reflection_even_orbital (j : ℕ) :
    reflection (orbital (2 * j)) = orbital (2 * j) := by
  rw [reflection_orbital, pow_mul]
  norm_num

private theorem reflection_odd_orbital (j : ℕ) :
    reflection (orbital (2 * j + 1)) = -orbital (2 * j + 1) := by
  rw [reflection_orbital, pow_succ, pow_mul]
  norm_num

private theorem reflection_of_synthesis {v : ℕ → Wave} (hv : Orthonormal ℂ v)
    (c : ℂ) (hc : ∀ i, reflection (v i) = c • v i) (a : lp (fun _ : ℕ ↦ ℂ) 2) :
    reflection (orthonormalSynthesis hv a) = c • orthonormalSynthesis hv a := by
  have he (i : ℕ) : reflection (a i • v i) = c • (a i • v i) := by
    rw [map_smul, hc, smul_comm]
  have h := orthonormalSynthesis_hasSum hv a
  refine (h.mapL reflection.toContinuousLinearMap).unique ?_
  simpa only [LinearIsometry.coe_toContinuousLinearMap, he] using h.const_smul c

theorem reflection_evenSynthesis (a : lp (fun _ : ℕ ↦ ℂ) 2) :
    reflection (evenSynthesis a) = evenSynthesis a := by
  simpa [evenSynthesis] using reflection_of_synthesis even_orthonormal 1
    (fun i ↦ by rw [one_smul, reflection_even_orbital]) a

theorem reflection_oddSynthesis (a : lp (fun _ : ℕ ↦ ℂ) 2) :
    reflection (oddSynthesis a) = -oddSynthesis a := by
  simpa [oddSynthesis] using reflection_of_synthesis odd_orthonormal (-1)
    (fun i ↦ by rw [neg_one_smul, reflection_odd_orbital]) a

private theorem inner_even_odd {x y : Wave} (hx : reflection x = x)
    (hy : reflection y = -y) : ⟪x, y⟫_ℂ = 0 := by
  have h := reflection.inner_map_map x y
  rw [hx, hy, inner_neg_right] at h
  linear_combination (-1 / 2 : ℂ) * h

private theorem synthesisProjection_inner {v : ℕ → Wave} (hv : Orthonormal ℂ v)
    (j : ℕ) (x : Wave) :
    ⟪v j, orthonormalSynthesis hv ((orthonormalSynthesis hv).toContinuousLinearMap.adjoint x)⟫_ℂ =
      ⟪v j, x⟫_ℂ := by
  let V := orthonormalSynthesis hv
  let d : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 j 1
  have hd : V d = v j := by simp [V, d, orthonormalSynthesis_single]
  calc
    _ = ⟪V d, V (V.toContinuousLinearMap.adjoint x)⟫_ℂ := by rw [hd]
    _ = ⟪d, V.toContinuousLinearMap.adjoint x⟫_ℂ := V.inner_map_map _ _
    _ = _ := orthonormalSynthesis_adjoint_inner hv j x

private theorem eq_of_orbital_inner_eq
    (hfull : (Submodule.span ℂ (range orbital)).topologicalClosure = ⊤)
    {x y : Wave} (h : ∀ n, ⟪orbital n, x⟫_ℂ = ⟪orbital n, y⟫_ℂ) : x = y := by
  have hb : (Submodule.span ℂ (range orbital))ᗮ = ⊥ :=
    Submodule.topologicalClosure_eq_top_iff.mp hfull
  let b := HilbertBasis.mkOfOrthogonalEqBot actualHermite_orthonormal hb
  have hcoe : ⇑b = orbital := HilbertBasis.coe_mkOfOrthogonalEqBot _ _
  apply b.repr.injective
  apply Subtype.ext
  funext n
  simp only [b.repr_apply_apply, hcoe, h]

theorem evenSynthesis_recovers
    (hfull : (Submodule.span ℂ (range orbital)).topologicalClosure = ⊤)
    {x : Wave} (hx : reflection x = x) :
    evenSynthesis (evenSynthesis.toContinuousLinearMap.adjoint x) = x := by
  apply eq_of_orbital_inner_eq hfull
  intro n
  obtain ⟨j, hj | hj⟩ := Nat.even_or_odd' n
  · subst n
    exact synthesisProjection_inner even_orthonormal j x
  · subst n
    have hodd := reflection_odd_orbital j
    rw [inner_eq_zero_symm.mp (inner_even_odd (reflection_evenSynthesis _) hodd),
      inner_eq_zero_symm.mp (inner_even_odd hx hodd)]

theorem oddSynthesis_recovers
    (hfull : (Submodule.span ℂ (range orbital)).topologicalClosure = ⊤)
    {x : Wave} (hx : reflection x = -x) :
    oddSynthesis (oddSynthesis.toContinuousLinearMap.adjoint x) = x := by
  apply eq_of_orbital_inner_eq hfull
  intro n
  obtain ⟨j, hj | hj⟩ := Nat.even_or_odd' n
  · subst n
    have heven := reflection_even_orbital j
    rw [inner_even_odd heven (reflection_oddSynthesis _), inner_even_odd heven hx]
  · subst n
    exact synthesisProjection_inner odd_orthonormal j x

theorem spatialSign_adjoint :
    spatialSign.toContinuousLinearMap.adjoint = spatialSign.toContinuousLinearMap := by
  ext x : 1
  have h := DFunLike.congr_fun spatialSign.adjoint_comp_self (spatialSign x)
  simpa only [comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    spatialSign_involution, one_apply_eq_self] using h

/-- The actual A.3 operator is unitary once the given Hermite family is total. -/
theorem signCrossBlock_unitary_of_dense
    (hfull : (Submodule.span ℂ (range orbital)).topologicalClosure = ⊤) :
    signCrossBlock.adjoint ∘L signCrossBlock = 1 ∧
      signCrossBlock ∘L signCrossBlock.adjoint = 1 := by
  constructor
  · ext x : 1
    simp only [signCrossBlock, adjoint_comp, adjoint_adjoint, spatialSign_adjoint, comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, one_apply_eq_self]
    have hx : reflection (spatialSign (oddSynthesis x)) = spatialSign (oddSynthesis x) := by
      rw [reflection_spatialSign, reflection_oddSynthesis, map_neg, neg_neg]
    rw [evenSynthesis_recovers hfull hx, spatialSign_involution]
    exact DFunLike.congr_fun oddSynthesis.adjoint_comp_self x
  · ext x : 1
    simp only [signCrossBlock, adjoint_comp, adjoint_adjoint, spatialSign_adjoint, comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, one_apply_eq_self]
    have hx : reflection (spatialSign (evenSynthesis x)) = -spatialSign (evenSynthesis x) := by
      rw [reflection_spatialSign, reflection_evenSynthesis]
    rw [oddSynthesis_recovers hfull hx, spatialSign_involution]
    exact DFunLike.congr_fun evenSynthesis.adjoint_comp_self x

/-- Unitarity for the physical normalized full-line Hermite orbitals. -/
theorem signCrossBlock_unitary :
    signCrossBlock.adjoint ∘L signCrossBlock = 1 ∧
      signCrossBlock ∘L signCrossBlock.adjoint = 1 :=
  signCrossBlock_unitary_of_dense
    (Submodule.topologicalClosure_eq_top_iff.mpr actualHermite_orthogonalComplement_eq_bot)

end C112.Hermite
