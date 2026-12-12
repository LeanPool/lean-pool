/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeMixedWordGrowth
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.Tactic.FinCases

/-! # Finite native coordinate tables as genuine continuous multilinear maps -/
@[expose] public section
noncomputable section

open Set Finset
open scoped BigOperators

namespace C173.Call47

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The continuous linear coordinates in the native trap, spring,
quartic chart order. -/
def nativeGraphCoord (i : Fin 3) : NativeGraphParams →L[ℝ] ℝ :=
  ![ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ),
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)),
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))] i

/-- Coordinate extraction is exactly dual to the three native chart
directions. -/
theorem nativeGraphCoord_basis (i j : Fin 3) :
    nativeGraphCoord i (nativeGraphBasis j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [nativeGraphCoord, nativeGraphBasis]

/-- Scalar coordinate monomial for the ordered coordinate labels of
an (n)-linear table. No symmetry assumption is made. -/
def nativeGraphCoordinateMonomial (n : ℕ) (a : Fin n → Fin 3) :
    NativeGraphParams [×n]→L[ℝ] ℝ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin n) ℝ).compContinuousLinearMap
    (fun j ↦ nativeGraphCoord (a j))

/-- The finite coordinate assembly is continuous and linear into the
**operator-normed** continuous multilinear space. The coefficients may
take values in the actual observed (L^2) space. -/
def nativeGraphAssemble (n : ℕ) :
    ((Fin n → Fin 3) → F) →L[ℝ] (NativeGraphParams [×n]→L[ℝ] F) :=
  ∑ a : Fin n → Fin 3,
    ((ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin n ↦ NativeGraphParams) F)
      (nativeGraphCoordinateMonomial n a)).comp (ContinuousLinearMap.proj a)

/-- Explicit finite contraction for the operator assembly. -/
theorem nativeGraphAssemble_apply (n : ℕ) (C : (Fin n → Fin 3) → F)
    (v : Fin n → NativeGraphParams) :
    nativeGraphAssemble n C v = ∑ a : Fin n → Fin 3,
      (∏ j, nativeGraphCoord (a j) (v j)) • C a := by
  simp only [nativeGraphAssemble, sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    ContinuousMultilinearMap.smulRightL_apply, ContinuousMultilinearMap.smulRight_apply,
    nativeGraphCoordinateMonomial, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply]

/-- The assembled multilinear field agrees exactly with the supplied
coefficient at each ordered tuple of native physical coordinate
directions, including repetitions. -/
theorem nativeGraphAssemble_basis (n : ℕ) (C : (Fin n → Fin 3) → F) (a : Fin n → Fin 3) :
    nativeGraphAssemble n C (fun j ↦ nativeGraphBasis (a j)) = C a := by
  classical
  rw [nativeGraphAssemble_apply, Finset.sum_eq_single a]
  · have h (j : Fin n) : nativeGraphCoord (a j) (nativeGraphBasis (a j)) = 1 := by
      rw [nativeGraphCoord_basis, ite_eq_left rfl]
    simp only [h, Finset.prod_const_one, one_smul]
  · intro b _ hb
    have h : ∃ j, b j ≠ a j := by
      by_contra! hn
      apply hb
      funext j
      exact hn j
    obtain ⟨j, hj⟩ := h
    rw [Finset.prod_eq_zero (mem_univ j) (by simp only [nativeGraphCoord_basis, ite_eq_right
      hj]), zero_smul]
  · intro h
    exact (h (mem_univ a)).elim

/-- Joint continuity of all finitely many chart coefficients is joint
continuity of the assembled multilinear field in its operator norm. -/
theorem continuousOn_nativeGraphAssemble {n : ℕ} {s : Set NativeGraphParams}
    (C : NativeGraphParams → (Fin n → Fin 3) → F)
    (h : ∀ a, ContinuousOn (fun θ ↦ C θ a) s) :
    ContinuousOn (fun θ ↦ nativeGraphAssemble n (C θ)) s :=
  (nativeGraphAssemble n).continuous.comp_continuousOn (continuousOn_pi.2 h)

end C173.Call47
