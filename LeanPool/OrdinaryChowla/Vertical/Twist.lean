/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Vertical.Central
import Mathlib.Tactic.NormNum

/-! # A half-turn in a nonzero central mode -/

@[expose] public section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier
open scoped NNReal BigOperators
namespace Chowla.Vertical

open NilpotentLieBCHGroup
open scoped TensorProduct

theorem half_turn {k : ℤ} (hk : k ≠ 0) :
    character (k • ((1 / 2 / (k : ℝ) : ℝ) : Angle)) = -1 := by
  have h := AddCircle.fourier_add_half_inv_index hk (by norm_num : (0 : ℝ) < 1) (0 : Angle)
  simpa [AddCircle.fourier_apply, character] using h

theorem exists_twist {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (D : RationalFilteredNilmanifold L s d) (v : L)
    (hz : ∀ w : L, ⁅v, w⁆ = 0) {k : ℤ} (hk : k ≠ 0) (f : D.Space → ℂ)
    (hf : let := D.metricSpace
      ∀ t x, f ((Central.action D v hz).act t x) = character (k • t) * f x) :
    ∃ z : D.RealGroup, z.coord ∈ (LieAlgebra.center ℚ L).toSubmodule.baseChange ℝ ∧
      (∀ x, Commute z x) ∧ ∀ x, f (z • x) = (-1 : ℂ) * f x := by
  let := D.metricSpace
  let r := 1 / 2 / (k : ℝ)
  refine ⟨realBCHLine (Central.direction D v) r, ?_,
    realBCHLine_commute _ (Central.direction_central D v hz) _, ?_⟩
  · have hv : v ∈ (LieAlgebra.center ℚ L).toSubmodule := by
      intro y
      rw [← lie_skew, hz, neg_zero]
    change r • ((1 : ℝ) ⊗ₜ[ℚ] ((Central.period D v : ℚ) • v)) ∈ _
    exact Submodule.smul_mem _ r
      (Submodule.tmul_mem_baseChange_of_mem 1
        (Submodule.smul_mem _ (Central.period D v : ℚ) hv))
  · intro x
    have h := hf (r : Angle) x
    rw [Central.action_coe, show character (k • (r : Angle)) = -1 from half_turn hk] at h
    exact h

end Chowla.Vertical
