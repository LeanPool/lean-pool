/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.SeparatedRealSubsets
public import LeanPool.TopologyByExample.Theorems.FortSpaces
public import Mathlib.Tactic.NormNum

/-!
# Reciprocal subsets and their separated unions

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section
open Set Topology
namespace TopologyByExample.ReciprocalSubsets

/-- The positive reciprocal sequence, with zero-based indexing. -/
def reciprocal (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

/-- The positive reciprocal sequence as a real subspace. -/
def reciprocalSet : Set ℝ := range reciprocal

/-- The explicit homeomorphism including the missing limit point. -/
def harmonicHomeomorph : OnePoint ℕ ≃ₜ FortSpaces.harmonicSet :=
  FortSpaces.continuous_harmonicMap.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ FortSpaces.harmonicMap_bijective)

/-- The reciprocal sequence is an embedded discrete copy of the natural numbers. -/
theorem isEmbedding_reciprocal : IsEmbedding reciprocal :=
  IsEmbedding.subtypeVal.comp (harmonicHomeomorph.isEmbedding.comp
    OnePoint.isOpenEmbedding_coe.isEmbedding)

/-- Exact identification of the reciprocal subspace with the discrete natural numbers. -/
def reciprocalHomeomorph : ℕ ≃ₜ reciprocalSet := isEmbedding_reciprocal.toHomeomorph

/-- Positive reciprocals lie at most one. -/
theorem reciprocal_le_one (n : ℕ) : reciprocal n ≤ 1 := by
  unfold reciprocal
  rw [div_le_iff₀ (by positivity)]
  simp

/-- The separated union used in Example 32, item 1. -/
def intervalUnion : Set ℝ := reciprocalSet ∪ Icc 2 3

/-- The reciprocal sequence and a distant closed interval form a topological sum. -/
def intervalUnionHomeomorph : intervalUnion ≃ₜ ℕ ⊕ unitInterval :=
  (SeparatedRealSubsets.cutHomeomorph reciprocalSet (Icc 2 3) (3 / 2)
    (by
      rintro _ ⟨n, rfl⟩
      change reciprocal n < (3 : ℝ) / 2
      have h := reciprocal_le_one n
      linarith)
    (by intro x hx; have h := hx.1; change (3 : ℝ) / 2 < x; linarith)).trans
    (reciprocalHomeomorph.symm.sumCongr (iccHomeoI 2 3 (by norm_num)))

end TopologyByExample.ReciprocalSubsets
