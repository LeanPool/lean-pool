/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Measure.ProblemIsSmoothTest
public import LeanPool.SolaUnique.Frozen.Sobolev.ProblemTestSubmodule
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Data.EReal.Basic
public import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Closure in the dual of a reflexive space, by evaluations

In a real reflexive Banach space `E` (reflexivity written as surjectivity of
`NormedSpace.inclusionInDoubleDual ℝ E`), a functional `L` lies in the norm closure of a
nonempty convex set `C ⊆ E'` iff `L v ≤ ⨆ F ∈ C, F v` in `EReal` for every `v ∈ E`
`PLaplace.mem_dual_closure_iff_eval_le_iSup`.

The forward direction passes the bound `F v ≤ ⨆` from `C` to its closure, evaluation at `v`
being continuous. The backward direction separates `L` strictly from the closed convex set
`closure C` by a continuous functional on `E'`, which reflexivity writes as evaluation at some
`v ∈ E`.
-/

public section

open MeasureTheory

namespace PLaplace

/-- In a real reflexive Banach space, `L` lies in the norm closure of a nonempty convex set `C` of
continuous functionals iff `L v` is at most the extended supremum of `F v` over `F ∈ C`, for every
`v`. -/
theorem mem_dual_closure_iff_eval_le_iSup {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (C : Set (StrongDual ℝ E)) (hne : C.Nonempty) (hC : Convex ℝ C) (L : StrongDual ℝ E) :
    L ∈ closure C ↔ ∀ v : E, (L v : EReal) ≤ ⨆ F : C, ((F : StrongDual ℝ E) v : EReal) := by
  -- Nonemptiness is not needed: for `C = ∅` both sides fail (take `v = 0`).
  obtain ⟨-, -⟩ := hne
  constructor
  · intro hL v
    have hcont : Continuous fun F : StrongDual ℝ E => ((F v : ℝ) : EReal) :=
      continuous_coe_real_ereal.comp (NormedSpace.inclusionInDoubleDual ℝ E v).continuous
    have hsub : closure C ⊆
        {F : StrongDual ℝ E | ((F v : ℝ) : EReal) ≤ ⨆ F : C, ((F : StrongDual ℝ E) v : EReal)} :=
      closure_minimal (fun F hF => le_iSup (fun F : C => ((F : StrongDual ℝ E) v : EReal))
        ⟨F, hF⟩) (isClosed_Iic.preimage hcont)
    exact hsub hL
  · intro h
    by_contra hL
    obtain ⟨Φ, u, hΦ, hu⟩ := geometric_hahn_banach_closed_point hC.closure isClosed_closure hL
    obtain ⟨v, rfl⟩ := hE Φ
    have hle : ⨆ F : C, ((F : StrongDual ℝ E) v : EReal) ≤ (u : EReal) :=
      iSup_le fun F => EReal.coe_le_coe_iff.2 (hΦ F (subset_closure F.2)).le
    have := EReal.coe_le_coe_iff.1 ((h v).trans hle)
    exact absurd hu (not_lt.2 this)

end PLaplace

end
