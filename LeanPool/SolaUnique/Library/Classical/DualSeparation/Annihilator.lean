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
public import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Density of dual submodules by annihilators

In a real reflexive Banach space `E` (reflexivity written as surjectivity of
`NormedSpace.inclusionInDoubleDual ℝ E`), a submodule `S` of the dual `E'` is norm dense iff the
only vector of `E` annihilated by every member of `S` is zero
`PLaplace.dense_dual_submodule_iff_annihilator`.

The forward direction passes `F v = 0` from `S` to its closure `E'`, evaluation at `v` being
continuous, and concludes with `exists_dual_vector`. The backward direction separates a functional
`L ∉ closure S` strictly from the closed convex set `closure S` by a continuous functional `Φ` on
`E'`; `Φ` is bounded above on the subspace `S`, hence vanishes there, and reflexivity writes `Φ`
as evaluation at a vector `v`, which is annihilated by `S` but nonzero since `Φ L ≠ 0`.
-/

public section

open MeasureTheory

namespace PLaplace

/-- A submodule of the dual of a real reflexive Banach space is norm dense iff the only vector
annihilated by all its members is zero. -/
theorem dense_dual_submodule_iff_annihilator {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (S : Submodule ℝ (StrongDual ℝ E)) :
    Dense (S : Set (StrongDual ℝ E)) ↔
      ∀ v : E, (∀ F : S, (F : StrongDual ℝ E) v = 0) → v = 0 := by
  constructor
  · intro hS v hv
    have hsub : closure (S : Set (StrongDual ℝ E)) ⊆ {F : StrongDual ℝ E | F v = 0} :=
      closure_minimal (fun F hF => hv ⟨F, hF⟩)
        (isClosed_eq (NormedSpace.inclusionInDoubleDual ℝ E v).continuous continuous_const)
    by_contra hv0
    obtain ⟨g, -, hg⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.2 hv0)
    have hg0 : g v = 0 := hsub (hS g)
    exact hv0 (by simpa [hg0] using hg.symm)
  · intro h
    by_contra hS
    obtain ⟨L, hL⟩ := not_forall.1 (fun h' => hS (dense_iff_closure_eq.2
      (Set.eq_univ_of_forall h')))
    obtain ⟨Φ, u, hΦ, hu⟩ :=
      geometric_hahn_banach_closed_point S.convex.closure isClosed_closure hL
    obtain ⟨v, rfl⟩ := hE Φ
    have hann : ∀ F : S, (F : StrongDual ℝ E) v = 0 := by
      intro F
      by_contra hF
      have hmem : (u / (F : StrongDual ℝ E) v) • (F : StrongDual ℝ E) ∈
          closure (S : Set (StrongDual ℝ E)) :=
        subset_closure (S.smul_mem _ F.2)
      have := hΦ _ hmem
      rw [NormedSpace.dual_def, smul_apply, smul_eq_mul,
        div_mul_cancel₀ _ hF] at this
      exact lt_irrefl _ this
    have hv : v = 0 := h v hann
    subst hv
    have h0 := hΦ 0 (subset_closure S.zero_mem)
    rw [map_zero] at hu h0
    exact lt_irrefl _ (h0.trans hu)

end PLaplace

end
