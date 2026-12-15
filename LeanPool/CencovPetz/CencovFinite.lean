/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
module

public import LeanPool.CencovPetz.SimplexTopology
public import LeanPool.CencovPetz.UniformScalarConstant
import LeanPool.CencovPetz.CencovSplitPoint
import LeanPool.CencovPetz.ContinuousExtension
import LeanPool.CencovPetz.FisherContinuity
import LeanPool.CencovPetz.MonotoneMetricContinuity
import LeanPool.CencovPetz.RationalDensity
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Complex.Order
import Mathlib.Data.EReal.Inv
import Mathlib.Tactic.ContinuousFunctionalCalculus


/-!
# `CencovPetz.CencovFinite`

The finite Čencov uniqueness theorem. Splitting establishes the identity with a scalar multiple of
Fisher at rational points. Continuity and density extend the identity to every point. Monotonicity
supplies the continuity needed by the final theorem.

The theorem `eq_smul_fisher` is ported from
[abenenson/cencov-petz#3](https://github.com/abenenson/cencov-petz/pull/3).

## Main results

- `LeanPool.CencovPetz.MonotoneMetricFamily.eq_smul_fisher`
- `LeanPool.CencovPetz.MonotoneMetricFamily.eq_smul_fisher_of_continuous`
-/

@[expose] public section

namespace LeanPool.CencovPetz
open scoped BigOperators

namespace MonotoneMetricFamily

/-- Finite Čencov uniqueness on an alphabet with two distinct elements, given continuity of
the family's metric evaluations. -/
theorem eq_smul_fisher_of_continuous (G : MonotoneMetricFamily)
    {α : Type} [Fintype α] [Nonempty α]
    {a0 a1 : α} (ha01 : a0 ≠ a1)
    (hG : ∀ u v : tangentSpace (α := α), Continuous fun p : Simplex α => G.g (α := α) p u v) :
    ∀ (p : Simplex α) (u v : tangentSpace (α := α)),
      G.g (α := α) p u v = (uniformScalar G 2 (by decide)) * fisherBilin p u v := by
  classical
  let s : Set (Simplex α) := {p : Simplex α | Simplex.IsRational (α := α) p}
  have hs : Dense s := by
    simpa [s] using (Simplex.dense_setOf_isRational (α := α))
  let c : ℝ := uniformScalar G 2 (by decide)
  have hF : ∀ u v : tangentSpace (α := α),
      Continuous fun p : Simplex α => c * fisherBilin p u v := by
    intro u v
    exact (Simplex.continuous_fisherBilin_apply (α := α) u v).const_mul c
  have hEqOn : ∀ p ∈ s, ∀ u v : tangentSpace (α := α),
      G.g (α := α) p u v = c * fisherBilin p u v := by
    intro p hp u v
    simpa [c, s] using (eq_smul_fisher_of_isRational (G := G) (p := p) hp ha01 u v)
  simpa [c] using
    (eq_of_eqOn_dense₂ (α := α) (s := s) hs
      (f := fun p u v => G.g (α := α) p u v)
      (g := fun p u v => c * fisherBilin p u v)
      hG hF hEqOn)

/-- A finite monotone metric family is a constant multiple of Fisher on every finite alphabet
in `Type`. The scalar is determined on the uniform two-point simplex. On a subsingleton alphabet
the tangent space is zero. -/
theorem eq_smul_fisher (G : MonotoneMetricFamily)
    {α : Type} [Fintype α] (p : Simplex α) (u v : tangentSpace (α := α)) :
    G.g p u v = (uniformScalar G 2 (by decide)) * fisherBilin p u v := by
  classical
  by_cases h : Nontrivial α
  · obtain ⟨a, b, hab⟩ := @exists_pair_ne α h
    exact G.eq_smul_fisher_of_continuous hab (G.continuous_g_apply) p u v
  · have subsingleton : Subsingleton α := not_nontrivial_iff_subsingleton.mp h
    have hu : u = 0 := by
      apply Subtype.ext
      funext a
      have hsum := (tangentSpace.mem_iff (α := α)).mp u.property
      change (u : α → ℝ) a = 0
      rw [← hsum]
      symm
      exact Finset.sum_eq_single a
        (fun b _ hba => (hba (@Subsingleton.elim α subsingleton b a)).elim) (by simp)
    simp [hu]

end MonotoneMetricFamily
end LeanPool.CencovPetz
