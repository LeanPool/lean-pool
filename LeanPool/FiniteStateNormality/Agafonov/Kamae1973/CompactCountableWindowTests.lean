/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.CompactRelativeStrongLaw
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Bases

/-!
# Countable dense families of compact window tests

Every compact metric finite-window space has a countable uniformly dense
family of continuous real-valued observables. This is the countability
step in Kamae (1973), Section 1, pp. 123–124.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open scoped Topology

/-- A countable uniformly dense family of continuous observables on a
finite-window space. Kamae (1973), Section 1, pp. 123–124. -/
theorem exists_countable_window_test_family
    {X : Type*} [MetricSpace X] [CompactSpace X]
    (r : ℕ) :
    ∃ D : Set ((Fin r → X) → ℝ),
      D.Countable ∧
      (∀ F ∈ D, Continuous F) ∧
      (∀ F : (Fin r → X) → ℝ, Continuous F →
        ∀ ε : ℝ, 0 < ε →
          ∃ G ∈ D, ∀ w : Fin r → X, |F w - G w| < ε) := by
  classical
  have : CompactSpace (Fin r → X) := inferInstance
  have : SecondCountableTopology (Fin r → X) := inferInstance
  have : LocallyCompactSpace (Fin r → X) := inferInstance
  have : SecondCountableTopology ℝ := inferInstance
  have : TopologicalSpace.SeparableSpace C((Fin r → X), ℝ) :=
    inferInstance
  obtain ⟨s, hs_count, hs_dense⟩ :
      ∃ s : Set C((Fin r → X), ℝ), s.Countable ∧ Dense s :=
    TopologicalSpace.exists_countable_dense (C((Fin r → X), ℝ))
  let toFunction : C((Fin r → X), ℝ) → ((Fin r → X) → ℝ) :=
    fun f => f
  let D : Set ((Fin r → X) → ℝ) := toFunction '' s
  refine ⟨D, ?_, ?_, ?_⟩
  · simpa [D] using hs_count.image toFunction
  · intro G hG
    rcases hG with ⟨g, hg, rfl⟩
    exact g.continuous
  · intro F hF ε hε
    let f : C((Fin r → X), ℝ) := ⟨F, hF⟩
    have hf : f ∈ closure s := by
      rw [hs_dense.closure_eq]
      exact Set.mem_univ _
    obtain ⟨g, hg, hdist⟩ :=
      Metric.mem_closure_iff.1 hf ε hε
    refine ⟨toFunction g, ?_, ?_⟩
    · exact ⟨g, hg, rfl⟩
    · intro w
      have hpoint : dist (f w) (g w) < ε :=
        lt_of_le_of_lt
          (ContinuousMap.dist_apply_le_dist (f := f) (g := g) w)
          hdist
      simpa [f, toFunction, Real.dist_eq] using hpoint

end Agafonov.Kamae1973
