/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Sets.VietorisTopology

/-!
# Compactness of the normalized convex-body class

The underlying space consists of actual nonempty compact sets. Its metric
is the Hausdorff distance. A closed disk bounds the class from above; the
inner disk secures full dimension for the planar application.
-/

public section

open TopologicalSpace Set
open scoped Pointwise

namespace OpaqueSets

/-- Convexity is closed in the hyperspace of nonempty compact sets.
For each fixed pair of barycentric weights, the set of combinations varies
continuously with the original compact set, and inclusion is a closed relation. -/
theorem isClosed_convex_nonemptyCompacts (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] : IsClosed {K : NonemptyCompacts E | Convex ℝ (K : Set E)} := by
  let blend (a : ℝ) (p : E × E) : E := a • p.1 + (1 - a) • p.2
  have hblend (a : ℝ) : Continuous (blend a) := by dsimp [blend]; fun_prop
  let F (a : ℝ) (K : NonemptyCompacts E) : NonemptyCompacts E :=
    (K ×ˢ K : NonemptyCompacts (E × E)).map (blend a) (hblend a)
  have hF (a : ℝ) : Continuous (F a) :=
    (hblend a).nonemptyCompacts_map.comp
      (NonemptyCompacts.continuous_prod.comp (continuous_id.prodMk continuous_id))
  have heq : {K : NonemptyCompacts E | Convex ℝ (K : Set E)} =
      ⋂ a : Set.Icc (0 : ℝ) 1, {K : NonemptyCompacts E | F a.val K ≤ K} := by
    ext K
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro hc a z hz
      change z ∈ blend a.val '' ((K : Set E) ×ˢ (K : Set E)) at hz
      obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ := hz
      exact hc hx hy a.property.1 (sub_nonneg.mpr a.property.2) (by ring)
    · intro hall x hx y hy a b ha hb hab
      have ha' : a ≤ 1 := by linarith
      have hb' : b = 1 - a := by linarith
      rw [hb']
      have hsub := hall ⟨a, ha, ha'⟩
      change blend a '' ((K : Set E) ×ˢ (K : Set E)) ⊆ (K : Set E) at hsub
      exact hsub ⟨(x, y), ⟨hx, hy⟩, rfl⟩
  rw [heq]
  exact isClosed_iInter fun a => isClosed_le (hF a.val) continuous_id

/-- In particular this applies to the closed unit disk and its double in
the Euclidean plane. All three geometric conditions refer to actual sets. -/
theorem normalizedBodies_compact (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] :
    IsCompact {K : NonemptyCompacts E |
      Metric.closedBall (0 : E) 1 ⊆ (K : Set E) ∧
      (K : Set E) ⊆ Metric.closedBall (0 : E) 2 ∧ Convex ℝ (K : Set E)} := by
  have houter := NonemptyCompacts.isCompact_subsets_of_isCompact
    (isCompact_closedBall (0 : E) (2 : ℝ))
  have hinner := NonemptyCompacts.isClosed_supersets (Metric.closedBall (0 : E) 1)
  convert houter.inter_right (hinner.inter (isClosed_convex_nonemptyCompacts E)) using 1
  ext K
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  tauto

end OpaqueSets
