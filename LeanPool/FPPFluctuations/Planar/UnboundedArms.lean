/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.IsotropicVariance.Statements.Space.Pt
public import Mathlib.Topology.Connected.PathConnected
import LeanPool.FPPFluctuations.Planar.NotThreeArms
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Subpath

/-!
# The planar three-arms obstruction for unbounded arms

For Lemma `top` of `paper/growth.tex` (lines 151–174), cut each unbounded arm
at a common large circle while retaining a path between its two disk contacts.
-/

public section

namespace FPPFluctuations.Planar

open Set Metric
open scoped unitInterval

/-- The subpath up to the first exit from an open ball stays in the corresponding
closed ball and ends on the sphere. -/
private theorem unbounded_arms_first_exit {X : Type*} [MetricSpace X]
    {a b c : X} {R : ℝ} (γ : Path a b) (ha : a ∈ ball c R) (hb : b ∉ closedBall c R) :
    ∃ t : I, γ t ∈ sphere c R ∧ range (γ.subpath 0 t) ⊆ closedBall c R := by
  let f : I → ℝ := fun s => dist (γ s) c
  have hf : Continuous f := γ.continuous.dist continuous_const
  have h₀ : f 0 < R := by
    simpa only [f, γ.source, mem_ball] using ha
  have h₁ : R ≤ f 1 := by
    apply le_of_lt
    simpa only [f, γ.target, mem_closedBall, not_le] using hb
  have hclosed : IsClosed (f ⁻¹' Ici R) := isClosed_Ici.preimage hf
  obtain ⟨t, ht⟩ := hclosed.isCompact.exists_isLeast ⟨1, h₁⟩
  have htR : R ≤ f t := ht.1
  obtain ⟨s, hs, hsR⟩ := intermediate_value_Icc (unitInterval.nonneg' (t := t))
    hf.continuousOn ⟨h₀.le, htR⟩
  have hst : s = t := hs.2.antisymm (ht.2 (show s ∈ f ⁻¹' Ici R from hsR.ge))
  have htEq : f t = R := hst ▸ hsR
  refine ⟨t, mem_sphere.mpr htEq, ?_⟩
  rw [γ.range_subpath_of_le 0 t unitInterval.nonneg']
  rintro _ ⟨u, hu, rfl⟩
  change f u ≤ R
  apply le_of_not_gt
  intro hRu
  have hut : u = t := hu.2.antisymm (ht.2 (show u ∈ f ⁻¹' Ici R from hRu.le))
  exact hRu.ne (hut ▸ htEq).symm

/-- Three disjoint unbounded arms cannot each touch both disjoint disks while
avoiding their interiors. -/
theorem not_three_unbounded_arms {p q : IsotropicVariance.Pt 1} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hpq : Disjoint (Metric.closedBall p r₁) (Metric.closedBall q r₂))
    {K : Fin 3 → Set (IsotropicVariance.Pt 1)} (hK : ∀ i, IsPathConnected (K i))
    (hKK : Pairwise fun i j => Disjoint (K i) (K j))
    (hKpq : ∀ i, Disjoint (K i) (Metric.ball p r₁ ∪ Metric.ball q r₂))
    (hKp : ∀ i, (K i ∩ Metric.closedBall p r₁).Nonempty)
    (hKq : ∀ i, (K i ∩ Metric.closedBall q r₂).Nonempty)
    (hKu : ∀ i, ¬ Bornology.IsBounded (K i)) : False := by
  choose a ha using hKp
  choose b hb using hKq
  let join := fun i => (hK i).joinedIn (a i) (ha i).1 (b i) (hb i).1
  let γ := fun i => (join i).somePath
  have hγ : ∀ i, range (γ i) ⊆ K i :=
    fun i => range_subset_iff.mpr (join i).somePath_mem
  have hbounded : Bornology.IsBounded
      ((closedBall p r₁ ∪ closedBall q r₂) ∪ ⋃ i, range (γ i)) :=
    (isBounded_closedBall.union isBounded_closedBall).union
      (Bornology.isBounded_iUnion.mpr fun i => (isCompact_range (γ i).continuous).isBounded)
  obtain ⟨R, hR⟩ := (isBounded_iff_subset_ball p).mp hbounded
  have hp : closedBall p r₁ ⊆ ball p R :=
    subset_union_left.trans (subset_union_left.trans hR)
  have hq : closedBall q r₂ ⊆ ball p R :=
    subset_union_right.trans (subset_union_left.trans hR)
  have hγR (i : Fin 3) : range (γ i) ⊆ closedBall p R :=
    (subset_iUnion (fun j => range (γ j)) i).trans
      (subset_union_right.trans (hR.trans ball_subset_closedBall))
  have hexterior (i : Fin 3) : ∃ z ∈ K i, z ∉ closedBall p R :=
    not_subset.mp fun h => hKu i (isBounded_closedBall.subset h)
  choose z hz hzR using hexterior
  let extend := fun i => (hK i).joinedIn (a i) (ha i).1 (z i) (hz i)
  let δ := fun i => (extend i).somePath
  choose t ht htR using fun i => unbounded_arms_first_exit (δ i) (hp (ha i).2) (hzR i)
  let η := fun i => (δ i).subpath 0 (t i)
  have hη (i : Fin 3) : range (η i) ⊆ K i := by
    rw [Path.range_subpath]
    rintro _ ⟨s, _, rfl⟩
    exact (extend i).somePath_mem s
  have haη (i : Fin 3) : a i ∈ range (η i) := by
    simpa only [(δ i).source] using (η i).source_mem_range
  let A := fun i => range (γ i) ∪ range (η i)
  have hAK (i : Fin 3) : A i ⊆ K i := union_subset (hγ i) (hη i)
  refine not_three_arms hr₁ hr₂ hpq hp hq (K := A) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    let : PathConnectedSpace I :=
      isPathConnected_iff_pathConnectedSpace.mp
        ((convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).isPathConnected ⟨0, unitInterval.zero_mem⟩)
    exact (isPathConnected_range (γ i).continuous).union
      (isPathConnected_range (η i).continuous) ⟨a i, (γ i).source_mem_range, haη i⟩
  · intro i j hij
    exact (hKK hij).mono (hAK i) (hAK j)
  · intro i
    exact union_subset (hγR i) (htR i)
  · intro i
    exact (hKpq i).mono_left (hAK i)
  · intro i
    exact ⟨a i, Or.inl (γ i).source_mem_range, (ha i).2⟩
  · intro i
    exact ⟨b i, Or.inl (γ i).target_mem_range, (hb i).2⟩
  · intro i
    exact ⟨δ i (t i), Or.inr (η i).target_mem_range, ht i⟩

end FPPFluctuations.Planar
