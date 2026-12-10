/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.PartitionOfUnity
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.Convex.PathConnected
/-!
# Small fibers and approximate factorization through an interval

A compact-domain map with small fibers has uniform small preimages of
sufficiently small target sets. A continuous interval-valued function can be
approximated through any sufficiently small-fiber interval quotient. The
approximating function is constructed from a finite partition of unity.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology unitInterval
open scoped BigOperators

namespace TopologyByExample.ArcLike

/-- Fibers have pairwise distances strictly less than the specified scale. -/
def HasSmallFibers {X Y : Type*} [PseudoMetricSpace X] (f : X → Y) (ε : ℝ) : Prop :=
  ∀ x y, f x = f y → dist x y < ε

/-- Small fibers on a compact domain have uniform small inverse images of close target pairs. -/
theorem HasSmallFibers.exists_uniform_control {X Y : Type*} [MetricSpace X]
    [CompactSpace X] [MetricSpace Y] {f : X → Y} {ε : ℝ}
    (hf : Continuous f) (hsmall : HasSmallFibers f ε) :
    ∃ δ > 0, ∀ x y, dist (f x) (f y) < δ → dist x y < ε := by
  let K : Set (X × X) := {p | ε ≤ dist p.1 p.2}
  have hK : IsCompact K :=
    (isClosed_le continuous_const (continuous_fst.dist continuous_snd)).isCompact
  by_cases hne : K.Nonempty
  · obtain ⟨p, hp, _, hmin⟩ := hK.exists_sInf_image_eq_and_le hne
      ((hf.comp continuous_fst).dist (hf.comp continuous_snd)).continuousOn
    have hpos : 0 < dist (f p.1) (f p.2) := by
      apply dist_pos.mpr
      intro he
      exact not_lt_of_ge hp (hsmall p.1 p.2 he)
    refine ⟨dist (f p.1) (f p.2), hpos, fun x y hxy ↦ ?_⟩
    by_contra h
    exact not_lt_of_ge (hmin (x, y) (not_lt.mp h)) hxy
  · refine ⟨1, zero_lt_one, fun x y _ ↦ ?_⟩
    by_contra h
    exact hne ⟨(x, y), not_lt.mp h⟩

/-- A function with uniformly small variation on fibers can be approximated
through an interval map. -/
theorem exists_approximate_factor_of_fiber_variation {X : Type*} [TopologicalSpace X]
    [CompactSpace X] (g h : C(X, I)) (hh : Function.Surjective h) {η : ℝ} (hη : 0 < η)
    (hvar : ∀ x y, h x = h y → dist (g x) (g y) < η / 2) :
    ∃ f : C(I, I), ∀ x, dist (g x) (f (h x)) < η := by
  classical
  choose a ha using hh
  let U : I → Set I := fun y ↦
    (h '' {x | η / 2 ≤ dist (g x) (g (a y))})ᶜ
  have hU (y : I) : IsOpen (U y) :=
    (h.continuous.isClosedMap _ (isClosed_le continuous_const
      (g.continuous.dist continuous_const))).isOpen_compl
  have hyU (y : I) : y ∈ U y := by
    rintro ⟨x, hx, he⟩
    exact not_lt_of_ge hx (hvar x (a y) (he.trans (ha y).symm))
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover U hU
    (fun y _ ↦ mem_iUnion.mpr ⟨y, hyU y⟩)
  let V : T → Set I := fun y ↦ U y.val
  have hV : (univ : Set I) ⊆ ⋃ y : T, V y := by
    intro y hy
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp (hT hy)
    exact mem_iUnion.mpr ⟨⟨z, hz⟩, hyz⟩
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ V (fun y ↦ hU y) hV
  have hsum (y : I) : ∑ i : T, ρ i y = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ y)
  let F : I → ℝ := fun y ↦ ∑ i : T, ρ i y * (g (a i.val) : ℝ)
  have hF : Continuous F := continuous_finsetSum _ fun i _ ↦
    (ρ i).continuous.mul continuous_const
  have hFI (y : I) : F y ∈ I := by
    constructor
    · exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (ρ.nonneg i y) (g (a i.val)).property.1
    · calc
        F y ≤ ∑ i : T, ρ i y * 1 := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (g (a i.val)).property.2 (ρ.nonneg i y)
        _ = 1 := by simpa using hsum y
  refine ⟨⟨fun y ↦ ⟨F y, hFI y⟩, hF.subtype_mk _⟩, fun x ↦ ?_⟩
  change |(g x : ℝ) - F (h x)| < η
  have hbound (i : T) :
      |ρ i (h x) * ((g x : ℝ) - g (a i.val))| ≤ ρ i (h x) * (η / 2) := by
    by_cases hz : ρ i (h x) = 0
    · simp [hz]
    · have hmem : h x ∈ U i.val := hρ i (subset_tsupport _ (by exact hz))
      have hdist : dist (g x) (g (a i.val)) < η / 2 := by
        by_contra he
        exact hmem ⟨x, not_lt.mp he, rfl⟩
      rw [abs_mul, abs_of_nonneg (ρ.nonneg i (h x))]
      exact mul_le_mul_of_nonneg_left hdist.le (ρ.nonneg i (h x))
  calc
    |(g x : ℝ) - F (h x)| = |∑ i : T, ρ i (h x) * ((g x : ℝ) - g (a i.val))| := by
      congr 1
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul, F]
    _ ≤ ∑ i : T, |ρ i (h x) * ((g x : ℝ) - g (a i.val))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : T, ρ i (h x) * (η / 2) := Finset.sum_le_sum fun i _ ↦ hbound i
    _ = η / 2 := by rw [← Finset.sum_mul, hsum, one_mul]
    _ < η := half_lt_self hη

/-- Every continuous interval-valued map on a compact metric space factors approximately through
all sufficiently small-fiber continuous interval surjections. -/
theorem exists_approximate_interval_factor {X : Type*} [MetricSpace X] [CompactSpace X]
    (g : C(X, I)) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ h : C(X, I), Function.Surjective h → HasSmallFibers h ε →
      ∃ f : C(I, I), ∀ x, dist (g x) (f (h x)) < η := by
  obtain ⟨ε, hε, hg⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous g.continuous) (η / 2) (half_pos hη)
  refine ⟨ε, hε, fun h hh hsmall ↦ exists_approximate_factor_of_fiber_variation g h hh hη ?_⟩
  intro x y he
  exact hg (hsmall x y he)

end TopologyByExample.ArcLike
