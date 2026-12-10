/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.NestedSubcontinua
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Instances.Rat

/-!
# Countable linear covers and continuumwise density

A countable cover by compact sets continuously injected into the real line
provides an actual countable set meeting every nondegenerate subcontinuum.
Baire category finds one cover member with relative interior in the
subcontinuum; boundary bumping finds a smaller nondegenerate connected set
inside it. Its real coordinate contains an interval and hence a rational.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology

namespace TopologyByExample

/-- A countable compact cover with an injective continuous real coordinate on each piece. -/
structure CountableLinearCover (X : Type*) [TopologicalSpace X] where
  /-- The compact pieces. -/
  piece : ℕ → Set X
  /-- Each piece is compact. -/
  compact : ∀ n, IsCompact (piece n)
  /-- The pieces cover the space. -/
  covers : ∀ x, ∃ n, x ∈ piece n
  /-- A continuous real coordinate on each piece. -/
  coordinate : ∀ n, C(piece n, ℝ)
  /-- Each coordinate distinguishes the points of its piece. -/
  injective : ∀ n, Function.Injective (coordinate n)

/-- A compact space with an injective real coordinate has a one-piece linear cover. -/
def CountableLinearCover.ofRealInjection {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (g : C(X, ℝ)) (hg : Function.Injective g) : CountableLinearCover X where
  piece _ := univ
  compact _ := isCompact_univ
  covers _ := ⟨0, mem_univ _⟩
  coordinate _ := g.comp ⟨Subtype.val, continuous_subtype_val⟩
  injective _ := hg.comp Subtype.val_injective

namespace CountableLinearCover

variable {X : Type*} [MetricSpace X] (D : CountableLinearCover X)

/-- Points with rational coordinate in at least one compact piece. -/
def rationalSet : Set X :=
  ⋃ n, Subtype.val '' ((D.coordinate n) ⁻¹' range (fun q : ℚ ↦ (q : ℝ)))

/-- Injectivity of the coordinates makes the rational-coordinate set countable. -/
theorem countable_rationalSet : D.rationalSet.Countable :=
  countable_iUnion fun n ↦ ((countable_range (fun q : ℚ ↦ (q : ℝ))).preimage
    (D.injective n)).image Subtype.val

/-- Rational-coordinate points meet every nondegenerate subcontinuum. -/
theorem rationalSet_meets_subcontinuum {S : Set X} (hSc : IsCompact S)
    (hS : IsPreconnected S) (hSn : ¬S.Subsingleton) : (S ∩ D.rationalSet).Nonempty := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hSc
  let : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS
  obtain ⟨a₀, ha₀, b₀, hb₀, hab₀⟩ := Set.not_subsingleton_iff.mp hSn
  let : Nontrivial S := ⟨⟨⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩,
    fun he ↦ hab₀ (congrArg Subtype.val he)⟩⟩
  let : ConnectedSpace S := ⟨inferInstance⟩
  have hclosed (n : ℕ) : IsClosed (Subtype.val ⁻¹' D.piece n : Set S) :=
    (D.compact n).isClosed.preimage continuous_subtype_val
  have hcover : (⋃ n, Subtype.val ⁻¹' D.piece n : Set S) = univ := by
    apply eq_univ_of_forall
    intro z
    obtain ⟨n, hn⟩ := D.covers z.val
    exact mem_iUnion.mpr ⟨n, hn⟩
  obtain ⟨n, a, ha⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcover
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds ha)
  obtain ⟨b, hba⟩ := exists_ne a
  have hab : 0 < dist a b := dist_pos.mpr hba.symm
  let r := min (ε / 2) (dist a b / 2)
  have hr : 0 < r := lt_min (half_pos hε) (half_pos hab)
  have hre : r < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hrb : r < dist a b := (min_le_right _ _).trans_lt (half_lt_self hab)
  obtain ⟨C, hC, hCc, hCn⟩ := exists_nontrivial_preconnected_closedBall a b hr hrb
  have hmem (z : C) : z.val.val ∈ D.piece n := by
    change z.val ∈ Subtype.val ⁻¹' D.piece n
    apply interior_subset
    apply hball
    exact (Metric.mem_closedBall.mp (hC z.property)).trans_lt hre
  let j : C → D.piece n := fun z ↦ ⟨z.val.val, hmem z⟩
  have hj : Continuous j :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  let g : C → ℝ := fun z ↦ D.coordinate n (j z)
  have hg : Continuous g := (D.coordinate n).continuous.comp hj
  have hginj : Function.Injective g := by
    intro z w he
    exact Subtype.ext (Subtype.ext
      (congrArg (fun t : D.piece n ↦ t.val) (D.injective n he)))
  let : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.mp hCc
  obtain ⟨u, hu, v, hv, huv⟩ := Set.not_subsingleton_iff.mp hCn
  let u' : C := ⟨u, hu⟩
  let v' : C := ⟨v, hv⟩
  have hne : g u' ≠ g v' := fun he ↦ huv (congrArg Subtype.val (hginj he))
  have hrat : ∃ z : C, ∃ q : ℚ, g z = q := by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨q, huq, hqv⟩ := exists_rat_btwn hlt
      obtain ⟨z, hz⟩ := (isPreconnected_range hg).Icc_subset
        (mem_range_self u') (mem_range_self v') ⟨huq.le, hqv.le⟩
      exact ⟨z, q, hz⟩
    · obtain ⟨q, hvq, hqu⟩ := exists_rat_btwn hlt
      obtain ⟨z, hz⟩ := (isPreconnected_range hg).Icc_subset
        (mem_range_self v') (mem_range_self u') ⟨hvq.le, hqu.le⟩
      exact ⟨z, q, hz⟩
  obtain ⟨z, q, hz⟩ := hrat
  exact ⟨z.val.val, z.val.property,
    mem_iUnion.mpr ⟨n, j z, ⟨q, hz.symm⟩, rfl⟩⟩

include D in
/-- A countable compact linear cover constructs a countable continuumwise-dense set. -/
theorem exists_countable_meets_subcontinua : ∃ E : Set X, E.Countable ∧
    ∀ S : Set X, IsCompact S → IsPreconnected S → ¬S.Subsingleton → (S ∩ E).Nonempty :=
  ⟨D.rationalSet, D.countable_rationalSet, fun _ hSc hS hSn ↦
    D.rationalSet_meets_subcontinuum hSc hS hSn⟩

end CountableLinearCover
end TopologyByExample
