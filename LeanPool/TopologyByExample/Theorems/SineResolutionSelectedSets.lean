/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.SimultaneousSineResolutionAtomic
public import Mathlib.Topology.Instances.Rat

/-!
# The next countable continuumwise-dense selected set

Take rational heights on each inserted interval. A subcontinuum with
nondegenerate projection contains a whole selected fibre by atomicity.
A vertical nondegenerate subcontinuum has an interval of heights and hence
contains a rational height. This constructs the next selected set rather
than assuming a new continuumwise-dense set exists.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology

namespace TopologyByExample.SineInsertion

variable {X : Type*} [MetricSpace X] (D : Set X)

/-- The rational heights in the inserted interval. -/
def rationalHeights : Set Height := Subtype.val ⁻¹' range (fun q : ℚ ↦ (q : ℝ))

/-- The set of rational heights is countable. -/
theorem countable_rationalHeights : rationalHeights.Countable :=
  (countable_range (fun q : ℚ ↦ (q : ℝ))).preimage Subtype.val_injective

/-- The next selected set consists of rational points on all inserted fibres. -/
def nextSelected : Set (Simultaneous D) :=
  ⋃ d : D, simultaneousFiberEmbedding D d '' rationalHeights

/-- A countable collection of inserted intervals supplies a countable next selected set. -/
theorem countable_nextSelected [Countable D] : (nextSelected D).Countable :=
  countable_iUnion fun d ↦ countable_rationalHeights.image (simultaneousFiberEmbedding D d)

/-- The next selected set meets every nondegenerate subcontinuum. -/
theorem isContinuumwiseDense_nextSelected (hD : IsContinuumwiseDense D) :
    IsContinuumwiseDense (nextSelected D) := by
  intro S hSc hS hSn
  let R := simultaneousProjection D '' S
  have hRc : IsCompact R := hSc.image (simultaneousProjection D).continuous
  have hR : IsPreconnected R := hS.image _ (simultaneousProjection D).continuous.continuousOn
  by_cases hRn : R.Subsingleton
  · obtain ⟨a, ha, b, hb, hab⟩ := Set.not_subsingleton_iff.mp hSn
    let x := simultaneousProjection D a
    have hsame (z : Simultaneous D) (hz : z ∈ S) : simultaneousProjection D z = x :=
      hRn (mem_image_of_mem _ hz) (mem_image_of_mem _ ha)
    have hx : x ∈ D := by
      by_contra hx
      have hsingle := simultaneousFiber_eq_singleton D hx
      have ha' : a ∈ simultaneousProjection D ⁻¹' {x} := hsame a ha
      have hb' : b ∈ simultaneousProjection D ⁻¹' {x} := hsame b hb
      rw [hsingle] at ha' hb'
      exact hab ((mem_singleton_iff.mp ha').trans (mem_singleton_iff.mp hb').symm)
    let d : D := ⟨x, hx⟩
    let H : Simultaneous D → ℝ := fun z ↦ (z.val.2 d).val
    have hH : Continuous H := continuous_subtype_val.comp ((continuous_apply d).comp
      (continuous_snd.comp continuous_subtype_val))
    have hne : H a ≠ H b := fun he ↦ hab
      (eq_of_selected_projection D (hsame a ha) (hsame b hb) he)
    have hrat : ∃ z ∈ S, ∃ q : ℚ, H z = q := by
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
        obtain ⟨z, hz, he⟩ := (hS.image H hH.continuousOn).Icc_subset
          (mem_image_of_mem H ha) (mem_image_of_mem H hb) ⟨hq1.le, hq2.le⟩
        exact ⟨z, hz, q, he⟩
      · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
        obtain ⟨z, hz, he⟩ := (hS.image H hH.continuousOn).Icc_subset
          (mem_image_of_mem H hb) (mem_image_of_mem H ha) ⟨hq1.le, hq2.le⟩
        exact ⟨z, hz, q, he⟩
    obtain ⟨z, hz, q, hq⟩ := hrat
    have he : simultaneousFiberEmbedding D d (z.val.2 d) = z := by
      apply eq_of_selected_projection D (d := d)
        (z := simultaneousFiberEmbedding D d (z.val.2 d)) rfl (hsame z hz)
      simp [simultaneousFiberEmbedding]
    exact ⟨z, hz, mem_iUnion.mpr ⟨d, z.val.2 d, ⟨q, hq.symm⟩, he⟩⟩
  · obtain ⟨x, ⟨a, ha, hax⟩, hx⟩ := hD R hRc hR hRn
    have hbad : ∃ b ∈ S, simultaneousProjection D b ≠ x := by
      by_contra hbad
      push Not at hbad
      apply hRn
      rintro y ⟨b, hb, rfl⟩ z ⟨c, hc, rfl⟩
      exact (hbad b hb).trans (hbad c hc).symm
    obtain ⟨b, hb, hbx⟩ := hbad
    let d : D := ⟨x, hx⟩
    let t : Height := ⟨0, by norm_num⟩
    have hfull := simultaneousFiber_subset_of_crossing D hSc hS (d := d) ha hb hax hbx
    refine ⟨simultaneousFiberEmbedding D d t, hfull rfl, ?_⟩
    exact mem_iUnion.mpr ⟨d, t, ⟨0, by simp [t]⟩, rfl⟩

end TopologyByExample.SineInsertion
