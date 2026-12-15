/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.SineResolution

/-!
# Subcontinua and paths in a radial sine resolution

A compact connected set meeting the inserted interval and its complement
contains that entire interval. Consequently every restriction of projection
to a subcontinuum has connected fibres. Paths cannot leave the inserted
interval, by the sine-curve obstruction already proved in the library.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology Real

namespace TopologyByExample.SineInsertion

variable {X : Type*} [MetricSpace X] (p : X)

/-- A subcontinuum crossing the exceptional fibre contains the entire inserted interval. -/
theorem fiber_subset_of_crossing {S : Set (Resolution p)} (hSc : IsCompact S)
    (hS : IsPreconnected S) {a b : Resolution p} (ha : a ∈ S) (hb : b ∈ S)
    (hap : projection p a = p) (hbp : projection p b ≠ p) :
    projection p ⁻¹' {p} ⊆ S := by
  rw [← range_fiberEmbedding]
  rintro z ⟨t, rfl⟩
  rw [← hSc.isClosed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  have hbpos : 0 < dist (projection p b) p := dist_pos.mpr hbp
  obtain ⟨r, hr, hsin⟩ := SineCurves.exists_mem_Ioc_sin_inv_eq t.property
    (lt_min (half_pos hε) hbpos)
  let d : Resolution p → ℝ := fun w ↦ dist (projection p w) p
  have hd : Continuous d := (projection p).continuous.dist continuous_const
  have hzero : 0 ∈ d '' S := ⟨a, ha, by simp [d, hap]⟩
  have hright : d b ∈ d '' S := mem_image_of_mem d hb
  obtain ⟨w, hw, hwr⟩ := (hS.image d hd.continuousOn).Icc_subset hzero hright
    ⟨hr.1.le, hr.2.trans (min_le_right _ _)⟩
  have hwp : projection p w ≠ p := by
    intro he
    have hz : d w = 0 := by simp [d, he]
    linarith [hr.1]
  have hwy : w.val.2 = t.val := by
    rw [w.property.2.resolve_left hwp]
    change sin (d w)⁻¹ = t.val
    rw [hwr, hsin]
  refine ⟨w, hw, ?_⟩
  rw [dist_comm]
  change dist w.val (p, t.val) < ε
  rw [Prod.dist_eq, hwy, dist_self]
  have hwr' : dist w.val.1 p = r := hwr
  rw [hwr', max_eq_left hr.1.le]
  exact (hr.2.trans (min_le_left _ _)).trans_lt (half_lt_self hε)

/-- A subcontinuum meets each projection fibre in a connected set. -/
theorem isPreconnected_inter_fiber {S : Set (Resolution p)} (hSc : IsCompact S)
    (hS : IsPreconnected S) (x : X) :
    IsPreconnected (S ∩ projection p ⁻¹' {x}) := by
  by_cases hx : x = p
  · subst x
    by_cases hsub : S ⊆ projection p ⁻¹' {p}
    · simpa only [inter_eq_left.mpr hsub] using hS
    · obtain ⟨b, hb, hbp⟩ := not_subset.mp hsub
      by_cases hne : (S ∩ projection p ⁻¹' {p}).Nonempty
      · obtain ⟨a, ha, hap⟩ := hne
        have hfull := fiber_subset_of_crossing p hSc hS ha hb hap hbp
        rw [inter_eq_right.mpr hfull]
        exact hasConnectedFibers_projection p p
      · rw [not_nonempty_iff_eq_empty.mp hne]
        exact isPreconnected_empty
  · rw [fiber_eq_singleton p hx]
    exact (show (S ∩ {graphPoint p x}).Subsingleton from
      fun _ ha _ hb ↦ (mem_singleton_iff.mp ha.2).trans
        (mem_singleton_iff.mp hb.2).symm).isPreconnected

/-- The projection restricted to any subcontinuum is again monotone. -/
theorem hasConnectedFibers_restriction {S : Set (Resolution p)} (hSc : IsCompact S)
    (hS : IsPreconnected S) : HasConnectedFibers (fun z : S ↦ projection p z.val) := by
  intro x
  apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
  have he : Subtype.val '' ((fun z : S ↦ projection p z.val) ⁻¹' {x}) =
      S ∩ projection p ⁻¹' {x} := by
    ext z
    simp [and_comm]
  rw [he]
  exact isPreconnected_inter_fiber p hSc hS x

/-- A path that meets the inserted interval cannot leave it. -/
theorem projection_eq_of_joined {a b : Resolution p} (h : Joined a b)
    (ha : projection p a = p) : projection p b = p := by
  let F : Resolution p → ℝ × ℝ := fun z ↦ (dist (projection p z) p, z.val.2)
  have hF : Continuous F :=
    ((projection p).continuous.dist continuous_const).prodMk
      (continuous_snd.comp continuous_subtype_val)
  have hj : JoinedIn (range F) (F a) (F b) := by
    simpa only [image_univ] using (joinedIn_univ.mpr h).map hF.continuousOn
  have hz := SineCurves.fst_eq_zero_of_joinedIn
    (X := range F) (fun z ⟨w, hw⟩ ↦ hw ▸ dist_nonneg)
    (by
      rintro z ⟨w, rfl⟩ hpos
      exact w.property.2.resolve_left (fun he ↦ by simp [F, projection, he] at hpos))
    hj (by simp [F, ha])
  exact dist_eq_zero.mp hz

/-- The exceptional-point predicate is constant along a path. -/
theorem projection_eq_iff_of_joined {a b : Resolution p} (h : Joined a b) :
    projection p a = p ↔ projection p b = p :=
  ⟨projection_eq_of_joined p h, projection_eq_of_joined p h.symm⟩

end TopologyByExample.SineInsertion
