/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.MillerCantorWindows
public import LeanPool.TopologyByExample.Theorems.MillerLocalSubcontinua
public import LeanPool.TopologyByExample.Theorems.MillerComposantProjections
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Fresh points on closed connected separators of the Miller continuum

Countably many one-sided isolated Cantor coordinates are discarded with the
occupied composants. At a remaining point of a separator, boundary bumping
gives a local subcontinuum. A vertical piece has uncountably many heights;
a piece crossing fibres projects onto an interval, where the Cantor-coordinate
Baire argument avoids the previous curves and occupied composants together.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section
open Set Topology Filter

namespace TopologyByExample.MillerTheory

/-- A composant is preconnected, since all its defining continua contain its base point. -/
theorem isPreconnected_composant {X : Type*} [TopologicalSpace X] (x : X) :
    IsPreconnected (composant x) := by
  apply isPreconnected_of_forall x
  rintro y ⟨K, hKc, hK, hKp, hx, hy⟩
  exact ⟨K, fun z hz ↦ ⟨K, hKc, hK, hKp, hx, hz⟩, hx, hy, hK⟩

end TopologyByExample.MillerTheory

namespace TopologyByExample.MillerPlane

/-- Cantor coordinates isolated from at least one side within the Cantor set. -/
def exceptionalCoordinates : Set cantorSet :=
  {x | 𝓝[cantorSet ∩ Ioi (x : ℝ)] (x : ℝ) = ⊥ ∨
    𝓝[cantorSet ∩ Iio (x : ℝ)] (x : ℝ) = ⊥}

/-- There are only countably many exceptional coordinates. -/
theorem countable_exceptionalCoordinates : exceptionalCoordinates.Countable := by
  have h := (countable_setOfPred_isolated_right_within (s := cantorSet)).union
    (countable_setOfPred_isolated_left_within (s := cantorSet))
  apply (h.preimage Subtype.val_injective).mono
  intro x hx
  exact hx.elim (fun h ↦ Or.inl ⟨x.property, h⟩) (fun h ↦ Or.inr ⟨x.property, h⟩)

/-- A nonexceptional coordinate has a Cantor point strictly before every larger coordinate. -/
theorem exists_cantor_between_right {x : cantorSet} (hx : x ∉ exceptionalCoordinates)
    {y : ℝ} (hxy : (x : ℝ) < y) : ∃ z : cantorSet, (z : ℝ) ∈ Ioo (x : ℝ) y := by
  have hn : (𝓝[cantorSet ∩ Ioi (x : ℝ)] (x : ℝ)).NeBot :=
    ⟨fun h ↦ hx (Or.inl h)⟩
  obtain ⟨z, hz, hzy⟩ := hn.nonempty_of_mem (inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hxy)))
  exact ⟨⟨z, hz.1⟩, hz.2, hzy⟩

/-- A nonexceptional coordinate has a Cantor point strictly after every smaller coordinate. -/
theorem exists_cantor_between_left {x : cantorSet} (hx : x ∉ exceptionalCoordinates)
    {y : ℝ} (hyx : y < (x : ℝ)) : ∃ z : cantorSet, (z : ℝ) ∈ Ioo y (x : ℝ) := by
  have hn : (𝓝[cantorSet ∩ Iio (x : ℝ)] (x : ℝ)).NeBot :=
    ⟨fun h ↦ hx (Or.inr h)⟩
  obtain ⟨z, hz, hyz⟩ := hn.nonempty_of_mem (inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hyx)))
  exact ⟨⟨z, hz.1⟩, hyz, hz.2⟩

/-- A separator of the continuum meets a composant avoiding any countable list. -/
theorem exists_separator_point_avoiding_composants {B : Set (ℝ × ℝ)}
    (hB : MillerTheory.SeparatingSet ((Subtype.val : carrier → ℝ × ℝ) ⁻¹' B))
    {D : Set carrier} (hD : D.Countable) :
    ∃ p : carrier, p.val ∈ B ∧ ∀ q ∈ D, p ∉ composant q := by
  obtain ⟨q, _, hq⟩ := indecomposable_carrier.exists_new_composant hD
    isOpen_univ Set.univ_nonempty
  obtain ⟨p, hpB, hpq⟩ := hB.inter_nonempty (MillerTheory.isPreconnected_composant q)
    (dense_composant q)
  exact ⟨p, hpB, fun z hz hpz ↦ hq z hz
    (indecomposable_carrier.mem_composant_trans hpz (mem_composant_symm hpq))⟩

/-- A separator of the actual continuum cannot be a singleton, even as a plane set. -/
theorem not_subsingleton_of_separating_carrier {B : Set (ℝ × ℝ)}
    (hB : MillerTheory.SeparatingSet ((Subtype.val : carrier → ℝ × ℝ) ⁻¹' B)) :
    ¬ B.Subsingleton := by
  obtain ⟨p, hpB, _⟩ := exists_separator_point_avoiding_composants hB countable_empty
  obtain ⟨q, hqB, hq⟩ := exists_separator_point_avoiding_composants hB (countable_singleton p)
  intro hs
  have he : q = p := Subtype.ext (hs hqB hpB)
  exact hq p (mem_singleton p) (he ▸ mem_composant_self p)

/-- A horizontal open Cantor window in a connected projection permits simultaneous avoidance. -/
theorem exists_fresh_point_over_window {ι : Type*} [Countable ι]
    {B : Set (ℝ × ℝ)} {J : ι → Set (ℝ × ℝ)}
    (hJ : ∀ n, IsMeagre {x : cantorSet | ∃ y : ℝ, ((x : ℝ), y) ∈ J n ∩ B})
    {D : Set carrier} (hD : D.Countable) {R : Set (ℝ × ℝ)} (hRB : R ⊆ B)
    (hRy : ∀ p ∈ R, p.2 ∈ Icc (-1 : ℝ) 1)
    {U : Set cantorSet} (hU : IsOpen U) (hUne : U.Nonempty)
    (hUR : ∀ x ∈ U, (x : ℝ) ∈ Prod.fst '' R) :
    ∃ p : carrier, p.val ∈ B ∧ (∀ n, p.val ∉ J n) ∧ ∀ q ∈ D, p ∉ composant q := by
  let : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  have hm := (isMeagre_iUnion hJ).union (isMeagre_stripProjection_composants hD)
  obtain ⟨x, hx, hxU⟩ := (dense_of_mem_residual hm).exists_mem_open hU hUne
  obtain ⟨p, hpR, hpx⟩ := hUR x hxU
  have hpK : p ∈ carrier := by
    have h := mem_carrier_vertical x ⟨p.2, hRy p hpR⟩
    simpa [← hpx] using h
  refine ⟨⟨p, hpK⟩, hRB hpR, ?_, ?_⟩
  · intro n hpn
    exact hx (Or.inl (mem_iUnion.mpr ⟨n, p.2, by simpa [← hpx] using hpn, by
      simpa [← hpx] using hRB hpR⟩))
  · intro q hq hpq
    apply hx
    right
    refine ⟨(x, ⟨p.2, hRy p hpR⟩), ?_, rfl⟩
    refine mem_iUnion.mpr ⟨q, mem_iUnion.mpr ⟨hq, ?_⟩⟩
    have he : verticalPoint x ⟨p.2, hRy p hpR⟩ = ⟨p, hpK⟩ := by
      apply Subtype.ext
      simp [verticalPoint, ← hpx]
    change verticalPoint x ⟨p.2, hRy p hpR⟩ ∈ composant q
    exact he.symm ▸ hpq

/-- A nontrivial vertical piece has a point avoiding countably many thin curves. -/
theorem exists_fresh_point_vertical {ι : Type*} [Countable ι]
    {x : cantorSet} {y : VerticalHeight}
    {D : Set carrier} (hD : ∀ q ∈ D, verticalPoint x y ∉ composant q)
    {R : Set (ℝ × ℝ)} (hRc : IsPreconnected R) (hRn : ¬R.Subsingleton)
    (hRx : ∀ p ∈ R, p.1 = (x : ℝ)) (hRy : ∀ p ∈ R, p.2 ∈ Icc (-1 : ℝ) 1)
    {J : ι → Set (ℝ × ℝ)} (hJ : ∀ n, {t : ℝ | ((x : ℝ), t) ∈ J n}.Countable) :
    ∃ p : carrier, p.val ∈ R ∧ (∀ n, p.val ∉ J n) ∧ ∀ q ∈ D, p ∉ composant q := by
  have hunc : ¬(Prod.snd '' R).Countable := by
    intro hc
    have hs := hc.isTotallyDisconnected _ subset_rfl
      (hRc.image Prod.snd continuous_snd.continuousOn)
    exact hRn (fun u hu v hv ↦ Prod.ext ((hRx u hu).trans (hRx v hv).symm)
      (hs (mem_image_of_mem _ hu) (mem_image_of_mem _ hv)))
  have hcnt := countable_iUnion hJ
  obtain ⟨t, ⟨p, hpR, hpt⟩, ht⟩ := not_subset.mp (show
      ¬ Prod.snd '' R ⊆ ⋃ n, {t : ℝ | ((x : ℝ), t) ∈ J n} from
    fun h ↦ hunc (hcnt.mono h))
  have hpK : p ∈ carrier := by
    simpa [← hRx p hpR] using mem_carrier_vertical x ⟨p.2, hRy p hpR⟩
  have he : (⟨p, hpK⟩ : carrier) = verticalPoint x ⟨p.2, hRy p hpR⟩ := by
    apply Subtype.ext
    simp [verticalPoint, ← hRx p hpR]
  refine ⟨⟨p, hpK⟩, hpR, ?_, ?_⟩
  · intro n hpn
    apply ht
    exact mem_iUnion.mpr ⟨n, by simpa [← hpt, ← hRx p hpR] using hpn⟩
  · intro q hq hpq
    rw [he] at hpq
    exact hD q hq (vertical_fibre_saturated hpq y)

/-- Actual fresh-point selection on a closed connected separator, for a countable curve history. -/
theorem exists_fresh_point {ι : Type*} [Countable ι]
    {B : Set (ℝ × ℝ)} (hBc : IsClosed B)
    (hBp : IsPreconnected B)
    (hBs : MillerTheory.SeparatingSet ((Subtype.val : carrier → ℝ × ℝ) ⁻¹' B))
    {J : ι → Set (ℝ × ℝ)}
    (hJy : ∀ n p, p ∈ J n → p.2 ∈ Ioo (-1 : ℝ) 1)
    (hJf : ∀ n (x : cantorSet), {y : ℝ | ((x : ℝ), y) ∈ J n}.Countable)
    (hJb : ∀ n, IsMeagre {x : cantorSet | ∃ y : ℝ, ((x : ℝ), y) ∈ J n ∩ B})
    {D : Set carrier} (hD : D.Countable) :
    ∃ p : carrier, p.val ∈ B ∧ (∀ n, p.val ∉ J n) ∧ ∀ q ∈ D, p ∉ composant q := by
  let E := (fun x : cantorSet ↦ verticalPoint x ⟨0, by norm_num⟩) '' exceptionalCoordinates
  have hE : E.Countable := countable_exceptionalCoordinates.image _
  obtain ⟨p, hpB, hp⟩ := exists_separator_point_avoiding_composants hBs (hD.union hE)
  have hpD : ∀ q ∈ D, p ∉ composant q := fun q hq ↦ hp q (Or.inl hq)
  by_cases hpy : p.val.2 ∈ Ioo (-1 : ℝ) 1
  swap
  · exact ⟨p, hpB, fun n hn ↦ hpy (hJy n p.val hn), hpD⟩
  let x : cantorSet := ⟨p.val.1, fst_mem_cantorSet p.property ⟨hpy.1.le, hpy.2.le⟩⟩
  let y : VerticalHeight := ⟨p.val.2, hpy.1.le, hpy.2.le⟩
  have hpxy : p = verticalPoint x y := Subtype.ext (Prod.eta p.val).symm
  have hx : x ∉ exceptionalCoordinates := by
    intro hxE
    exact hp _ (Or.inr ⟨x, hxE, rfl⟩)
      (hpxy ▸ verticalPoint_mem_composant x ⟨0, by norm_num⟩ y)
  obtain ⟨R, hpR, hRB, _, hRc, hRn⟩ := MillerTheory.exists_local_subcontinuum hBc hBp
    (not_subsingleton_of_separating_carrier hBs) hpB
    ((isOpen_Ioo.preimage continuous_snd).mem_nhds hpy)
  have hRy : ∀ z ∈ R, z.2 ∈ Icc (-1 : ℝ) 1 :=
    fun z hz ↦ ⟨(hRB hz).2.1.le, (hRB hz).2.2.le⟩
  by_cases hRx : ∀ z ∈ R, z.1 = (x : ℝ)
  · obtain ⟨q, hqR, hqJ, hqD⟩ := exists_fresh_point_vertical
      (x := x) (y := y) (hpxy ▸ hpD) hRc hRn hRx hRy (fun n ↦ hJf n x)
    exact ⟨q, (hRB hqR).1, hqJ, hqD⟩
  push Not at hRx
  obtain ⟨q, hqR, hqx⟩ := hRx
  have hi := (hRc.image Prod.fst continuous_fst.continuousOn).ordConnected
  have hxR : (x : ℝ) ∈ Prod.fst '' R := mem_image_of_mem _ hpR
  rcases lt_or_gt_of_ne hqx with hqx | hxq
  · obtain ⟨z, hz⟩ := exists_cantor_between_left hx hqx
    apply exists_fresh_point_over_window hJb hD (fun z hz ↦ (hRB hz).1) hRy
      (isOpen_Ioo.preimage continuous_subtype_val) ⟨z, hz⟩
    intro z hz
    exact hi.out (mem_image_of_mem _ hqR) hxR ⟨hz.1.le, hz.2.le⟩
  · obtain ⟨z, hz⟩ := exists_cantor_between_right hx hxq
    apply exists_fresh_point_over_window hJb hD (fun z hz ↦ (hRB hz).1) hRy
      (isOpen_Ioo.preimage continuous_subtype_val) ⟨z, hz⟩
    intro z hz
    exact hi.out hxR (mem_image_of_mem _ hqR) ⟨hz.1.le, hz.2.le⟩

end TopologyByExample.MillerPlane
