/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.MillerComposants
public import LeanPool.TopologyByExample.Theorems.DispersionPoint

/-!
# Wide connectedness from countable composant intersections

A widely connected space is preconnected and every nondegenerate connected
subset is dense. A connected subset of a compact Hausdorff space whose
intersection with each composant is countable has this property. Nontrivial
widely connected T1 spaces remain connected after removal of one point and
therefore have no dispersion point.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology TopologicalSpace

namespace TopologyByExample

/-- Every nondegenerate connected subset of a widely connected space is dense. -/
class WidelyConnectedSpace (X : Type*) [TopologicalSpace X] : Prop
    extends PreconnectedSpace X where
  /-- The density requirement applies only to sets with at least two points. -/
  dense_of_preconnected : ∀ S : Set X, IsPreconnected S → ¬S.Subsingleton → Dense S

variable {X : Type*} [TopologicalSpace X]

/-- Countable intersections with composants force a nondegenerate connected subset to be dense. -/
theorem dense_of_countable_composant_intersections [CompactSpace X] [T2Space X]
    {M S : Set X} (hM : ∀ x : X, (M ∩ composant x).Countable)
    (hSM : S ⊆ M) (hS : IsPreconnected S) (hSn : ¬S.Subsingleton) : Dense S := by
  rw [dense_iff_closure_eq]
  by_contra hproper
  obtain ⟨x, hx, y, hy, hxy⟩ := Set.not_subsingleton_iff.mp hSn
  have hsub : S ⊆ M ∩ composant x := by
    intro z hz
    exact ⟨hSM hz, closure S, isClosed_closure.isCompact, hS.closure, hproper,
      subset_closure hx, subset_closure hz⟩
  exact hxy ((hM x).isTotallyDisconnected S hsub hS hx hy)

/-- A connected subspace meeting each composant countably is widely connected. -/
theorem widelyConnectedSpace_of_countable_composant_intersections
    [CompactSpace X] [T2Space X] {M : Set X} (hMc : IsPreconnected M)
    (hM : ∀ x : X, (M ∩ composant x).Countable) : WidelyConnectedSpace M where
  isPreconnected_univ := (isPreconnected_iff_preconnectedSpace.mp hMc).isPreconnected_univ
  dense_of_preconnected S hS hSn := by
    apply IsInducing.subtypeVal.dense_iff.mpr
    have hnon : ¬(Subtype.val '' S : Set X).Subsingleton := by
      intro hs
      apply hSn
      intro x hx y hy
      exact Subtype.ext (hs (mem_image_of_mem _ hx) (mem_image_of_mem _ hy))
    have hd := dense_of_countable_composant_intersections hM
      (show (Subtype.val '' S : Set X) ⊆ M from by rintro _ ⟨x, _, rfl⟩; exact x.property)
      (hS.image Subtype.val continuous_subtype_val.continuousOn) hnon
    exact fun x ↦ hd x.val

/-- Removing one point from a widely connected T1 space leaves a connected set. -/
theorem WidelyConnectedSpace.isPreconnected_puncture [T1Space X] [WidelyConnectedSpace X]
    (p : X) : IsPreconnected ({p}ᶜ : Set X) := by
  rw [isPreconnected_closed_iff]
  intro U V hU hV hcover hUne hVne
  by_contra hdis
  obtain ⟨u, hup, hu⟩ := hUne
  obtain ⟨v, hvp, hv⟩ := hVne
  have huv : ∀ x ∈ U ∩ V, x = p := by
    intro x hx
    by_contra hxp
    exact hdis ⟨x, hxp, hx⟩
  have hcov : insert p U ∪ insert p V = (univ : Set X) := by
    apply eq_univ_of_forall
    intro x
    by_cases hxp : x = p
    · exact Or.inl (Or.inl hxp)
    · exact (hcover hxp).imp Or.inr Or.inr
  have hinter : (insert p U ∩ insert p V).Subsingleton := by
    intro x hx y hy
    have hpoint (z : X) (hz : z ∈ insert p U ∩ insert p V) : z = p := by
      rcases hz.1 with he | hu'
      · exact he
      rcases hz.2 with he | hv'
      · exact he
      exact huv z ⟨hu', hv'⟩
    exact (hpoint x hx).trans (hpoint y hy).symm
  have hconn : IsPreconnected (insert p U) :=
    isPreconnected_left_of_closed_cover (isClosed_singleton.union hU)
      (isClosed_singleton.union hV) hcov
      hinter.isPreconnected
  have hnon : ¬(insert p U).Subsingleton := fun hs ↦
    hup (hs (Or.inr hu) (Or.inl rfl))
  have hd := WidelyConnectedSpace.dense_of_preconnected (insert p U) hconn hnon
  have hUc : IsClosed (insert p U) := isClosed_singleton.union hU
  have hvU : v ∈ insert p U := hUc.closure_eq ▸ hd v
  rcases hvU with he | hvU
  · exact hvp he
  · exact hvp (huv v ⟨hvU, hv⟩)

/-- A nontrivial widely connected T1 space has no dispersion point. -/
theorem WidelyConnectedSpace.not_hasDispersionPoint [T1Space X] [Nontrivial X]
    [WidelyConnectedSpace X] : ¬HasDispersionPoint X := by
  intro h
  obtain ⟨p, hp⟩ := h.exists_point
  have hsub := hp _ subset_rfl (WidelyConnectedSpace.isPreconnected_puncture p)
  have hfin : (univ : Set X).Finite := (hsub.finite.insert p).subset (by
    intro x _
    by_cases hx : x = p
    · exact Or.inl hx
    · exact Or.inr hx)
  have hall := isPreconnected_univ.isDiscrete_iff_subsingleton.mp hfin.isDiscrete
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  exact hxy (hall (mem_univ x) (mem_univ y))

end TopologyByExample
