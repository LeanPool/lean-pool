/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.BiconnectedBridgeTransfers

/-!
# Regularity of the tree of ultrafilter bridges

An open neighbourhood in the seed and its closed enlargement determine three levels of a
real function. Extending that function continuously on each bridge gives the required open
and closed neighbourhoods of a tree point.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace

namespace TopologyByExample.BiconnectedBridgeTree

variable {B : Type} [TopologicalSpace B] [T1Space B]

omit [T1Space B] in
private theorem seed_neighbourhoods [RegularSpace B] (x : BiconnectedBridgeTree B)
    (V : Set (BiconnectedBridgeTree B)) (hV : IsOpen V) (hx : x ∈ V) :
    ∃ U K : Set B, IsOpen U ∧ IsClosed K ∧ base ⁻¹' {x} ⊆ U ∧ U ⊆ K ∧ K ⊆ base ⁻¹' V := by
  by_cases h : ∃ b, x = base b
  · obtain ⟨b, rfl⟩ := h
    obtain ⟨K, hKn, hK, hKV⟩ := exists_mem_nhds_isClosed_subset
      ((hV.preimage continuous_base).mem_nhds (x := b) hx)
    obtain ⟨U, hUK, hU, hbU⟩ := mem_nhds_iff.mp hKn
    exact ⟨U, K, hU, hK, fun b' hb ↦ base_injective hb ▸ hbU, hUK, hKV⟩
  · refine ⟨∅, ∅, isOpen_empty, isClosed_empty, ?_, Subset.rfl, empty_subset _⟩
    exact fun b hb ↦ (h ⟨b, (show base b = x from hb).symm⟩).elim

/-- The tree over a regular T₁ seed is regular. -/
theorem regularSpace [RegularSpace B] : RegularSpace (BiconnectedBridgeTree B) := by
  classical
  let : T1Space (BiconnectedBridgeTree B) := t1Space
  apply RegularSpace.of_exists_mem_nhds_isClosed_subset
  intro x W hW
  obtain ⟨V, hVW, hV, hx⟩ := mem_nhds_iff.mp hW
  obtain ⟨U, K, hU, hK, hxU, hUK, hKV⟩ := seed_neighbourhoods x V hV hx
  let seed (b : B) : ℝ := if b ∈ U then 0 else if b ∈ K then 1 / 2 else 1
  obtain ⟨f,hf,hc,h₀,h₁⟩ := interpolate {x} Vᶜ isClosed_singleton hV.isClosed_compl
    (disjoint_singleton_left.mpr fun h ↦ h hx) seed
    (fun b hb ↦ ite_eq_left (hxU hb)) (fun b hb ↦ by
      have hbk : b ∉ K := fun hk ↦ hb (hKV hk)
      simp [seed, hbk, show b ∉ U from fun hu ↦ hbk (hUK hu)])
  have hsmall : seed ⁻¹' Iio (1 / 4) = U := by
    ext b
    by_cases hb : b ∈ U <;> by_cases hk : b ∈ K <;> norm_num [seed, hb, hk]
  have hlarge : seed ⁻¹' Iic (3 / 4) = K := by
    ext b
    by_cases hb : b ∈ U <;> by_cases hk : b ∈ K <;> norm_num [seed, hb, hk]
    exact hk (hUK hb)
  have hopen : IsOpen (f ⁻¹' Iio (1 / 4)) := isOpen_iff.mpr ⟨by
    rw [← preimage_comp, hf, hsmall]; exact hU, fun w ↦ isOpen_Iio.preimage (hc w)⟩
  have hclosed : IsClosed (f ⁻¹' Iic (3 / 4)) := isClosed_iff.mpr ⟨by
    rw [← preimage_comp, hf, hlarge]; exact hK, fun w ↦ isClosed_Iic.preimage (hc w)⟩
  have hfx : f x = 0 := h₀ rfl
  refine ⟨f ⁻¹' Iic (3 / 4), mem_of_superset (hopen.mem_nhds (x := x) ?_) ?_, hclosed, ?_⟩
  · change f x < 1 / 4; rw [hfx]; norm_num
  · intro y hy
    change f y < 1 / 4 at hy
    change f y ≤ 3 / 4
    linarith
  · intro y hy
    apply hVW
    by_contra h
    have hf1 : f y = 1 := h₁ h
    change f y ≤ 3 / 4 at hy
    linarith

/-- A continuous real function distinguishes two apexes. -/
theorem not_stronglyConnectedSpace : ¬ StronglyConnectedSpace (BiconnectedBridgeTree B) := by
  let : T1Space (BiconnectedBridgeTree B) := t1Space
  have h01 : (apex 0 : BiconnectedBridgeTree B) ≠ apex 1 :=
    fun h ↦ Nat.zero_ne_one (apex_injective h)
  obtain ⟨f,hf,hc,h₀,h₁⟩ := interpolate {apex 0} {apex 1} isClosed_singleton isClosed_singleton
    (disjoint_singleton.mpr h01) 0 (fun _ _ ↦ rfl) (fun b hb ↦ by
      change base b = apex 1 at hb
      cases hb)
  have hcont : Continuous f := continuous_def.mpr fun V hV ↦ isOpen_iff.mpr ⟨by
    rw [← preimage_comp, hf]; exact hV.preimage continuous_const, fun w ↦ hV.preimage (hc w)⟩
  intro h
  have hh := h.apply_eq_apply (⟨f,hcont⟩ : C(_,ℝ)) (apex 0) (apex 1)
  change f (apex 0) = f (apex 1) at hh
  have ha : f (apex 0) = 0 := h₀ rfl
  have hb : f (apex 1) = 1 := h₁ rfl
  linarith

end TopologyByExample.BiconnectedBridgeTree
