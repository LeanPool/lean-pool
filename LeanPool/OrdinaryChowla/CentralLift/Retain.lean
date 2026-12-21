/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.CentralLift.Comparison

/-! # Movement when a bounded number of common neighbours is required -/

@[expose] public section
noncomputable section
open Finset Chowla.Clusters
namespace Chowla.CentralLift

variable {α ι : Type*} [DecidableEq α]

omit [DecidableEq α] in
private lemma many_common {S : Finset (Pt α)} {R : Pt α → Pt α → Prop}
    {u v : Pt α} {m : ℕ} (hL : 2 * m < S.card)
    (hu : u ∈ retained S R) (hv : v ∈ retained S R) :
    ∃ T ⊆ S, m < T.card ∧ (∀ a ∈ T, R u a) ∧ (∀ a ∈ T, R v a) := by
  classical
  let T := S \ (missing S R u ∪ missing S R v)
  have ht : T ⊆ S := sdiff_subset
  have hlarge : m < T.card := by
    have h₁ := (mem_filter.mp hu).2
    have h₂ := (mem_filter.mp hv).2
    have h₃ := card_union_le (missing S R u) (missing S R v)
    have hsub : missing S R u ∪ missing S R v ⊆ S :=
      union_subset (filter_subset _ _) (filter_subset _ _)
    have h₄ : T.card + (missing S R u ∪ missing S R v).card = S.card :=
      card_sdiff_add_card_eq_card hsub
    omega
  refine ⟨T, ht, hlarge, ?_, ?_⟩
  · intro a ha
    obtain ⟨h₁, h₂⟩ := mem_sdiff.mp ha
    exact by_contra fun h => h₂ (mem_union_left _ (mem_filter.mpr ⟨h₁, h⟩))
  · intro a ha
    obtain ⟨h₁, h₂⟩ := mem_sdiff.mp ha
    exact by_contra fun h => h₂ (mem_union_right _ (mem_filter.mpr ⟨h₁, h⟩))

omit [DecidableEq α] in
theorem System.retain_image (F : System α ι) {C : ℝ} {S : Finset (Pt α)} {z : Pt α}
    (hs : F.Small (F.grow C)) (hc : F.Cluster C S) (hz : z ∈ S)
    (hL : 2 * F.occupancy < S.card) (g : Pt α → Pt α)
    (hl : ∀ a ∈ S, (g a).2 = a.2) (hi : Set.InjOn g (S : Set (Pt α)))
    (h₁ : 4 * (missing S (fun a b => F.D (F.grow C) (g a) (g b)) z).card ≤ S.card)
    (h₂ : 8 * (missingPairs S (fun a b => F.D (F.grow C) (g a) (g b))).card ≤ S.card ^ 2) :
    ∃ T, F.Cluster (F.outer C) T ∧ g z ∈ T ∧ S.card ≤ 2 * T.card ∧
      ∀ v ∈ T, ∃ a ∈ S, g a = v := by
  classical
  let R (a b : Pt α) := F.D (F.grow C) (g a) (g b)
  let U := retained S R
  have hsub : U ⊆ S := filter_subset _ _
  have hp (v) (hv : v ∈ S) : (g v).2 ∈ F.P := (hl v hv).symm ▸ hc.1 _ hv
  have hz' : z ∈ U := mem_filter.mpr ⟨hz, h₁⟩
  refine ⟨U.image g, ⟨?_, ?_⟩, mem_image_of_mem _ hz', ?_, ?_⟩
  · intro v hv
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hv
    exact hp _ (hsub ha)
  · intro u hu v hv
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hu
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hv
    obtain ⟨T, ht, hlarge, ha', hb'⟩ := many_common hL ha hb
    have hmany : F.occupancy < (T.image g).card := by
      rw [card_image_of_injOn (hi.mono ht)]
      exact hlarge
    apply F.common hs (hp _ (hsub ha)) (hp _ (hsub hb)) hmany
    · intro v hv
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hv
      exact hp z (ht hz)
    · intro v hv
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hv
      exact ha' z hz
    · intro v hv
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hv
      exact hb' z hz
  · rw [card_image_of_injOn (hi.mono hsub)]
    exact retain_half (card_pos.mpr ⟨z, hz⟩) h₂
  · intro v hv
    obtain ⟨a, ha, he⟩ := mem_image.mp hv
    exact ⟨a, hsub ha, he⟩

end Chowla.CentralLift
