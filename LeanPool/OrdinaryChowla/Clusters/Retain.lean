/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Clusters.Enlarge

/-! # Retaining targets with at least three quarters adjacency -/

@[expose] public section
noncomputable section
open Finset
namespace Chowla.Clusters

variable {α : Type*} [DecidableEq α]

open scoped Classical in
/-- Points in `S` to which `u` is unrelated. -/
def missing (S : Finset (Pt α)) (R : Pt α → Pt α → Prop) (u : Pt α) :=
  S.filter fun v => ¬ R u v

open scoped Classical in
/-- Ordered pairs of points in `S` outside the relation. -/
def missingPairs (S : Finset (Pt α)) (R : Pt α → Pt α → Prop) :=
  (S ×ˢ S).filter fun z => ¬ R z.1 z.2

/-- Points related to at least three quarters of the set. -/
def retained (S : Finset (Pt α)) (R : Pt α → Pt α → Prop) :=
  S.filter fun u => 4 * (missing S R u).card ≤ S.card

omit [DecidableEq α] in
lemma missing_eq (S : Finset (Pt α)) (R : Pt α → Pt α → Prop) :
    (missingPairs S R).card = ∑ u ∈ S, (missing S R u).card := by
  classical
  have h := Finset.sum_product S S (fun z => if ¬ R z.1 z.2 then 1 else (0 : ℕ))
  simpa only [missingPairs, missing, sum_boole, Nat.cast_id] using h

omit [DecidableEq α] in
lemma retain_half {S : Finset (Pt α)} {R : Pt α → Pt α → Prop}
    (hs : 0 < S.card) (hm : 8 * (missingPairs S R).card ≤ S.card ^ 2) :
    S.card ≤ 2 * (retained S R).card := by
  classical
  let T := S \ retained S R
  have he : T.card * S.card ≤ 4 * (missingPairs S R).card := by
    rw [missing_eq, mul_sum]
    calc
      _ = ∑ _ ∈ T, S.card := by rw [sum_const_nat (fun _ _ => rfl)]
      _ ≤ ∑ u ∈ T, 4 * (missing S R u).card := by
        refine sum_le_sum fun u hu => ?_
        obtain ⟨h₁, h₂⟩ := mem_sdiff.mp hu
        exact le_of_not_ge fun h => h₂ (mem_filter.mpr ⟨h₁, h⟩)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.zero_le _)
  have hsmall : 2 * T.card ≤ S.card := by
    apply le_of_mul_le_mul_right _ hs
    nlinarith only [hm, he]
  have hsub : retained S R ⊆ S := filter_subset _ _
  have hadd : T.card + (retained S R).card = S.card := card_sdiff_add_card_eq_card hsub
  omega

omit [DecidableEq α] in
/-- Two retained points have two common neighbours of distinct labels.
The neighbours need not themselves have been retained. -/
lemma retained_common {S : Finset (Pt α)} {R : Pt α → Pt α → Prop}
    {u v : Pt α} {L : ℕ} (hthin : Thin S L) (hL : 2 * L < S.card)
    (hu : u ∈ retained S R) (hv : v ∈ retained S R) :
    ∃ a ∈ S, ∃ b ∈ S, a.2 ≠ b.2 ∧ R u a ∧ R v a ∧ R u b ∧ R v b := by
  classical
  let T := S \ (missing S R u ∪ missing S R v)
  have ht : T ⊆ S := sdiff_subset
  have hlarge : L < T.card := by
    have h₁ := (mem_filter.mp hu).2
    have h₂ := (mem_filter.mp hv).2
    have h₃ := card_union_le (missing S R u) (missing S R v)
    have hsub : missing S R u ∪ missing S R v ⊆ S :=
      union_subset (filter_subset _ _) (filter_subset _ _)
    have h₄ : T.card + (missing S R u ∪ missing S R v).card = S.card :=
      card_sdiff_add_card_eq_card hsub
    omega
  have hstrong : Strong T T := by
    by_contra hn
    have hc := (hthin.mono ht).card_le_of_weak hn
    rw [inter_self] at hc
    exact hlarge.not_ge hc
  have hgood (a) (ha : a ∈ T) : R u a ∧ R v a := by
    obtain ⟨h₁, h₂⟩ := mem_sdiff.mp ha
    exact ⟨by_contra (fun h => h₂ (mem_union_left _ (mem_filter.mpr ⟨h₁, h⟩))),
      by_contra (fun h => h₂ (mem_union_right _ (mem_filter.mpr ⟨h₁, h⟩)))⟩
  obtain ⟨a, ha, -, b, hb, -, hne⟩ := strong_iff.mp hstrong
  exact ⟨a, ht ha, b, ht hb, hne, (hgood a ha).1, (hgood a ha).2, hgood b hb⟩

omit [DecidableEq α] in
/-- Retain a cluster in the targets of a partially specified matching.
Cardinalities and failures are measured on the source, so all occurrences
are counted even if the same target is offered by another edge. -/
theorem Frame.retain_image (F : Frame α) {C : ℝ} {S : Finset (Pt α)} {z : Pt α}
    (hC : 0 ≤ C) (hs : F.Small (F.grow C)) (hc : F.Cluster C S) (hz : z ∈ S)
    (hL : 2 * width C < S.card) (g : Pt α → Pt α)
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
    obtain ⟨c, hc', d, hd, hne, hac, hbc, had, hbd⟩ :=
      retained_common (F.thin_cluster hc) hL ha hb
    exact F.common hs (F.grow_nonneg hC) (hp _ (hsub ha)) (hp _ (hsub hb)) (hp _ hc') (hp _ hd)
      (by rw [hl c hc', hl d hd]; exact hne) hac hbc had hbd
  · rw [card_image_of_injOn (hi.mono hsub)]
    exact retain_half (card_pos.mpr ⟨z, hz⟩) h₂
  · intro v hv
    obtain ⟨a, ha, he⟩ := mem_image.mp hv
    exact ⟨a, hsub ha, he⟩

end Chowla.Clusters
