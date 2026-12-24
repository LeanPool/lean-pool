/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import LeanPool.OhbaNRW.Counting
public import LeanPool.OhbaNRW.Singletons

/-!
# Corollaries 4.5, 4.7, 4.8 and Lemma 4.6 of Noel–Reed–Wu

* `freq`: the set of frequent colours.
* `MinCex.frequent_of_forall_singleton` (Corollary 4.5, the direction not given by Lemma 4.1).
* `MinCex.card_freq_add_lt` (**Lemma 4.6**): fewer than `b = k - #singletons` frequent colours.
  The step "there are at least `k` frequent colours under `L''`" uses Proposition 4.3 for the
  modified lists `L''` (Proposition 4.3 does not use maximality of the lists).
* `MinCex.three_mul_le` (Corollaries 4.7 and 4.8): `3b + (k - b) ≤ 2k + 1`.
-/

@[expose] public section

open Finset

namespace OhbaNRW

variable {V C : Type*} [DecidableEq V] [DecidableEq C]

instance (p : V → ℕ) (S : Finset V) (L : V → Finset C) (k : ℕ) :
    DecidablePred (IsFrequent p S L k) := fun c => by
  unfold IsFrequent
  infer_instance

/-- The frequent colours. -/
def freq (p : V → ℕ) (S : Finset V) (L : V → Finset C) (k : ℕ) : Finset C :=
  (cols S L).filter (IsFrequent p S L k)

namespace MinCex

variable {p : V → ℕ} {S : Finset V} {L : V → Finset C} {k : ℕ}

/-- **Corollary 4.5** (one direction): a colour available for every singleton is frequent. -/
theorem frequent_of_forall_singleton [Nonempty C] (h : MinCex p S L k) {c : C}
    (hall : ∀ v, IsSingleton p S v → c ∈ L v) : IsFrequent p S L k c := by
  refine Or.inr (h.card_cols_sub_le_singletons.trans (card_le_card ?_))
  intro y hy
  obtain ⟨hyS, hys⟩ := mem_filter.1 hy
  exact mem_filter.2 ⟨hyS, hys, hall y hys⟩

omit [DecidableEq V] in
/-- Distinct vertices, one of them a singleton, lie in different parts. -/
theorem part_ne_of_singleton {u v : V} (hu : IsSingleton p S u) (hv : v ∈ S) (huv : u ≠ v) :
    p u ≠ p v := by
  classical
  exact fun hp => huv (hu.2 v hv hp.symm).symm

/-- **Lemma 4.6.** With maximal lists there are fewer than `b = k - #singletons` frequent
colours. -/
theorem card_freq_add_lt [Nonempty C] (h : MinCex p S L k) (hmax : IsMaximalBad p S L) :
    #(freq p S L k) + #(singletons p S) < k := by
  by_contra hcon
  rw [not_lt] at hcon
  have hsk := h.card_singletons_le
  have hθ := h.card_cols_lt
  have hθs := h.card_cols_sub_le_singletons
  have hs0 : 0 < #(singletons p S) := by omega
  have hmemS : ∀ v ∈ (singletons p S), v ∈ S ∧ IsSingleton p S v := fun v hv => mem_filter.1 hv
  have enough : k - #(singletons p S) ≤ #(freq p S L k) := by omega
  obtain ⟨Ab, hAbFr, hAbcard⟩ := exists_subset_card_eq enough
  have hAbcols : Ab ⊆ cols S L := hAbFr.trans (filter_subset _ _)
  have hAbsing : ∀ c ∈ Ab, ∀ v, IsSingleton p S v → c ∈ L v := fun c hc v hv =>
    h.frequent_mem_singleton hmax (hAbcols hc) (mem_filter.1 (hAbFr hc)).2 hv
  -- distinct representatives `c_v ∈ L(v) - A_b` of the singletons
  obtain ⟨σ, hσinj, hσL⟩ := exists_injOn_of_card_le_lists (S := (singletons p S))
    (L := fun v => L v \ Ab) (fun v hv => by
      have := le_card_sdiff Ab (L v)
      have := h.list_card v (hmemS v hv).1
      omega)
  have hσAb : ∀ v ∈ (singletons p S), σ v ∉ Ab := fun v hv => (mem_sdiff.1 (hσL v hv)).2
  set A := Ab ∪ (singletons p S).image σ with hAdef
  have hdisjA : Disjoint Ab ((singletons p S).image σ) := by
    rw [disjoint_left]
    intro c hc hc'
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hc'
    exact hσAb v hv hc
  have hAcard : #A = k := by
    rw [hAdef, card_union_of_disjoint hdisjA, card_image_of_injOn hσinj, hAbcard]
    omega
  -- the lists `L''`
  obtain ⟨L'', hL''def⟩ : ∃ L'' : V → Finset C,
      L'' = fun v => if IsSingleton p S v then A else L v := ⟨_, rfl⟩
  have hL''s : ∀ v, IsSingleton p S v → L'' v = A := fun v hv => by
    rw [hL''def]
    exact ite_eq_left hv
  have hL''n : ∀ v, ¬ IsSingleton p S v → L'' v = L v := fun v hv => by
    rw [hL''def]
    exact ite_eq_right hv
  have hL''col : Colourable p S L'' := by
    by_contra hnc
    have h'' : MinCex p S L'' k := ⟨h.ih, h.parts, h.card_le, fun v hv => by
      by_cases hvs : IsSingleton p S v
      · rw [hL''s v hvs, hAcard]
      · rw [hL''n v hvs]
        exact h.list_card v hv, hnc⟩
    obtain ⟨v0, hv0⟩ : (singletons p S).Nonempty := card_pos.1 hs0
    obtain ⟨hv0S, hv0s⟩ := hmemS v0 hv0
    have hAcols : A ⊆ cols S L'' := by
      intro c hc
      exact mem_biUnion.2 ⟨v0, hv0S, by rw [hL''s v0 hv0s]; exact hc⟩
    have hθ'' := h''.card_cols_sub_le_singletons
    have := h''.card_frequent_lt A hAcols (fun c hc => Or.inr (hθ''.trans (card_le_card (by
      intro y hy
      obtain ⟨hyS, hys⟩ := mem_filter.1 hy
      exact mem_filter.2 ⟨hyS, hys, by rw [hL''s y hys]; exact hc⟩))))
    omega
  obtain ⟨f'', hf''L, hf''p⟩ := hL''col
  set U := (singletons p S).image f'' with hUdef
  have hUA : U ⊆ A := by
    intro c hc
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hc
    have := hf''L v (hmemS v hv).1
    rwa [hL''s v (hmemS v hv).2] at this
  have hf''inj : Set.InjOn f'' (singletons p S) := by
    intro x hx y hy hxy
    by_contra hne
    exact hf''p x (hmemS x hx).1 y (hmemS y hy).1
      (part_ne_of_singleton (hmemS x hx).2 (hmemS y hy).1 hne) hxy
  have hUcard : #U = #(singletons p S) := card_image_of_injOn hf''inj
  have hnotU : ∀ v ∈ S, ¬ IsSingleton p S v → f'' v ∉ U := by
    intro v hv hvs hvU
    obtain ⟨w, hw, hwv⟩ := mem_image.1 hvU
    exact hf''p w (hmemS w hw).1 v hv
      (part_ne_of_singleton (hmemS w hw).2 hv (fun he => hvs (he ▸ (hmemS w hw).2))) hwv
  set S1 := (singletons p S).filter (fun v => σ v ∈ U) with hS1def
  set R := (singletons p S).filter (fun v => σ v ∉ U) with hRdef
  have hS1R : #S1 + #R = #(singletons p S) := card_filter_add_card_filter_not _
  have hUAb : #R ≤ #(U ∩ Ab) := by
    have hsd : U \ Ab ⊆ S1.image σ := by
      intro c hc
      obtain ⟨hcU, hcAb⟩ := mem_sdiff.1 hc
      rcases mem_union.1 (hUA hcU) with h1 | h1
      · exact absurd h1 hcAb
      · obtain ⟨v, hv, rfl⟩ := mem_image.1 h1
        exact mem_image_of_mem σ (mem_filter.2 ⟨hv, hcU⟩)
    have := card_le_card hsd
    have := card_image_le (s := S1) (f := σ)
    have := card_sdiff_add_card_inter U Ab
    omega
  obtain ⟨ψ, hψinj, hψ⟩ := exists_injOn_of_card_le_lists (S := R) (L := fun _ => U ∩ Ab)
    (fun _ _ => hUAb)
  -- the acceptable colouring for `L`
  set f : V → C := fun v =>
    if IsSingleton p S v then (if σ v ∈ U then σ v else ψ v) else f'' v with hfdef
  have hfS1 : ∀ v ∈ (singletons p S), σ v ∈ U → f v = σ v := fun v hv hσ => by
    simp only [f, (hmemS v hv).2, hσ, ite_true]
  have hfR : ∀ v ∈ (singletons p S), σ v ∉ U → f v = ψ v := fun v hv hσ => by
    simp only [f, (hmemS v hv).2, hσ, ite_true, ite_false]
  have hfN : ∀ v, ¬ IsSingleton p S v → f v = f'' v := fun v hv => by
    simp only [f, hv, ite_false]
  have hRmem : ∀ v ∈ (singletons p S), σ v ∉ U → v ∈ R := fun v hv hσ => mem_filter.2 ⟨hv, hσ⟩
  have hfU : ∀ v ∈ (singletons p S), f v ∈ U := by
    intro v hv
    by_cases hσ : σ v ∈ U
    · rw [hfS1 v hv hσ]
      exact hσ
    · rw [hfR v hv hσ]
      exact (mem_inter.1 (hψ v (hRmem v hv hσ))).1
  apply h.not_col
  refine ⟨f, ?_, ?_⟩
  · intro v hv
    by_cases hvs : IsSingleton p S v
    · have hvSing : v ∈ (singletons p S) := mem_filter.2 ⟨hv, hvs⟩
      by_cases hσ : σ v ∈ U
      · rw [hfS1 v hvSing hσ]
        exact (mem_sdiff.1 (hσL v hvSing)).1
      · rw [hfR v hvSing hσ]
        exact hAbsing _ (mem_inter.1 (hψ v (hRmem v hvSing hσ))).2 v hvs
    · rw [hfN v hvs]
      have := hf''L v hv
      rwa [hL''n v hvs] at this
  · intro u hu v hv hp
    by_cases hus : IsSingleton p S u <;> by_cases hvs : IsSingleton p S v
    · have huS : u ∈ (singletons p S) := mem_filter.2 ⟨hu, hus⟩
      have hvS : v ∈ (singletons p S) := mem_filter.2 ⟨hv, hvs⟩
      have huv : u ≠ v := fun he => hp (he ▸ rfl)
      by_cases hσu : σ u ∈ U <;> by_cases hσv : σ v ∈ U
      · rw [hfS1 u huS hσu, hfS1 v hvS hσv]
        exact fun he => huv (hσinj (mem_coe.2 huS) (mem_coe.2 hvS) he)
      · rw [hfS1 u huS hσu, hfR v hvS hσv]
        intro he
        exact hσAb u huS (he ▸ (mem_inter.1 (hψ v (hRmem v hvS hσv))).2)
      · rw [hfR u huS hσu, hfS1 v hvS hσv]
        intro he
        exact hσAb v hvS (he ▸ (mem_inter.1 (hψ u (hRmem u huS hσu))).2)
      · rw [hfR u huS hσu, hfR v hvS hσv]
        exact fun he => huv (hψinj (mem_coe.2 (hRmem u huS hσu))
          (mem_coe.2 (hRmem v hvS hσv)) he)
    · rw [hfN v hvs]
      intro he
      exact hnotU v hv hvs (he ▸ hfU u (mem_filter.2 ⟨hu, hus⟩))
    · rw [hfN u hus]
      intro he
      exact hnotU u hu hus (he ▸ hfU v (mem_filter.2 ⟨hv, hvs⟩))
    · rw [hfN u hus, hfN v hvs]
      exact hf''p u hu v hv hp

omit [DecidableEq C] in
/-- **Corollaries 4.7 and 4.8.** No part has size two, hence `3b + (k - b) ≤ 2k + 1` where
`k - b` is the number of singletons. -/
theorem three_mul_le [Nonempty C] (h : MinCex p S L k) :
    3 * (k - #(singletons p S)) + #(singletons p S) ≤ 2 * k + 1 := by
  classical
  set NS := S.filter (fun v => ¬ IsSingleton p S v) with hNSdef
  have hNS : #(singletons p S) + #NS = #S := card_filter_add_card_filter_not _
  have hScard := h.card_eq
  have hparts3 : ∀ i ∈ NS.image p, 3 ≤ #(NS.filter (fun v => p v = i)) := by
    intro i hi
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hi
    obtain ⟨hvS, hvns⟩ := mem_filter.1 hv
    have hsub : S.filter (fun w => p w = p v) ⊆ NS.filter (fun w => p w = p v) := by
      intro w hw
      obtain ⟨hwS, hpw⟩ := mem_filter.1 hw
      refine mem_filter.2 ⟨mem_filter.2 ⟨hwS, fun hws => hvns ?_⟩, hpw⟩
      have := hws.2 v hvS hpw.symm
      rw [this]
      exact hws
    refine le_trans ?_ (card_le_card hsub)
    by_contra hlt
    rw [not_le] at hlt
    have hvns' := hvns
    simp only [IsSingleton, not_and, not_forall] at hvns'
    obtain ⟨w, hwS, hpw, hwv⟩ := hvns' hvS
    have hsub2 : ({v, w} : Finset V) ⊆ S.filter (fun x => p x = p v) := by
      intro y hy
      rcases mem_insert.1 hy with hy | hy
      · rw [hy]
        exact mem_filter.2 ⟨hvS, rfl⟩
      · rw [mem_singleton.1 hy]
        exact mem_filter.2 ⟨hwS, hpw⟩
    have hpair : ({v, w} : Finset V) = S.filter (fun x => p x = p v) :=
      eq_of_subset_of_card_le hsub2 (by rw [card_pair (Ne.symm hwv)]; omega)
    have hpart : ∀ y ∈ S, p y = p v → y = v ∨ y = w := by
      intro y hy hpy
      have : y ∈ ({v, w} : Finset V) := by rw [hpair]; exact mem_filter.2 ⟨hy, hpy⟩
      simpa using this
    have hd := h.disjoint_of_part_pair hvS hwS (Ne.symm hwv) hpw.symm hpart
    obtain ⟨-, hc2k⟩ := h.disjoint_lists hvS hwS hd
    have hθs := h.card_cols_sub_le_singletons
    obtain ⟨y, hy⟩ : (singletons p S).Nonempty := card_pos.1 (by omega)
    obtain ⟨hyS, hys⟩ := mem_filter.1 hy
    have hfr : ∀ c ∈ L y, IsFrequent p S L k c := by
      intro c hc
      right
      have : 1 ≤ #(S.filter (fun x => IsSingleton p S x ∧ c ∈ L x)) :=
        card_pos.2 ⟨y, mem_filter.2 ⟨hyS, hys, hc⟩⟩
      omega
    have := h.card_frequent_lt (L y) (subset_biUnion_of_mem L hyS) hfr
    have := h.list_card y hyS
    omega
  have hsum : #NS = ∑ i ∈ NS.image p, #(NS.filter (fun v => p v = i)) :=
    card_eq_sum_card_image p NS
  have h3 : 3 * #(NS.image p) ≤ #NS := by
    rw [hsum]
    calc 3 * #(NS.image p) = ∑ _i ∈ NS.image p, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum hparts3
  have hk : k ≤ #(singletons p S) + #(NS.image p) := by
    have hsub : S.image p ⊆ (singletons p S).image p ∪ NS.image p := by
      intro i hi
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hi
      by_cases hvs : IsSingleton p S v
      · exact mem_union_left _ (mem_image_of_mem p (mem_filter.2 ⟨hv, hvs⟩))
      · exact mem_union_right _ (mem_image_of_mem p (mem_filter.2 ⟨hv, hvs⟩))
    have h1 := card_le_card hsub
    have h2 := card_union_le ((singletons p S).image p) (NS.image p)
    have h3 : #((singletons p S).image p) ≤ #(singletons p S) := card_image_le
    have h4 := h.parts
    unfold numParts at h4
    omega
  omega

end MinCex

end OhbaNRW
