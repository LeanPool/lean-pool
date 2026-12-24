/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import LeanPool.OhbaNRW.Counting
public import LeanPool.OhbaNRW.Singletons

/-!
# Proposition 4.9 of Noel–Reed–Wu

* `MinCex.exists_deficient`: for a proper colouring onto the colours, acceptable on all
  multi-vertex classes, the bipartite graph `B_f` has a set `T` of classes violating Hall's
  condition such that fewer than `θ` singletons have their class outside `T`
  (the argument of Lemma 2.3 together with Claim 2.4).
* `MinCex.prop49` (**Proposition 4.9**).
-/

@[expose] public section

open Finset

namespace OhbaNRW

variable {V C : Type*} [DecidableEq V] [DecidableEq C]

namespace MinCex

variable {p : V → ℕ} {S : Finset V} {L : V → Finset C} {k : ℕ}

/-- A Hall violator of maximum deficiency, with few singletons outside it. -/
theorem exists_deficient [Nonempty C] (h : MinCex p S L k) {f : V → C} (hfp : IsProper p S f)
    (hsurj : S.image f = cols S L)
    (hfa : ∀ v ∈ S, f v ∉ L v → ∀ w ∈ S, f w = f v → w = v) :
    ∃ T ⊆ cols S L, #(T.biUnion (common S L f)) < #T ∧
      #(S.filter (fun x => IsSingleton p S x ∧ f x ∉ T)) < #S - #(cols S L) := by
  set N : Finset C → Finset C := fun T => T.biUnion (common S L f) with hNdef
  have hfc : ∀ v ∈ S, f v ∈ cols S L := fun v hv => hsurj ▸ mem_image_of_mem f hv
  by_cases hall : ∀ T ⊆ cols S L, #T ≤ #(N T)
  · obtain ⟨m, hm, hmI⟩ := exists_injOn_of_hall (cols S L) (common S L f) hall
    exfalso
    apply h.not_col
    refine ⟨fun v => m (f v), ?_, ?_⟩
    · intro v hv
      exact (mem_filter.1 (hmI (f v) (hfc v hv))).2 v (mem_cls.2 ⟨hv, rfl⟩)
    · intro u hu v hv hp he
      exact hfp u hu v hv hp (hm (mem_coe.2 (hfc u hu)) (mem_coe.2 (hfc v hv)) he)
  simp only [not_forall, not_le] at hall
  obtain ⟨T0, hT0, hT0lt⟩ := hall
  obtain ⟨T, hTpow, hTmax⟩ := exists_max_image (cols S L).powerset
    (fun T => (#T : ℤ) - #(N T)) ⟨T0, mem_powerset.2 hT0⟩
  have hTcols : T ⊆ cols S L := mem_powerset.1 hTpow
  have hTdef : (#(N T) : ℤ) < #T := by
    have := hTmax T0 (mem_powerset.2 hT0)
    have : ((#(N T0) : ℕ) : ℤ) < #T0 := by exact_mod_cast hT0lt
    linarith
  refine ⟨T, hTcols, by exact_mod_cast hTdef, ?_⟩
  by_contra hsing
  rw [not_lt] at hsing
  have hhall : ∀ T' ⊆ cols S L \ T,
      #T' ≤ #(T'.biUnion (fun d => common S L f d \ N T)) := by
    intro T' hT'
    have hdisj : Disjoint T T' := by
      rw [disjoint_left]
      intro d hdT hdT'
      exact (mem_sdiff.1 (hT' hdT')).2 hdT
    have hU := hTmax (T ∪ T') (mem_powerset.2 (union_subset hTcols
      (hT'.trans sdiff_subset)))
    have hNU : N (T ∪ T') = N T ∪ (T'.biUnion (fun d => common S L f d \ N T)) := by
      ext e
      simp only [hNdef]
      constructor
      · intro he
        obtain ⟨d, hd, hed⟩ := mem_biUnion.1 he
        by_cases heN : e ∈ T.biUnion (common S L f)
        · exact mem_union_left _ heN
        · rcases mem_union.1 hd with hdT | hdT'
          · exact absurd (mem_biUnion.2 ⟨d, hdT, hed⟩) heN
          · exact mem_union_right _ (mem_biUnion.2 ⟨d, hdT', mem_sdiff.2 ⟨hed, heN⟩⟩)
      · intro he
        rcases mem_union.1 he with he | he
        · obtain ⟨d, hd, hed⟩ := mem_biUnion.1 he
          exact mem_biUnion.2 ⟨d, mem_union_left _ hd, hed⟩
        · obtain ⟨d, hd, hed⟩ := mem_biUnion.1 he
          exact mem_biUnion.2 ⟨d, mem_union_right _ hd, (mem_sdiff.1 hed).1⟩
    have hdisj2 : Disjoint (N T) (T'.biUnion (fun d => common S L f d \ N T)) := by
      rw [disjoint_left]
      intro e he he'
      obtain ⟨d, -, hd⟩ := mem_biUnion.1 he'
      exact (mem_sdiff.1 hd).2 he
    rw [hNU, card_union_of_disjoint hdisj2, card_union_of_disjoint hdisj] at hU
    push_cast at hU
    linarith
  obtain ⟨m, hm, hmI⟩ := exists_injOn_of_hall (cols S L \ T)
    (fun d => common S L f d \ N T) hhall
  exact h.false_of_claim24 hfp hsurj hfa T hm
    (fun d hd => ⟨(mem_sdiff.1 (hmI d hd)).1, (mem_sdiff.1 (hmI d hd)).2⟩) hsing

/-- **Proposition 4.9.** If the colour `c` misses the list of the singleton `x`, there is a set
`X` of singletons with `#singletons + 1 ≤ #X + θ` (i.e. `|X| ≥ k + 1 - b - θ`) and
`|⋃_{v ∈ X} L(v)| ≤ 2k - |N_B(c)|`. -/
theorem prop49 [Nonempty C] (h : MinCex p S L k) (hmax : IsMaximalBad p S L) {c : C}
    (hc : c ∈ cols S L) {x : V} (hx : IsSingleton p S x) (hcx : c ∉ L x) :
    ∃ X ⊆ singletons p S, #(singletons p S) + 1 ≤ #X + (#S - #(cols S L)) ∧
      #(X.biUnion L) + #(nbhd S L c) ≤ 2 * k := by
  obtain ⟨f', hf1, hf2⟩ := hmax x hx.1 c hc hcx
  have hf'L : ∀ v ∈ S, f' v ∉ L v → v = x ∧ f' v = c := by
    intro v hv hvL
    have := hf1 v hv
    by_cases hvx : v = x
    · subst hvx
      rw [Function.update_self, mem_insert] at this
      exact ⟨rfl, this.resolve_right hvL⟩
    · rw [Function.update_of_ne hvx] at this
      exact absurd this hvL
  have hf'c : ∀ v ∈ S, f' v ∈ cols S L := by
    intro v hv
    by_cases hvL : f' v ∈ L v
    · exact subset_biUnion_of_mem L hv hvL
    · rw [(hf'L v hv hvL).2]
      exact hc
  obtain ⟨g, hgp, hgs, hgv⟩ := h.exists_surjective hf2 hf'c
  have hgL : ∀ v ∈ S, g v ∉ L v → v = x ∧ g v = c := by
    intro v hv hvL
    rcases hgv v hv with h1 | ⟨h1, -⟩
    · exact absurd h1 hvL
    · rw [h1] at hvL ⊢
      exact hf'L v hv hvL
  have hxcls : cls S g (g x) = {x} := cls_eq_of_isSingleton hx hgp
  have hfa : ∀ v ∈ S, g v ∉ L v → ∀ w ∈ S, g w = g v → w = v := by
    intro v hv hvL w hw hwv
    obtain ⟨rfl, -⟩ := hgL v hv hvL
    have : w ∈ cls S g (g v) := mem_cls.2 ⟨hw, hwv⟩
    rw [hxcls] at this
    exact mem_singleton.1 this
  obtain ⟨T, hTcols, hNT, hsing⟩ := h.exists_deficient hgp hgs hfa
  set N := T.biUnion (common S L g) with hNdef
  have hcommon_N : ∀ d ∈ T, common S L g d ⊆ N := fun d hd => subset_biUnion_of_mem _ hd
  obtain ⟨c0, hc0T, hc0N⟩ : ∃ c0 ∈ T, c0 ∉ N := by
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    have := card_le_card (fun d hd => hcon d hd : T ⊆ N)
    omega
  obtain ⟨w, hwcls, hc0w⟩ : ∃ w ∈ cls S g c0, c0 ∉ L w := by
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    exact hc0N (hcommon_N c0 hc0T (mem_filter.2 ⟨hTcols hc0T, hcon⟩))
  obtain ⟨hwS, hgw⟩ := mem_cls.1 hwcls
  obtain ⟨-, hgwc⟩ := hgL w hwS (by rw [hgw]; exact hc0w)
  have hc0c : c0 = c := hgw.symm.trans hgwc
  subst hc0c
  -- every class of `T` has a vertex missing `c`
  have hmiss : ∀ d ∈ T, ∃ y ∈ cls S g d, c0 ∉ L y := by
    intro d hd
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    exact hc0N (hcommon_N d hd (mem_filter.2 ⟨hc, hcon⟩))
  have : Nonempty V := ⟨x⟩
  choose! φ hφcls hφc using hmiss
  have hmaps : Set.MapsTo φ (T : Set C) ((S \ nbhd S L c0 : Finset V) : Set V) := by
    intro d hd
    exact mem_sdiff.2 ⟨(mem_cls.1 (hφcls d hd)).1, fun hn => hφc d hd (mem_nbhd.1 hn).2⟩
  have hinj : Set.InjOn φ T := by
    intro d hd e he hde
    rw [← (mem_cls.1 (hφcls d hd)).2, ← (mem_cls.1 (hφcls e he)).2, hde]
  have hT1 := card_le_card_of_injOn φ hmaps hinj
  rw [card_sdiff_of_subset (show nbhd S L c0 ⊆ S from filter_subset _ _)] at hT1
  have hScard := h.card_eq
  have hnb : #(nbhd S L c0) ≤ #S := card_le_card (filter_subset _ _)
  -- the set `X`
  refine ⟨(singletons p S).filter (fun y => g y ∈ T), filter_subset _ _, ?_, ?_⟩
  · have hsplit := card_filter_add_card_filter_not (s := singletons p S) (fun y => g y ∈ T)
    have hout : #((singletons p S).filter (fun y => ¬ g y ∈ T)) ≤
        #(S.filter (fun y => IsSingleton p S y ∧ g y ∉ T)) := by
      apply card_le_card
      intro y hy
      obtain ⟨hy1, hy2⟩ := mem_filter.1 hy
      obtain ⟨hyS, hys⟩ := mem_filter.1 hy1
      exact mem_filter.2 ⟨hyS, hys, hy2⟩
    omega
  · have hsub : ((singletons p S).filter (fun y => g y ∈ T)).biUnion L ⊆ N := by
      intro e he
      obtain ⟨y, hy, hey⟩ := mem_biUnion.1 he
      obtain ⟨hy1, hyT⟩ := mem_filter.1 hy
      obtain ⟨hyS, hys⟩ := mem_filter.1 hy1
      have hcl := cls_eq_of_isSingleton hys hgp
      have := hcommon_N (g y) hyT
      rw [common_eq_of_cls_eq hyS hcl] at this
      exact this hey
    have := card_le_card hsub
    omega

end MinCex

end OhbaNRW
