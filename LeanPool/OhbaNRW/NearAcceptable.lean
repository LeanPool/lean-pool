/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import LeanPool.OhbaNRW.Claim24
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.OfScientific

/-!
# Surjective colourings and near-acceptable colourings (Noel–Reed–Wu, §1.1 and §2)

* `MinCex.exists_surjective` (**Proposition 1.13**, in the stronger form produced by its proof):
  a proper colouring `f` into the colours can be modified into a proper colouring `g` onto the
  colours such that every vertex is either acceptably coloured by `g`, or keeps its `f`-colour
  and its `g`-class lies inside its `f`-class.
* `IsFrequent`, `IsNearAcc` (Definitions 2.1, 2.2).
* `MinCex.false_of_nearAcc` (**Lemma 2.3**): a minimal counterexample has no near-acceptable
  colouring.
-/

@[expose] public section

open Finset

namespace OhbaNRW

variable {V C : Type*} [DecidableEq V] [DecidableEq C]

/-- The number of colours `c` at which `g` agrees with `hc` (`g (hc c) = c`). -/
def agree (S : Finset V) (L : V → Finset C) (hc : C → V) (g : V → C) : ℕ :=
  #((cols S L).filter (fun c => g (hc c) = c))

/-- `c` is frequent (Definition 2.1): globally frequent (in at least `k+1` lists) or frequent
among singletons (in the lists of at least `θ = |V| - |C|` singletons). -/
def IsFrequent (p : V → ℕ) (S : Finset V) (L : V → Finset C) (k : ℕ) (c : C) : Prop :=
  k + 1 ≤ #(nbhd S L c) ∨
    #S - #(cols S L) ≤ #(S.filter (fun x => IsSingleton p S x ∧ c ∈ L x))

/-- `f` is near-acceptable (Definition 2.2). -/
def IsNearAcc (p : V → ℕ) (S : Finset V) (L : V → Finset C) (k : ℕ) (f : V → C) : Prop :=
  IsProper p S f ∧ (∀ v ∈ S, f v ∈ cols S L) ∧
    ∀ v ∈ S, f v ∈ L v ∨ (IsFrequent p S L k (f v) ∧ cls S f (f v) = {v})

omit [DecidableEq V] in
theorem common_eq_of_cls_eq {S : Finset V} {L : V → Finset C} {f : V → C} {d : C} {x : V}
    (hx : x ∈ S) (h : cls S f d = {x}) : common S L f d = L x := by
  classical
  ext e
  simp only [common, mem_filter, h, mem_singleton, forall_eq]
  exact ⟨fun h => h.2, fun he => ⟨subset_biUnion_of_mem L hx he, he⟩⟩

omit [DecidableEq V] in
theorem cls_eq_of_isSingleton {p : V → ℕ} {S : Finset V} {f : V → C} {x : V}
    (hx : IsSingleton p S x) (hf : IsProper p S f) : cls S f (f x) = {x} := by
  classical
  apply eq_singleton_iff_unique_mem.2 ⟨mem_cls.2 ⟨hx.1, rfl⟩, ?_⟩
  intro y hy
  obtain ⟨hyS, hyx⟩ := mem_cls.1 hy
  by_contra hne
  exact hf y hyS x hx.1 (fun hp => hne (hx.2 y hyS hp)) hyx

namespace MinCex

variable {p : V → ℕ} {S : Finset V} {L : V → Finset C} {k : ℕ}

omit [DecidableEq V] in
/-- **Proposition 1.13** (strong form). -/
theorem exists_surjective [Nonempty C] (h : MinCex p S L k) {f : V → C} (hf : IsProper p S f)
    (hfc : ∀ v ∈ S, f v ∈ cols S L) :
    ∃ g : V → C, IsProper p S g ∧ S.image g = cols S L ∧
      ∀ v ∈ S, g v ∈ L v ∨ (g v = f v ∧ cls S g (g v) ⊆ cls S f (f v)) := by
  classical
  obtain ⟨hc, hinj, hmem⟩ := h.exists_colour_injection
  suffices key : ∀ d, ∀ g : V → C, IsProper p S g → (∀ v ∈ S, g v ∈ cols S L) →
      (∀ v ∈ S, g v ∈ L v ∨ (g v = f v ∧ cls S g (g v) ⊆ cls S f (f v))) →
      #(cols S L) - agree S L hc g = d →
      ∃ g : V → C, IsProper p S g ∧ S.image g = cols S L ∧
        ∀ v ∈ S, g v ∈ L v ∨ (g v = f v ∧ cls S g (g v) ⊆ cls S f (f v)) from
    key _ f hf hfc (fun v _ => Or.inr ⟨rfl, subset_refl _⟩) rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro g hgp hgc hgv hd
    have hsub : S.image g ⊆ cols S L := by
      intro x hx
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hx
      exact hgc v hv
    by_cases hs : S.image g = cols S L
    · exact ⟨g, hgp, hs, hgv⟩
    obtain ⟨c, hc1, hc2⟩ : ∃ c ∈ cols S L, c ∉ S.image g := by
      by_contra hcon
      simp only [not_exists, not_and, not_not] at hcon
      exact hs (Subset.antisymm hsub hcon)
    set g' := Function.update g (hc c) c with hg'def
    have hcS : hc c ∈ S := (hmem c hc1).1
    have hnot : ∀ v ∈ S, g v ≠ c := fun v hv he => hc2 (he ▸ mem_image_of_mem g hv)
    have hg'ne : ∀ v, v ≠ hc c → g' v = g v := fun v hv => Function.update_of_ne hv _ _
    have hg'eq : g' (hc c) = c := Function.update_self _ _ _
    have hagree : agree S L hc g < agree S L hc g' := by
      unfold agree
      apply card_lt_card
      have hss : (cols S L).filter (fun c => g (hc c) = c) ⊆
          (cols S L).filter (fun c => g' (hc c) = c) := by
        intro c' hc'
        obtain ⟨hc'1, hc'2⟩ := mem_filter.1 hc'
        refine mem_filter.2 ⟨hc'1, ?_⟩
        have hne : hc c' ≠ hc c := by
          intro he
          have : c' = c := hinj (mem_coe.2 hc'1) (mem_coe.2 hc1) he
          subst this
          exact hnot _ hcS hc'2
        rw [hg'ne _ hne]
        exact hc'2
      exact (ssubset_iff_of_subset hss).2
        ⟨c, mem_filter.2 ⟨hc1, hg'eq⟩, fun hm => hnot _ hcS (mem_filter.1 hm).2⟩
    have hagree_le : agree S L hc g' ≤ #(cols S L) := card_filter_le _ _
    refine ih _ (by omega) g' ?_ ?_ ?_ rfl
    · intro u hu v hv hp
      by_cases hu' : u = hc c <;> by_cases hv' : v = hc c
      · exact absurd (by rw [hu', hv']) hp
      · rw [hu', hg'eq, hg'ne v hv']
        exact fun he => hnot v hv he.symm
      · rw [hv', hg'eq, hg'ne u hu']
        exact hnot u hu
      · rw [hg'ne u hu', hg'ne v hv']
        exact hgp u hu v hv hp
    · intro v hv
      by_cases hv' : v = hc c
      · rw [hv', hg'eq]
        exact hc1
      · rw [hg'ne v hv']
        exact hgc v hv
    · intro v hv
      by_cases hv' : v = hc c
      · left
        rw [hv', hg'eq]
        exact (hmem c hc1).2
      · rw [hg'ne v hv']
        rcases hgv v hv with h1 | ⟨h1, h2⟩
        · exact Or.inl h1
        · refine Or.inr ⟨h1, subset_trans ?_ h2⟩
          intro w hw
          obtain ⟨hwS, hwv⟩ := mem_cls.1 hw
          refine mem_cls.2 ⟨hwS, ?_⟩
          by_cases hw' : w = hc c
          · rw [hw', hg'eq] at hwv
            exact absurd hwv.symm (hnot v hv)
          · rwa [hg'ne w hw'] at hwv

/-- A near-acceptable colouring can be made surjective onto the colours. -/
theorem exists_surjective_nearAcc [Nonempty C] (h : MinCex p S L k) {f : V → C}
    (hf : IsNearAcc p S L k f) :
    ∃ g : V → C, IsNearAcc p S L k g ∧ S.image g = cols S L := by
  obtain ⟨g, hgp, hgs, hgv⟩ := h.exists_surjective hf.1 hf.2.1
  refine ⟨g, ⟨hgp, fun v hv => hgs ▸ mem_image_of_mem g hv, ?_⟩, hgs⟩
  intro v hv
  by_cases hgL : g v ∈ L v
  · exact Or.inl hgL
  · right
    rcases hgv v hv with h1 | ⟨h1, h2⟩
    · exact absurd h1 hgL
    · rcases hf.2.2 v hv with h3 | ⟨h3, h4⟩
      · exact absurd (h1 ▸ h3) hgL
      · refine ⟨h1 ▸ h3, ?_⟩
        apply eq_singleton_iff_unique_mem.2 ⟨mem_cls.2 ⟨hv, rfl⟩, ?_⟩
        intro w hw
        have := h2 hw
        rw [h4] at this
        exact mem_singleton.1 this

/-- **Lemma 2.3.** A minimal counterexample has no near-acceptable colouring. -/
theorem false_of_nearAcc [Nonempty C] (h : MinCex p S L k) {f₀ : V → C}
    (hf₀ : IsNearAcc p S L k f₀) : False := by
  obtain ⟨f, hf, hsurj⟩ := h.exists_surjective_nearAcc hf₀
  obtain ⟨hfp, hfc, hfv⟩ := hf
  set N : Finset C → Finset C := fun T => T.biUnion (common S L f) with hNdef
  have hfa : ∀ v ∈ S, f v ∉ L v → ∀ w ∈ S, f w = f v → w = v := by
    intro v hv hvL w hw hwv
    rcases hfv v hv with h1 | ⟨-, h2⟩
    · exact absurd h1 hvL
    · have : w ∈ cls S f (f v) := mem_cls.2 ⟨hw, hwv⟩
      rw [h2] at this
      exact mem_singleton.1 this
  -- Hall's condition must fail
  by_cases hall : ∀ T ⊆ cols S L, #T ≤ #(N T)
  · obtain ⟨m, hm, hmI⟩ := exists_injOn_of_hall (cols S L) (common S L f) hall
    apply h.not_col
    refine ⟨fun v => m (f v), ?_, ?_⟩
    · intro v hv
      exact (mem_filter.1 (hmI (f v) (hfc v hv))).2 v (mem_cls.2 ⟨hv, rfl⟩)
    · intro u hu v hv hp he
      exact hfp u hu v hv hp (hm (mem_coe.2 (hfc u hu)) (mem_coe.2 (hfc v hv)) he)
  simp only [not_forall, not_le] at hall
  obtain ⟨T0, hT0, hT0lt⟩ := hall
  -- a set of classes of maximum deficiency
  obtain ⟨T, hTpow, hTmax⟩ := exists_max_image (cols S L).powerset
    (fun T => (#T : ℤ) - #(N T)) ⟨T0, mem_powerset.2 hT0⟩
  have hTcols : T ⊆ cols S L := mem_powerset.1 hTpow
  have hTdef : (#(N T) : ℤ) < #T := by
    have := hTmax T0 (mem_powerset.2 hT0)
    have : ((#(N T0) : ℕ) : ℤ) < #T0 := by exact_mod_cast hT0lt
    linarith
  obtain ⟨c, hcT, hcN⟩ : ∃ c ∈ T, c ∉ N T := by
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    have := card_le_card (fun c hc => hcon c hc : T ⊆ N T)
    have : (#T : ℤ) ≤ #(N T) := by exact_mod_cast this
    linarith
  have hcommon_N : ∀ d ∈ T, common S L f d ⊆ N T := fun d hd => subset_biUnion_of_mem _ hd
  -- a vertex coloured `c` whose list misses `c`
  obtain ⟨w, hwcls, hcw⟩ : ∃ w ∈ cls S f c, c ∉ L w := by
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    exact hcN (hcommon_N c hcT (mem_filter.2 ⟨hTcols hcT, hcon⟩))
  obtain ⟨hwS, hfw⟩ := mem_cls.1 hwcls
  obtain ⟨hfreq, hclsw⟩ : IsFrequent p S L k c ∧ cls S f c = {w} := by
    rcases hfv w hwS with h1 | h1
    · exact absurd (hfw ▸ h1) hcw
    · rw [hfw] at h1
      exact h1
  rcases hfreq with hglob | hsingf
  · -- Case 1: `c` is globally frequent
    have hLw : L w ⊆ N T := by
      rw [← common_eq_of_cls_eq (L := L) hwS hclsw]
      exact hcommon_N c hcT
    have hk1 := card_le_card hLw
    have hk2 := h.list_card w hwS
    -- each class of `T` has a vertex whose list misses `c`
    have hx : ∀ d ∈ T, ∃ x ∈ cls S f d, c ∉ L x := by
      intro d hd
      by_contra hcon
      simp only [not_exists, not_and, not_not] at hcon
      exact hcN (hcommon_N d hd (mem_filter.2 ⟨hTcols hcT, hcon⟩))
    have : Nonempty V := ⟨w⟩
    choose! φ hφcls hφc using hx
    have hmaps : Set.MapsTo φ (T : Set C) ((S \ nbhd S L c : Finset V) : Set V) := by
      intro d hd
      have := hφcls d hd
      exact mem_sdiff.2 ⟨(mem_cls.1 this).1, fun hn => hφc d hd (mem_nbhd.1 hn).2⟩
    have hinj : Set.InjOn φ T := by
      intro d hd e he hde
      rw [← (mem_cls.1 (hφcls d hd)).2, ← (mem_cls.1 (hφcls e he)).2, hde]
    have h1 := card_le_card_of_injOn φ hmaps hinj
    rw [card_sdiff_of_subset (show nbhd S L c ⊆ S from filter_subset _ _)] at h1
    have h2 := h.card_le
    have : #T ≤ k := by omega
    have : (#T : ℤ) ≤ #(N T) := by exact_mod_cast (show #T ≤ #(N T) by omega)
    linarith
  · -- Case 2: `c` is frequent among singletons; Hall for the other classes (2.2)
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
    apply h.false_of_claim24 hfp hsurj hfa T hm
    · intro d hd
      exact ⟨(mem_sdiff.1 (hmI d hd)).1, (mem_sdiff.1 (hmI d hd)).2⟩
    · refine hsingf.trans (card_le_card ?_)
      intro x hx
      obtain ⟨hxS, hxsing, hcx⟩ := mem_filter.1 hx
      refine mem_filter.2 ⟨hxS, hxsing, fun hxT => hcN ?_⟩
      have hcl := cls_eq_of_isSingleton hxsing hfp
      have := hcommon_N (f x) hxT
      rw [common_eq_of_cls_eq hxS hcl] at this
      exact this hcx

end MinCex

end OhbaNRW
