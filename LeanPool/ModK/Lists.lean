/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alegonca
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.DeriveFintype

/-!
# List-choice lemmas for `1 mod k` edge colourings

Lemma 1 and Lemma 2 of "The 1 mod k chromatic index of d-degenerate graphs" (arXiv 2612.35798).
-/

@[expose] public section
open Finset

namespace ModK

variable {ι α : Type*} [DecidableEq α]

/-- A colour multiplicity is admissible if it is zero or congruent to one modulo `k`. -/
public def Ok (k m : ℕ) : Prop := m = 0 ∨ m % k = 1

/-- Hall branch: if every colour lies in at most `k` lists, every list has at least `k - 1`
colours and at most `k - 1` lists have exactly `k - 1`, the lists have distinct representatives. -/
public lemma hall_branch (k : ℕ) (hk : 2 ≤ k) [Inhabited α] (E : Finset ι) (L : ι → Finset α)
    (hdeg : ∀ a, (E.filter (fun u => a ∈ L u)).card ≤ k)
    (hsize : ∀ u ∈ E, k - 1 ≤ (L u).card)
    (hdef : (E.filter (fun u => (L u).card = k - 1)).card ≤ k - 1) :
    ∃ g : ι → α, (∀ u ∈ E, g u ∈ L u) ∧ Set.InjOn g E := by
  classical
  have hall : ∀ W : Finset E, W.card ≤ (W.biUnion (fun u => L u.val)).card := by
    intro W
    set N := W.biUnion (fun u => L u.val) with hN
    have h1 : ∑ u ∈ W, (L u.val).card = ∑ a ∈ N, (W.filter (fun u => a ∈ L u.val)).card := by
      have hu : ∀ u ∈ W, (L u.val).card = ∑ a ∈ N, if a ∈ L u.val then 1 else 0 := by
        intro u hu
        rw [← card_filter]
        congr 1
        ext a
        simp only [mem_filter, hN, mem_biUnion]
        exact ⟨fun ha => ⟨⟨u, hu, ha⟩, ha⟩, fun h => h.2⟩
      rw [sum_congr rfl hu, sum_comm]
      exact sum_congr rfl (fun a _ => (card_filter _ _).symm)
    have h2 : ∑ a ∈ N, (W.filter (fun u => a ∈ L u.val)).card ≤ N.card * k := by
      rw [← smul_eq_mul]
      refine sum_le_card_nsmul _ _ _ (fun a _ => le_trans ?_ (hdeg a))
      refine card_le_card_of_injOn (fun u => u.val) ?_ (Subtype.val_injective.injOn)
      intro u hu
      exact mem_coe.mpr (mem_filter.mpr ⟨u.property, (mem_filter.mp (mem_coe.mp hu)).2⟩)
    have h3 : W.card * k ≤ ∑ u ∈ W, (L u.val).card + (k - 1) := by
      have h4 : ∀ u ∈ W, k ≤ (L u.val).card + (if (L u.val).card = k - 1 then 1 else 0) := by
        intro u _
        have := hsize u.val u.property
        split_ifs with h <;> omega
      have h5 := sum_le_sum h4
      rw [sum_const, smul_eq_mul, sum_add_distrib, ← card_filter] at h5
      have h6 : (W.filter (fun u => (L u.val).card = k - 1)).card ≤ k - 1 := by
        refine le_trans ?_ hdef
        refine card_le_card_of_injOn (fun u => u.val) ?_ (Subtype.val_injective.injOn)
        intro u hu
        exact mem_coe.mpr (mem_filter.mpr ⟨u.property, (mem_filter.mp (mem_coe.mp hu)).2⟩)
      omega
    by_contra hlt
    push Not at hlt
    have h7 : (N.card + 1) * k ≤ W.card * k := Nat.mul_le_mul_right k hlt
    have h8 : (N.card + 1) * k = N.card * k + k := by ring
    omega
  obtain ⟨f, hfinj, hf⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective (fun u : E => L u.val)).mp hall
  refine ⟨fun u => if h : u ∈ E then f ⟨u, h⟩ else default, ?_, ?_⟩
  · intro u hu
    simp only [hu, dite_true]
    exact hf ⟨u, hu⟩
  · intro u hu v hv h
    have hu' : u ∈ E := mem_coe.mp hu
    have hv' : v ∈ E := mem_coe.mp hv
    simp only [hu', hv', dite_true] at h
    exact congrArg Subtype.val (hfinj h)


public lemma ok_zero (k : ℕ) : Ok k 0 := Or.inl rfl

public lemma ok_one {k : ℕ} (hk : 2 ≤ k) : Ok k 1 := Or.inr (Nat.mod_eq_of_lt (by omega))

/-- Lemma 1 of the paper (weighted list lemma). -/
public lemma weighted (k : ℕ) (hk : 2 ≤ k) [Inhabited α] :
    ∀ (n : ℕ) (E : Finset ι) (C : Finset α) (L : ι → Finset α) (p : ℕ), E.card = n → C.card = p →
      (∀ u ∈ E, L u ⊆ C) → (∀ u ∈ E, k - 1 ≤ (L u).card) →
      ∑ u ∈ E, (p + 1 - (L u).card) + k * k < k * p + 2 * k →
      ∃ g : ι → α, (∀ u ∈ E, g u ∈ L u) ∧ ∀ a, Ok k (E.filter (fun u => g u = a)).card := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro E C L p hn hC hsub hsize hW
  have hle : ∀ u ∈ E, (L u).card ≤ p := fun u hu => hC ▸ card_le_card (hsub u hu)
  have hdef : (E.filter (fun u => (L u).card = k - 1)).card ≤ k - 1 := by
    by_contra hcon
    push Not at hcon
    set D := E.filter (fun u => (L u).card = k - 1) with hD
    obtain ⟨u0, hu0⟩ : D.Nonempty := card_pos.mp (by omega)
    have hu0' := mem_filter.mp hu0
    have hp : k - 1 ≤ p := hu0'.2 ▸ hle u0 hu0'.1
    have h1 : ∑ u ∈ D, (p + 1 - (L u).card) ≤ ∑ u ∈ E, (p + 1 - (L u).card) :=
      sum_le_sum_of_subset (filter_subset _ _)
    have hpt : ∀ u ∈ D, p + 1 - (L u).card = p + 2 - k := by
      intro u hu
      have := (mem_filter.mp hu).2
      omega
    have h2 : ∑ u ∈ D, (p + 1 - (L u).card) = D.card * (p + 2 - k) := by
      rw [sum_congr rfl hpt, sum_const, smul_eq_mul]
    have h3 : k * (p + 2 - k) ≤ D.card * (p + 2 - k) := Nat.mul_le_mul_right _ (by omega)
    have h4 : k * (p + 2 - k) + k * k = k * p + 2 * k := by
      rw [← Nat.mul_add]
      have : p + 2 - k + k = p + 2 := by omega
      rw [this]; ring
    omega
  by_cases hbig : ∃ c, k + 1 ≤ (E.filter (fun u => c ∈ L u)).card
  · obtain ⟨c, hc⟩ := hbig
    set S := E.filter (fun u => c ∈ L u) with hS
    set D := (E.filter (fun u => (L u).card = k - 1)).filter (fun u => c ∈ L u) with hDdef
    have hDS : D ⊆ S := by
      intro u hu
      simp only [hDdef, hS, mem_filter] at hu ⊢
      exact ⟨hu.1.1, hu.2⟩
    have hDcard : D.card ≤ k + 1 := (card_le_card (filter_subset _ _)).trans (by omega)
    obtain ⟨T, hDT, hTS, hTcard⟩ := exists_subsuperset_card_eq hDS hDcard hc
    have hTE : T ⊆ E := hTS.trans (filter_subset _ _)
    obtain ⟨u1, hu1⟩ : T.Nonempty := card_pos.mp (by omega)
    have hcu1 : c ∈ L u1 := (mem_filter.mp (hTS hu1)).2
    have hcC : c ∈ C := hsub u1 (hTE hu1) hcu1
    obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 :=
      ⟨p - 1, by have := card_pos.mpr ⟨c, hcC⟩; omega⟩
    have hsplit : ∑ u ∈ E \ T, (p' + 1 + 1 - (L u).card) + ∑ u ∈ T, (p' + 1 + 1 - (L u).card)
        = ∑ u ∈ E, (p' + 1 + 1 - (L u).card) := sum_sdiff hTE
    have hT1 : T.card ≤ ∑ u ∈ T, (p' + 1 + 1 - (L u).card) := by
      rw [card_eq_sum_ones]
      exact sum_le_sum (fun u hu => by have := hle u (hTE hu); omega)
    have hnew : ∑ u ∈ E \ T, (p' + 1 - ((L u).erase c).card)
        ≤ ∑ u ∈ E \ T, (p' + 1 + 1 - (L u).card) := by
      refine sum_le_sum (fun u hu => ?_)
      by_cases h : c ∈ L u
      · rw [card_erase_of_mem h]
        have := card_pos.mpr ⟨c, h⟩
        omega
      · rw [erase_eq_of_notMem h]; omega
    have hcardlt : (E \ T).card < n := by
      have := card_sdiff_add_card_eq_card hTE
      omega
    have hmul : k * (p' + 1) = k * p' + k := by ring
    obtain ⟨g, hg, hgok⟩ := ih _ hcardlt (E \ T) (C.erase c) (fun u => (L u).erase c) p' rfl
      (by rw [card_erase_of_mem hcC, hC]; rfl)
      (fun u hu => erase_subset_erase c (hsub u (mem_sdiff.mp hu).1))
      (fun u hu => by
        have huE := (mem_sdiff.mp hu).1
        have huT := (mem_sdiff.mp hu).2
        by_cases h : c ∈ L u
        · have hnd : (L u).card ≠ k - 1 := fun hh =>
            huT (hDT (mem_filter.mpr ⟨mem_filter.mpr ⟨huE, hh⟩, h⟩))
          have := hsize u huE
          rw [card_erase_of_mem h]
          omega
        · rw [erase_eq_of_notMem h]; exact hsize u huE)
      (by omega)
    refine ⟨fun u => if u ∈ T then c else g u, ?_, ?_⟩
    · intro u hu
      by_cases hT : u ∈ T
      · simp only [hT, ite_true]; exact (mem_filter.mp (hTS hT)).2
      · simp only [hT, ite_false]
        exact mem_of_mem_erase (hg u (mem_sdiff.mpr ⟨hu, hT⟩))
    · intro a
      by_cases hac : a = c
      · subst hac
        have : E.filter (fun u => (if u ∈ T then a else g u) = a) = T := by
          ext u
          simp only [mem_filter]
          constructor
          · rintro ⟨hE, h⟩
            by_contra hT
            simp only [hT, ite_false] at h
            exact (mem_erase.mp (hg u (mem_sdiff.mpr ⟨hE, hT⟩))).1 h
          · intro hT
            exact ⟨hTE hT, by simp [hT]⟩
        rw [this, hTcard]
        right
        rw [Nat.add_mod_left]
        exact Nat.mod_eq_of_lt (by omega)
      · have : E.filter (fun u => (if u ∈ T then c else g u) = a)
            = (E \ T).filter (fun u => g u = a) := by
          ext u
          simp only [mem_filter, mem_sdiff]
          constructor
          · rintro ⟨hE, h⟩
            by_cases hT : u ∈ T
            · simp only [hT, ite_true] at h
              exact absurd h.symm hac
            · simp only [hT, ite_false] at h
              exact ⟨⟨hE, hT⟩, h⟩
          · rintro ⟨⟨hE, hT⟩, h⟩
            exact ⟨hE, by simp [hT, h]⟩
        rw [this]
        exact hgok a
  · push Not at hbig
    obtain ⟨g, hg, hinj⟩ :=
      hall_branch k hk E L (fun a => by have := hbig a; omega) hsize hdef
    refine ⟨g, hg, fun a => ?_⟩
    have h1 : (E.filter (fun u => g u = a)).card ≤ 1 := card_le_one.mpr (by
      intro x hx y hy
      simp only [mem_filter] at hx hy
      exact hinj hx.1 hy.1 (hx.2.trans hy.2.symm))
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h | h
    · exact Or.inl h
    · rw [h]; exact ok_one hk

public lemma card_filter_erase (E : Finset ι) {u : ι} (hu : u ∈ E) (P : ι → Prop)
    [DecidableEq ι] [DecidablePred P] :
    (E.filter P).card = (if P u then 1 else 0) + ((E.erase u).filter P).card := by
  rw [card_filter, card_filter]
  exact (add_sum_erase E (fun i => if P i then 1 else 0) hu).symm

/-- Lemma 2 of the paper (extension at a star), with the precoloured colours given as a set `A`. -/
public lemma star (k d : ℕ) (hk : 2 ≤ k) (hd : 1 ≤ d) [Fintype α] [Inhabited α]
    (hα : Fintype.card α = k + 2 * d - 2) :
    ∀ (n : ℕ) (E : Finset ι) (A : Finset α) (L : ι → Finset α), E.card = n → A.card ≤ d →
      (∀ u ∈ E, k + d - 1 ≤ (L u).card) →
      ∃ g : ι → α, (∀ u ∈ E, g u ∈ L u) ∧
        ∀ a, Ok k ((if a ∈ A then 1 else 0) + (E.filter (fun u => g u = a)).card) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro E A L hn hA hsize
  by_cases hE : E = ∅
  · subst hE
    refine ⟨fun _ => default, by simp, fun a => ?_⟩
    by_cases h : a ∈ A
    · simpa [h] using ok_one hk
    · simpa [h] using ok_zero k
  obtain ⟨u, hu⟩ := ne_empty_iff_nonempty.mp hE
  by_cases hAd : A.card < d
  · obtain ⟨b, hbL, hbA⟩ : ∃ b ∈ L u, b ∉ A :=
      exists_mem_notMem_of_card_lt_card (by have := hsize u hu; omega)
    obtain ⟨g, hg, hgok⟩ := ih (n - 1) (by have := card_pos.mpr ⟨u, hu⟩; omega) (E.erase u)
      (insert b A) L (by rw [card_erase_of_mem hu, hn])
      (by rw [card_insert_of_notMem hbA]; omega)
      (fun v hv => hsize v (mem_of_mem_erase hv))
    refine ⟨Function.update g u b, ?_, ?_⟩
    · intro v hv
      by_cases hvu : v = u
      · subst hvu; simpa using hbL
      · rw [Function.update_of_ne hvu]; exact hg v (mem_erase.mpr ⟨hvu, hv⟩)
    · intro a
      have h1 : (E.erase u).filter (fun v => Function.update g u b v = a)
          = (E.erase u).filter (fun v => g v = a) :=
        filter_congr (fun v hv => by rw [Function.update_of_ne (ne_of_mem_erase hv)])
      rw [card_filter_erase E hu, h1, Function.update_self, ← add_assoc]
      have key : (if a ∈ A then 1 else 0) + (if b = a then 1 else 0)
          = (if a ∈ insert b A then 1 else 0) := by
        by_cases hab : a = b
        · subst hab; simp [hbA]
        · have hba : ¬ b = a := fun h => hab h.symm
          simp [hab, hba]
      rw [key]
      exact hgok a
  have hAeq : A.card = d := by omega
  by_cases hrep : ∃ c ∈ A, k ≤ (E.filter (fun u => c ∈ L u)).card
  · obtain ⟨c, hcA, hc⟩ := hrep
    obtain ⟨T, hTS, hTcard⟩ := exists_subset_card_eq hc
    have hTE : T ⊆ E := hTS.trans (filter_subset _ _)
    have hcardlt : (E \ T).card < n := by
      have := card_sdiff_add_card_eq_card hTE
      omega
    obtain ⟨g, hg, hgok⟩ := ih _ hcardlt (E \ T) A L rfl hA
      (fun v hv => hsize v (mem_sdiff.mp hv).1)
    refine ⟨fun v => if v ∈ T then c else g v, ?_, ?_⟩
    · intro v hv
      by_cases hT : v ∈ T
      · simp only [hT, ite_true]; exact (mem_filter.mp (hTS hT)).2
      · simp only [hT, ite_false]; exact hg v (mem_sdiff.mpr ⟨hv, hT⟩)
    · intro a
      have hsum : ∀ P : ι → Prop, ∀ _ : DecidablePred P,
          (E.filter P).card = ((E \ T).filter P).card + (T.filter P).card := by
        intro P _
        rw [card_filter, card_filter, card_filter, sum_sdiff hTE]
      have h1 : (E \ T).filter (fun v => (if v ∈ T then c else g v) = a)
          = (E \ T).filter (fun v => g v = a) :=
        filter_congr (fun v hv => by simp [(mem_sdiff.mp hv).2])
      rw [hsum, h1]
      by_cases hac : a = c
      · subst hac
        have h2 : T.filter (fun v => (if v ∈ T then a else g v) = a) = T :=
          filter_true_of_mem (fun v hv => by simp [hv])
        rw [h2, hTcard, ← add_assoc]
        have h3 := hgok a
        simp only [hcA, ite_true] at h3 ⊢
        rcases h3 with h3 | h3
        · omega
        · right; rw [Nat.add_mod_right]; exact h3
      · have h2 : T.filter (fun v => (if v ∈ T then c else g v) = a) = ∅ :=
          filter_false_of_mem (fun v hv => by simp [hv, Ne.symm hac])
        rw [h2, card_empty, add_zero]
        exact hgok a
  · push Not at hrep
    set p := k + d - 2 with hp
    have hinter : ∀ v ∈ E, (L v \ A).card + (L v ∩ A).card = (L v).card :=
      fun v _ => card_sdiff_add_card_inter _ _
    have hinterle : ∀ v, (L v ∩ A).card ≤ d := fun v =>
      (card_le_card inter_subset_right).trans hA
    have hw : ∑ v ∈ E, (p + 1 - (L v \ A).card) ≤ ∑ v ∈ E, (L v ∩ A).card :=
      sum_le_sum (fun v hv => by have := hinter v hv; have := hsize v hv; omega)
    have hdc : ∑ v ∈ E, (L v ∩ A).card = ∑ c ∈ A, (E.filter (fun v => c ∈ L v)).card := by
      have : ∀ v ∈ E, (L v ∩ A).card = ∑ c ∈ A, if c ∈ L v then 1 else 0 := by
        intro v _
        rw [← card_filter, inter_comm, ← filter_mem_eq_inter]
      rw [sum_congr rfl this, sum_comm]
      exact sum_congr rfl (fun c _ => (card_filter _ _).symm)
    have hb : ∑ c ∈ A, (E.filter (fun v => c ∈ L v)).card ≤ A.card * (k - 1) := by
      rw [← smul_eq_mul]
      exact sum_le_card_nsmul _ _ _ (fun c hc => by have := hrep c hc; omega)
    have hm1 : d * (k - 1) = d * k - d := Nat.mul_sub_one d k
    have hm2 : 0 < d * k := Nat.mul_pos (by omega) (by omega)
    have hm3 : d ≤ d * k := Nat.le_mul_of_pos_right d (by omega)
    have hm4 : k * p + 2 * k = k * k + d * k := by
      have h1 : k * p + 2 * k = k * (p + 2) := by ring
      have h2 : p + 2 = k + d := by omega
      rw [h1, h2]; ring
    rw [hAeq] at hb
    obtain ⟨g, hg, hgok⟩ := weighted k hk E.card E Aᶜ (fun v => L v \ A) p rfl
      (by rw [card_compl, hα, hAeq]; omega)
      (fun v _ => by
        intro x hx
        exact mem_compl.mpr (mem_sdiff.mp hx).2)
      (fun v hv => by have := hinter v hv; have := hsize v hv; have := hinterle v; omega)
      (by omega)
    refine ⟨g, fun v hv => (mem_sdiff.mp (hg v hv)).1, fun a => ?_⟩
    by_cases ha : a ∈ A
    · have : E.filter (fun v => g v = a) = ∅ :=
        filter_false_of_mem (fun v hv h => (mem_sdiff.mp (hg v hv)).2 (h ▸ ha))
      rw [this]
      simpa [ha] using ok_one hk
    · simpa [ha] using hgok a

end ModK
