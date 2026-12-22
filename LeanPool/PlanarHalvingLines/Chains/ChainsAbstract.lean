/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Option
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.FinRange
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic.Push

/-! # Chain iteration and the head-counting estimate -/

@[expose] public section

namespace Halving.Chains.Chain

open Finset

section Abstract

variable {ι V : Type*}

/-- The iter data in the chain construction. -/
def iter (nxt : ι → Option ι) : ℕ → ι → Option ι
  | 0, e => some e
  | i + 1, e => (nxt e).bind (iter nxt i)

theorem iter_succ (nxt : ι → Option ι) (i : ℕ) (e : ι) :
    iter nxt (i + 1) e = (nxt e).bind (iter nxt i) := rfl

theorem iter_add (nxt : ι → Option ι) (i j : ℕ) (e : ι) :
    iter nxt (i + j) e = (iter nxt i e).bind (iter nxt j) := by
  induction i generalizing e with
  | zero => simp [iter]
  | succ i ih =>
    rw [show i + 1 + j = (i + j) + 1 by omega, iter_succ, iter_succ]
    cases nxt e with
    | none => rfl
    | some e' => simp [ih]

theorem iter_succ' (nxt : ι → Option ι) (i : ℕ) (e : ι) :
    iter nxt (i + 1) e = (iter nxt i e).bind nxt := by
  rw [iter_add]
  cases iter nxt i e with
  | none => rfl
  | some a =>
    change (nxt a).bind (iter nxt 0) = nxt a
    cases nxt a <;> rfl

/-- The follow data in the chain construction. -/
def follow (nxt : ι → Option ι) : ℕ → ι → List ι
  | 0, e => [e]
  | n + 1, e => e :: (match nxt e with
    | none => []
    | some e' => follow nxt n e')

theorem follow_succ_none {nxt : ι → Option ι} {e : ι} (n : ℕ) (h : nxt e = none) :
    follow nxt (n + 1) e = [e] := by
  simp [follow, h]

theorem follow_succ_some {nxt : ι → Option ι} {e e' : ι} (n : ℕ) (h : nxt e = some e') :
    follow nxt (n + 1) e = e :: follow nxt n e' := by
  simp [follow, h]

theorem follow_ne_nil (nxt : ι → Option ι) (n : ℕ) (e : ι) : ∃ t, follow nxt n e = e :: t := by
  cases n with
  | zero => exact ⟨[], rfl⟩
  | succ n =>
    cases h : nxt e with
    | none => exact ⟨[], follow_succ_none n h⟩
    | some e' => exact ⟨_, follow_succ_some n h⟩

/-- The pts given by `src e :: (follow nxt n e).map dst`. -/
def pts (src dst : ι → V) (nxt : ι → Option ι) (n : ℕ) (e : ι) : List V :=
  src e :: (follow nxt n e).map dst

/-- The nxt spec data used by `Chain`, carrying `mem`, `link`, `time`, `inj`. -/
structure NxtSpec (E : Finset ι) (src dst : ι → V) (τ : ι → ℕ) (nxt : ι → Option ι) : Prop where
  mem : ∀ e ∈ E, ∀ e', nxt e = some e' → e' ∈ E
  link : ∀ e ∈ E, ∀ e', nxt e = some e' → src e' = dst e
  time : ∀ e ∈ E, ∀ e', nxt e = some e' → τ e < τ e'
  inj : ∀ e₁ ∈ E, ∀ e₂ ∈ E, ∀ e', nxt e₁ = some e' → nxt e₂ = some e' → e₁ = e₂

variable {E : Finset ι} {src dst : ι → V} {τ : ι → ℕ} {nxt : ι → Option ι}

theorem NxtSpec.follow_mem (hs : NxtSpec E src dst τ nxt) :
    ∀ (n : ℕ) (e : ι), e ∈ E → ∀ a ∈ follow nxt n e, a ∈ E := by
  intro n
  induction n with
  | zero =>
    intro e he a ha
    simp only [follow, List.mem_cons, List.not_mem_nil, or_false] at ha
    exact ha ▸ he
  | succ n ih =>
    intro e he a ha
    cases h : nxt e with
    | none =>
      rw [follow_succ_none n h] at ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      exact ha ▸ he
    | some e' =>
      rw [follow_succ_some n h] at ha
      rcases List.mem_cons.1 ha with rfl | ha
      · exact he
      · exact ih e' (hs.mem e he e' h) a ha

theorem NxtSpec.isChain_pts (hs : NxtSpec E src dst τ nxt) (Rel : V → V → Prop)
    (hR : ∀ e ∈ E, Rel (src e) (dst e)) :
    ∀ (n : ℕ) (e : ι), e ∈ E → (pts src dst nxt n e).IsChain Rel := by
  intro n
  induction n with
  | zero => intro e he; simp [pts, follow, hR e he]
  | succ n ih =>
    intro e he
    cases h : nxt e with
    | none => simp [pts, follow_succ_none n h, hR e he]
    | some e' =>
      have he' := hs.mem e he e' h
      have hl := hs.link e he e' h
      have := ih e' he'
      obtain ⟨t, ht⟩ := follow_ne_nil nxt n e'
      simp only [pts, follow_succ_some n h, List.map_cons] at this ⊢
      rw [ht, List.map_cons] at this ⊢
      rw [List.isChain_cons_cons]
      refine ⟨hR e he, ?_⟩
      rw [hl] at this
      exact this

theorem NxtSpec.src_mem_pts (hs : NxtSpec E src dst τ nxt) :
    ∀ (n : ℕ) (e a : ι), e ∈ E → a ∈ follow nxt n e → src a ∈ pts src dst nxt n e
  | 0, e, a, _, ha => by simp [follow] at ha; simp [pts, ha]
  | n + 1, e, a, he, ha => by
    cases h : nxt e with
    | none => rw [follow_succ_none n h] at ha; simp at ha; simp [pts, ha]
    | some e' =>
      rw [follow_succ_some n h] at ha
      rcases List.mem_cons.1 ha with rfl | ha
      · simp [pts]
      · have := hs.src_mem_pts n e' a (hs.mem e he e' h) ha
        simp only [pts, follow_succ_some n h, List.map_cons, List.mem_cons] at this ⊢
        rw [hs.link e he e' h] at this
        rcases this with h1 | h1
        · right; left; exact h1
        · right; right; exact h1

theorem dst_mem_pts {n : ℕ} {e a : ι} (ha : a ∈ follow nxt n e) :
    dst a ∈ pts src dst nxt n e := by
  simp only [pts, List.mem_cons, List.mem_map]
  exact Or.inr ⟨a, ha, rfl⟩

theorem iter_mem_follow : ∀ (i n : ℕ) (e a : ι), iter nxt i e = some a → i ≤ n →
    a ∈ follow nxt n e
  | 0, n, e, a, h, _ => by
    simp only [iter, Option.some.injEq] at h; subst h
    obtain ⟨t, ht⟩ := follow_ne_nil nxt n e
    rw [ht]; exact List.mem_cons_self
  | i + 1, n, e, a, h, hi => by
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [iter_succ] at h
    cases hn : nxt e with
    | none => rw [hn] at h; simp at h
    | some e' =>
      rw [hn] at h
      rw [follow_succ_some n hn]
      exact List.mem_cons_of_mem _ (iter_mem_follow i n e' a h (by omega))

theorem NxtSpec.iter_mem (hs : NxtSpec E src dst τ nxt) :
    ∀ (i : ℕ) (e a : ι), e ∈ E → iter nxt i e = some a → a ∈ E
  | 0, e, a, he, h => by simp only [iter, Option.some.injEq] at h; exact h ▸ he
  | i + 1, e, a, he, h => by
    rw [iter_succ] at h
    cases hn : nxt e with
    | none => rw [hn] at h; simp at h
    | some e' => rw [hn] at h; exact hs.iter_mem i e' a (hs.mem e he e' hn) h

/-- The filtered set `E.filter fun h => ∀ e ∈ E, nxt e ≠ some h` used by `Chain`. -/
def heads [DecidableEq ι] (E : Finset ι) (nxt : ι → Option ι) : Finset ι :=
  E.filter fun h => ∀ e ∈ E, nxt e ≠ some h

theorem NxtSpec.reach [DecidableEq ι] (hs : NxtSpec E src dst τ nxt) :
    ∀ e ∈ E, ∃ h ∈ heads E nxt, ∃ i ≤ τ e, iter nxt i h = some e := by
  intro e
  induction hk : τ e using Nat.strong_induction_on generalizing e with
  | _ k ih =>
    intro he
    by_cases hh : ∀ e₀ ∈ E, nxt e₀ ≠ some e
    · refine ⟨e, ?_, 0, Nat.zero_le _, rfl⟩
      simp only [heads, mem_filter]; exact ⟨he, hh⟩
    · push Not at hh
      obtain ⟨e₀, he₀, hn⟩ := hh
      have ht := hs.time e₀ he₀ e hn
      obtain ⟨h, hH, i, hi, hit⟩ := ih (τ e₀) (hk ▸ ht) e₀ rfl he₀
      refine ⟨h, hH, i + 1, by omega, ?_⟩
      rw [iter_succ', hit]; simpa using hn

theorem NxtSpec.iter_le (hs : NxtSpec E src dst τ nxt) (le : V → V → Prop)
    (hrefl : ∀ a, le a a) (htrans : ∀ a b c, le a b → le b c → le a c)
    (hle : ∀ e ∈ E, le (src e) (dst e)) :
    ∀ (d : ℕ) (a b : ι), a ∈ E → iter nxt d a = some b → le (src a) (src b)
  | 0, a, b, _, h => by simp only [iter, Option.some.injEq] at h; subst h; exact hrefl _
  | d + 1, a, b, ha, h => by
    rw [iter_succ] at h
    cases hn : nxt a with
    | none => rw [hn] at h; simp at h
    | some a' =>
      rw [hn] at h
      have ha' := hs.mem a ha a' hn
      have := hs.iter_le le hrefl htrans hle d a' b ha' h
      rw [hs.link a ha a' hn] at this
      exact htrans _ _ _ (hle a ha) this

theorem NxtSpec.iter_le_succ (hs : NxtSpec E src dst τ nxt) (le : V → V → Prop)
    (hrefl : ∀ a, le a a) (htrans : ∀ a b c, le a b → le b c → le a c)
    (hle : ∀ e ∈ E, le (src e) (dst e)) (d : ℕ) (a b : ι) (ha : a ∈ E)
    (h : iter nxt (d + 1) a = some b) : le (dst a) (src b) := by
  rw [iter_succ] at h
  cases hn : nxt a with
  | none => rw [hn] at h; simp at h
  | some a' =>
    rw [hn] at h
    have := hs.iter_le le hrefl htrans hle d a' b (hs.mem a ha a' hn) h
    rwa [hs.link a ha a' hn] at this

theorem NxtSpec.order_of_iter (hs : NxtSpec E src dst τ nxt) (le : V → V → Prop)
    (hrefl : ∀ a, le a a) (htrans : ∀ a b c, le a b → le b c → le a c)
    (hle : ∀ e ∈ E, le (src e) (dst e)) {h e₁ e₂ : ι} (hh : h ∈ E) {i₁ i₂ : ℕ}
    (h₁ : iter nxt i₁ h = some e₁) (h₂ : iter nxt i₂ h = some e₂) (hlt : i₁ < i₂) :
    le (dst e₁) (src e₂) := by
  have he₁ := hs.iter_mem i₁ h e₁ hh h₁
  have : iter nxt (i₁ + ((i₂ - i₁ - 1) + 1)) h = some e₂ := by
    rw [show i₁ + ((i₂ - i₁ - 1) + 1) = i₂ by omega]; exact h₂
  rw [iter_add, h₁] at this
  exact hs.iter_le_succ le hrefl htrans hle _ e₁ e₂ he₁ this

open Classical in
theorem NxtSpec.card_cross_le [DecidableEq ι] (hs : NxtSpec E src dst τ nxt) (n : ℕ)
    (hn : ∀ e ∈ E, τ e ≤ n)
    (le : V → V → Prop) (hrefl : ∀ a, le a a) (htrans : ∀ a b c, le a b → le b c → le a c)
    (hle : ∀ e ∈ E, le (src e) (dst e)) (Q : V → Prop)
    (hQ : ∀ a b c, Q a → Q c → le a b → le b c → Q b) :
    (E.filter fun e => ¬ (Q (src e) ↔ Q (dst e))).card ≤
      2 * ((heads E nxt).filter fun h => ∃ P ∈ pts src dst nxt n h, Q P).card := by
  let hd (e : ι) (he : e ∈ E) := (hs.reach e he).choose
  have hd_spec (e : ι) (he : e ∈ E) :
      hd e he ∈ heads E nxt ∧ ∃ i ≤ τ e, iter nxt i (hd e he) = some e :=
    (hs.reach e he).choose_spec
  have hHE : ∀ h ∈ heads E nxt, h ∈ E := fun h hh => (mem_filter.1 hh).1
  set HQ := (heads E nxt).filter fun h => ∃ P ∈ pts src dst nxt n h, Q P
  have hIn : (E.filter fun e => ¬ Q (src e) ∧ Q (dst e)).card ≤ HQ.card := by
    rw [← Finset.card_attach]
    apply card_le_card_of_injOn (fun e => hd e.val (mem_filter.mp e.property).1)
    · rintro ⟨e, he⟩ -
      have he' := (mem_filter.1 he)
      obtain ⟨hH, i, hi, hit⟩ := hd_spec e he'.1
      simp only [HQ, coe_filter, Set.mem_ofPred_eq]
      refine ⟨hH, dst e, ?_, he'.2.2⟩
      exact dst_mem_pts (iter_mem_follow i n _ e hit (le_trans hi (hn e he'.1)))
    · rintro ⟨e₁, he₁⟩ - ⟨e₂, he₂⟩ - heq
      apply Subtype.ext
      change e₁ = e₂
      have h1 := mem_filter.1 he₁
      have h2 := mem_filter.1 he₂
      change hd e₁ h1.1 = hd e₂ h2.1 at heq
      obtain ⟨-, i₁, -, hit1⟩ := hd_spec e₁ h1.1
      obtain ⟨hH2, i₂, -, hit2⟩ := hd_spec e₂ h2.1
      rw [heq] at hit1
      have hhE := hHE _ hH2
      rcases lt_trichotomy i₁ i₂ with hlt | rfl | hlt
      · exfalso
        have := hs.order_of_iter le hrefl htrans hle hhE hit1 hit2 hlt
        exact h2.2.1 (hQ _ _ _ h1.2.2 h2.2.2 this (hle e₂ h2.1))
      · rw [hit1] at hit2; exact Option.some.inj hit2
      · exfalso
        have := hs.order_of_iter le hrefl htrans hle hhE hit2 hit1 hlt
        exact h1.2.1 (hQ _ _ _ h2.2.2 h1.2.2 this (hle e₁ h1.1))
  have hOut : (E.filter fun e => Q (src e) ∧ ¬ Q (dst e)).card ≤ HQ.card := by
    rw [← Finset.card_attach]
    apply card_le_card_of_injOn (fun e => hd e.val (mem_filter.mp e.property).1)
    · rintro ⟨e, he⟩ -
      have he' := (mem_filter.1 he)
      obtain ⟨hH, i, hi, hit⟩ := hd_spec e he'.1
      simp only [HQ, coe_filter, Set.mem_ofPred_eq]
      refine ⟨hH, src e, ?_, he'.2.1⟩
      exact hs.src_mem_pts n _ e (hHE _ hH) (iter_mem_follow i n _ e hit (le_trans hi (hn e he'.1)))
    · rintro ⟨e₁, he₁⟩ - ⟨e₂, he₂⟩ - heq
      apply Subtype.ext
      change e₁ = e₂
      have h1 := mem_filter.1 he₁
      have h2 := mem_filter.1 he₂
      change hd e₁ h1.1 = hd e₂ h2.1 at heq
      obtain ⟨-, i₁, -, hit1⟩ := hd_spec e₁ h1.1
      obtain ⟨hH2, i₂, -, hit2⟩ := hd_spec e₂ h2.1
      rw [heq] at hit1
      have hhE := hHE _ hH2
      rcases lt_trichotomy i₁ i₂ with hlt | rfl | hlt
      · exfalso
        have := hs.order_of_iter le hrefl htrans hle hhE hit1 hit2 hlt
        exact h1.2.2 (hQ _ _ _ h1.2.1 h2.2.1 (hle e₁ h1.1) this)
      · rw [hit1] at hit2; exact Option.some.inj hit2
      · exfalso
        have := hs.order_of_iter le hrefl htrans hle hhE hit2 hit1 hlt
        exact h2.2.2 (hQ _ _ _ h2.2.1 h1.2.1 (hle e₂ h2.1) this)
  calc (E.filter fun e => ¬ (Q (src e) ↔ Q (dst e))).card
      ≤ ((E.filter fun e => ¬ Q (src e) ∧ Q (dst e)) ∪
          (E.filter fun e => Q (src e) ∧ ¬ Q (dst e))).card := by
        apply card_le_card
        intro e he
        simp only [mem_filter, mem_union] at he ⊢
        tauto
    _ ≤ _ := card_union_le _ _
    _ ≤ 2 * HQ.card := by omega

open Classical in
theorem NxtSpec.card_heads [DecidableEq ι] (hs : NxtSpec E src dst τ nxt) :
    (heads E nxt).card = (E.filter fun e => nxt e = none).card := by
  have h1 := card_filter_add_card_filter_not (s := E) (fun h => ∀ e ∈ E, nxt e ≠ some h)
  have h2 := card_filter_add_card_filter_not (s := E) (fun e => nxt e = none)
  have h3 : (E.filter fun e => ¬ nxt e = none).card =
      (E.filter fun h => ¬ ∀ e ∈ E, nxt e ≠ some h).card := by
    apply card_bij (fun e he => (nxt e).get (by
      have := (mem_filter.1 he).2; exact Option.isSome_iff_ne_none.2 this))
    · intro e he
      have he' := mem_filter.1 he
      have hsome : nxt e = some ((nxt e).get (Option.isSome_iff_ne_none.2 he'.2)) := by simp
      simp only [mem_filter, not_forall, not_not]
      exact ⟨hs.mem e he'.1 _ hsome, e, he'.1, hsome⟩
    · intro a ha b hb hab
      have ha' := mem_filter.1 ha; have hb' := mem_filter.1 hb
      have hsa : nxt a = some ((nxt a).get (Option.isSome_iff_ne_none.2 ha'.2)) := by simp
      have hsb : nxt b = some ((nxt b).get (Option.isSome_iff_ne_none.2 hb'.2)) := by simp
      rw [← hab] at hsb
      exact hs.inj a ha'.1 b hb'.1 _ hsa hsb
    · intro b hb
      have hb' := mem_filter.1 hb
      simp only [not_forall, not_not] at hb'
      obtain ⟨e, he, hne⟩ := hb'.2
      refine ⟨e, mem_filter.2 ⟨he, by rw [hne]; simp⟩, ?_⟩
      simp [hne]
  unfold heads
  omega

end Abstract

section Flow

variable {V : Type*} [DecidableEq V]

/-- The ls given by `M k \ M (k + 1)`. -/
def Ls (M : ℕ → Finset V) (k : ℕ) : Finset V := M k \ M (k + 1)

/-- The gs given by `M (k + 1) \ M k`. -/
def Gs (M : ℕ → Finset V) (k : ℕ) : Finset V := M (k + 1) \ M k

theorem exists_switch (p : ℕ → Prop) {a b : ℕ} (hab : a ≤ b) (ha : p a) (hb : ¬ p b) :
    ∃ k, a ≤ k ∧ k < b ∧ p k ∧ ¬ p (k + 1) := by
  induction b with
  | zero => obtain rfl : a = 0 := by omega
            exact absurd ha hb
  | succ b ih =>
    by_cases hab' : a = b + 1
    · subst hab'; exact absurd ha hb
    by_cases hpb : p b
    · exact ⟨b, by omega, by omega, hpb, hb⟩
    · obtain ⟨k, h1, h2, h3, h4⟩ := ih (by omega) hpb
      exact ⟨k, h1, by omega, h3, h4⟩

theorem exists_exit (M : ℕ → Finset V) {g : V} {a b : ℕ} (hab : a ≤ b) (ha : g ∈ M a)
    (hb : g ∉ M b) : ∃ k, a ≤ k ∧ k < b ∧ g ∈ Ls M k := by
  obtain ⟨k, h1, h2, h3, h4⟩ := exists_switch (fun k => g ∈ M k) hab ha hb
  exact ⟨k, h1, h2, by simp [Ls, h3, h4]⟩

theorem exists_entry (M : ℕ → Finset V) {g : V} {a b : ℕ} (hab : a ≤ b) (ha : g ∉ M a)
    (hb : g ∈ M b) : ∃ k, a ≤ k ∧ k < b ∧ g ∈ Gs M k := by
  obtain ⟨k, h1, h2, h3, h4⟩ := exists_switch (fun k => g ∉ M k) hab ha (by simpa using hb)
  exact ⟨k, h1, h2, by simp only [not_not] at h4; simp [Gs, h3, h4]⟩

/-- The flow spec data used by `Chain`, carrying `maps`, `inj`, `conv`. -/
structure FlowSpec (M : ℕ → Finset V) (R : Finset ℕ) (π : ℕ → V → V) : Prop where
  maps : ∀ k ∈ R, ∀ l ∈ Ls M k, π k l ∈ Gs M k
  inj : ∀ k ∈ R, ∀ l₁ ∈ Ls M k, ∀ l₂ ∈ Ls M k, π k l₁ = π k l₂ → l₁ = l₂
  conv : ∀ k₁ ∈ R, ∀ k₂ ∈ R, ∀ k, k₁ < k → k < k₂ → (Ls M k).Nonempty → k ∈ R

variable (M : ℕ → Finset V) (R : Finset ℕ) (π : ℕ → V → V) (U : Finset V)

/-- The filtered set `(R ×ˢ U).filter fun e => e.2 ∈ Ls M e.1 ∧ π e.1 e.2 ∈ U` used by `Chain`. -/
def fE : Finset (ℕ × V) := (R ×ˢ U).filter fun e => e.2 ∈ Ls M e.1 ∧ π e.1 e.2 ∈ U

/-- The filtered set `R.filter fun k => e.1 < k ∧ π e.1 e.2 ∈ Ls M k` used by `Chain`. -/
def fS (e : ℕ × V) : Finset ℕ := R.filter fun k => e.1 < k ∧ π e.1 e.2 ∈ Ls M k

/-- The fnxt data in the chain construction. -/
noncomputable def fnxt (e : ℕ × V) : Option (ℕ × V) :=
  if hS : (fS M R π e).Nonempty then
    (if π ((fS M R π e).min' hS) (π e.1 e.2) ∈ U then some ((fS M R π e).min' hS, π e.1 e.2)
      else none)
  else none

variable {M R π U}
theorem mem_fE {e : ℕ × V} :
    e ∈ fE M R π U ↔ e.1 ∈ R ∧ e.2 ∈ U ∧ e.2 ∈ Ls M e.1 ∧ π e.1 e.2 ∈ U := by
  simp [fE, and_assoc]

theorem fnxt_eq_some {e e' : ℕ × V} (h : fnxt M R π U e = some e') :
    ∃ hS : (fS M R π e).Nonempty, e' = ((fS M R π e).min' hS, π e.1 e.2) ∧
      π ((fS M R π e).min' hS) (π e.1 e.2) ∈ U := by
  unfold fnxt at h
  split_ifs at h with hS hU
  · exact ⟨hS, (Option.some.inj h).symm, hU⟩

theorem FlowSpec.earlier_exit (hF : FlowSpec M R π) {e₁ e₂ : ℕ × V} (h₁ : e₁ ∈ fE M R π U)
    (h₂ : e₂ ∈ fE M R π U) (hg : π e₁.1 e₁.2 = π e₂.1 e₂.2) (hlt : e₁.1 < e₂.1) :
    ∃ k ∈ fS M R π e₁, k < e₂.1 := by
  rw [mem_fE] at h₁ h₂
  have hG1 := hF.maps _ h₁.1 _ h₁.2.2.1
  have hG2 := hF.maps _ h₂.1 _ h₂.2.2.1
  simp only [Gs, mem_sdiff] at hG1 hG2
  rw [← hg] at hG2
  obtain ⟨k, hk1, hk2, hk3⟩ := exists_exit M (g := π e₁.1 e₁.2) (a := e₁.1 + 1) (b := e₂.1)
    (by omega) hG1.1 hG2.2
  have hkR := hF.conv _ h₁.1 _ h₂.1 k (by omega) hk2 ⟨_, hk3⟩
  exact ⟨k, by simp only [fS, mem_filter]; exact ⟨hkR, by omega, hk3⟩, hk2⟩

theorem FlowSpec.same_target (hF : FlowSpec M R π) {e₁ e₂ : ℕ × V} (h₁ : e₁ ∈ fE M R π U)
    (h₂ : e₂ ∈ fE M R π U) (hg : π e₁.1 e₁.2 = π e₂.1 e₂.2) (hk : e₁.1 = e₂.1) : e₁ = e₂ := by
  rw [mem_fE] at h₁ h₂
  have := hF.inj _ h₁.1 _ h₁.2.2.1 e₂.2 (hk ▸ h₂.2.2.1) (by rw [hg, hk])
  exact Prod.ext hk this

theorem FlowSpec.inj_of_next (hF : FlowSpec M R π) {e₁ e₂ : ℕ × V} (h₁ : e₁ ∈ fE M R π U)
    (h₂ : e₂ ∈ fE M R π U) (hg : π e₁.1 e₁.2 = π e₂.1 e₂.2)
    (hnext : ∀ k ∈ fS M R π e₁, ∀ k' ∈ fS M R π e₂, (∀ j ∈ fS M R π e₁, k ≤ j) →
      (∀ j ∈ fS M R π e₂, k' ≤ j) → k = k')
    (hempty : (fS M R π e₁).Nonempty ↔ (fS M R π e₂).Nonempty) : e₁ = e₂ := by
  rcases lt_trichotomy e₁.1 e₂.1 with hlt | heq | hlt
  · exfalso
    obtain ⟨k, hk, hk2⟩ := hF.earlier_exit h₁ h₂ hg hlt
    obtain ⟨k', hk'⟩ := hempty.1 ⟨k, hk⟩
    have hm1 := (fS M R π e₁).min'_le k hk
    have hm2 := (fS M R π e₂).min'_mem (hempty.1 ⟨k, hk⟩)
    have := hnext _ ((fS M R π e₁).min'_mem ⟨k, hk⟩) _ hm2
      (fun j hj => (fS M R π e₁).min'_le j hj) (fun j hj => (fS M R π e₂).min'_le j hj)
    have h3 : e₂.1 < (fS M R π e₂).min' (hempty.1 ⟨k, hk⟩) := by
      have := (mem_filter.1 hm2).2.1; exact this
    omega
  · exact hF.same_target h₁ h₂ hg heq
  · exfalso
    obtain ⟨k, hk, hk2⟩ := hF.earlier_exit h₂ h₁ hg.symm hlt
    have hm2 := (fS M R π e₁).min'_mem (hempty.2 ⟨k, hk⟩)
    have := hnext _ hm2 _ ((fS M R π e₂).min'_mem ⟨k, hk⟩)
      (fun j hj => (fS M R π e₁).min'_le j hj) (fun j hj => (fS M R π e₂).min'_le j hj)
    have hm1 := (fS M R π e₂).min'_le k hk
    have h3 : e₁.1 < (fS M R π e₁).min' (hempty.2 ⟨k, hk⟩) := (mem_filter.1 hm2).2.1
    omega

theorem FlowSpec.nxtSpec (hF : FlowSpec M R π) :
    NxtSpec (fE M R π U) Prod.snd (fun e => π e.1 e.2) Prod.fst (fnxt M R π U) where
  mem := by
    intro e he e' h
    obtain ⟨hS, rfl, hU⟩ := fnxt_eq_some h
    have hm := (fS M R π e).min'_mem hS
    simp only [fS, mem_filter] at hm
    rw [mem_fE] at he ⊢
    exact ⟨hm.1, he.2.2.2, hm.2.2, hU⟩
  link := by
    intro e he e' h
    obtain ⟨hS, rfl, -⟩ := fnxt_eq_some h
    rfl
  time := by
    intro e he e' h
    obtain ⟨hS, rfl, -⟩ := fnxt_eq_some h
    exact (mem_filter.1 ((fS M R π e).min'_mem hS)).2.1
  inj := by
    intro e₁ h₁ e₂ h₂ e' n₁ n₂
    obtain ⟨hS1, rfl, -⟩ := fnxt_eq_some n₁
    obtain ⟨hS2, he, -⟩ := fnxt_eq_some n₂
    have hg : π e₁.1 e₁.2 = π e₂.1 e₂.2 := (Prod.ext_iff.1 he).2
    have hk := (Prod.ext_iff.1 he).1
    refine hF.inj_of_next h₁ h₂ hg ?_ ⟨fun _ => hS2, fun _ => hS1⟩
    intro k hk1 k' hk2 hmin1 hmin2
    have a1 := le_antisymm ((fS M R π e₁).min'_le k hk1) (hmin1 _ ((fS M R π e₁).min'_mem hS1))
    have a2 := le_antisymm ((fS M R π e₂).min'_le k' hk2) (hmin2 _ ((fS M R π e₂).min'_mem hS2))
    simp only at hk
    rw [← a1, ← a2]; exact hk

open Classical in
theorem FlowSpec.card_tails (hF : FlowSpec M R π) :
    ((fE M R π U).filter fun e => fnxt M R π U e = none).card ≤
      (U.filter fun g => ∃ k ∈ R, g ∈ Gs M k).card +
        ((R ×ˢ U).filter fun e => e.2 ∈ Ls M e.1 ∧ π e.1 e.2 ∉ U).card := by
  set T := (fE M R π U).filter fun e => fnxt M R π U e = none
  have hsplit : T ⊆ (T.filter fun e => ¬ (fS M R π e).Nonempty) ∪
      (T.filter fun e => (fS M R π e).Nonempty) := by
    intro e he; simp only [mem_union, mem_filter]; tauto
  refine le_trans (card_le_card hsplit) (le_trans (card_union_le _ _) (Nat.add_le_add ?_ ?_))
  · apply card_le_card_of_injOn (fun e => π e.1 e.2)
    · intro e he
      have he' := mem_filter.1 he
      have h0 := mem_fE.1 (mem_filter.1 he'.1).1
      have hG := hF.maps _ h0.1 _ h0.2.2.1
      simp only [coe_filter, Set.mem_ofPred_eq]
      exact ⟨h0.2.2.2, e.1, h0.1, hG⟩
    · intro e₁ h₁ e₂ h₂ hg
      have h1 := mem_filter.1 h₁; have h2 := mem_filter.1 h₂
      refine hF.inj_of_next (mem_filter.1 h1.1).1 (mem_filter.1 h2.1).1 hg ?_ ⟨fun h => ?_,
          fun h => ?_⟩
      · intro k hk; exact absurd ⟨k, hk⟩ h1.2
      · exact absurd h h1.2
      · exact absurd h h2.2
  · let f : ℕ × V → ℕ × V := fun e =>
      if hS : (fS M R π e).Nonempty then ((fS M R π e).min' hS, π e.1 e.2) else e
    apply card_le_card_of_injOn f
    · intro e he
      have he' := mem_filter.1 he
      have hT := mem_filter.1 he'.1
      have h0 := mem_fE.1 hT.1
      have hnone := hT.2
      have hm := mem_filter.1 ((fS M R π e).min'_mem he'.2)
      simp only [f, dite_eq_left he'.2, coe_filter, Set.mem_ofPred_eq, mem_product]
      refine ⟨⟨hm.1, h0.2.2.2⟩, hm.2.2, ?_⟩
      intro hU
      unfold fnxt at hnone
      rw [dite_eq_left he'.2, ite_eq_left hU] at hnone
      exact Option.some_ne_none _ hnone
    · intro e₁ h₁ e₂ h₂ hf
      have h1 := mem_filter.1 h₁; have h2 := mem_filter.1 h₂
      simp only [f, dite_eq_left h1.2, dite_eq_left h2.2, Prod.ext_iff] at hf
      refine hF.inj_of_next (mem_filter.1 h1.1).1 (mem_filter.1 h2.1).1 hf.2 ?_
        ⟨fun _ => h2.2, fun _ => h1.2⟩
      intro k hk1 k' hk2 hmin1 hmin2
      have a1 := le_antisymm ((fS M R π e₁).min'_le k hk1) (hmin1 _ ((fS M R π e₁).min'_mem h1.2))
      have a2 := le_antisymm ((fS M R π e₂).min'_le k' hk2) (hmin2 _ ((fS M R π e₂).min'_mem h2.2))
      rw [← a1, ← a2]; exact hf.1

open Classical in
theorem FlowSpec.chains (hF : FlowSpec M R π) (n : ℕ) (hn : ∀ k ∈ R, k ≤ n) :
    ∃ (H : Finset (ℕ × V)) (ch : ℕ × V → List V),
      H.card ≤ (U.filter fun g => ∃ k ∈ R, g ∈ Gs M k).card +
        ((R ×ˢ U).filter fun e => e.2 ∈ Ls M e.1 ∧ π e.1 e.2 ∉ U).card ∧
      (∀ h ∈ H, ∀ P ∈ ch h, P ∈ U) ∧
      (∀ Rel : V → V → Prop, (∀ k ∈ R, ∀ l ∈ Ls M k, l ∈ U → π k l ∈ U → Rel l (π k l)) →
        ∀ h ∈ H, (ch h).IsChain Rel) ∧
      (∀ le : V → V → Prop, (∀ a, le a a) → (∀ a b c, le a b → le b c → le a c) →
        (∀ k ∈ R, ∀ l ∈ Ls M k, l ∈ U → π k l ∈ U → le l (π k l)) →
        ∀ Q : V → Prop, (∀ a b c, Q a → Q c → le a b → le b c → Q b) →
        ((R ×ˢ U).filter fun e => e.2 ∈ Ls M e.1 ∧ π e.1 e.2 ∈ U ∧
            ¬ (Q e.2 ↔ Q (π e.1 e.2))).card ≤
          2 * (H.filter fun h => ∃ P ∈ ch h, Q P).card) := by
  have hs := hF.nxtSpec (U := U)
  refine ⟨heads (fE M R π U) (fnxt M R π U), pts Prod.snd (fun e => π e.1 e.2) (fnxt M R π U) n,
    ?_, ?_, ?_, ?_⟩
  · rw [hs.card_heads]; exact hF.card_tails
  · intro h hh P hP
    have hhE := (mem_filter.1 hh).1
    simp only [pts, List.mem_cons, List.mem_map] at hP
    rcases hP with rfl | ⟨a, ha, rfl⟩
    · exact (mem_fE.1 hhE).2.1
    · exact (mem_fE.1 (hs.follow_mem n h hhE a ha)).2.2.2
  · intro Rel hR h hh
    refine hs.isChain_pts Rel ?_ n h (mem_filter.1 hh).1
    intro e he
    have h0 := mem_fE.1 he
    exact hR _ h0.1 _ h0.2.2.1 h0.2.1 h0.2.2.2
  · intro le hrefl htrans hle Q hQ
    have hle' : ∀ e ∈ fE M R π U, le e.2 (π e.1 e.2) := by
      intro e he
      have h0 := mem_fE.1 he
      exact hle _ h0.1 _ h0.2.2.1 h0.2.1 h0.2.2.2
    have := hs.card_cross_le n (fun e he => hn _ (mem_fE.1 he).1) le hrefl htrans hle' Q hQ
    refine le_trans (le_of_eq ?_) this
    congr 1
    ext e
    simp only [fE, mem_filter, mem_product]
    tauto

end Flow

end Halving.Chains.Chain
