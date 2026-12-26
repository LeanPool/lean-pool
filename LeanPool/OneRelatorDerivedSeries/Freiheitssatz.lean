/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
-- Modified by Lean Pool contributors in December 2026.
module

public import LeanPool.OneRelatorDerivedSeries.Defs
public import LeanPool.OneRelatorDerivedSeries.HnnEmbed
public import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Group

/-! # A free normal closure in the counterexample group -/

@[expose] public section

namespace LNB2501C273.Freiheitssatz

open LNB2501C273.HnnEmbed

/-! ### Section 1: Exponent sums and word reduction helpers -/

section WordHelpers

variable {S : Type*} [DecidableEq S]

/-- Exponent sum of generator `x` on a list of signed letters. -/
def listExpSum (x : S) : List (S × Bool) → ℤ
  | [] => 0
  | (s, b) :: rest => (if s = x then (if b then 1 else -1) else 0) + listExpSum x rest

lemma listExpSum_append (x : S) (L₁ L₂ : List (S × Bool)) :
    listExpSum x (L₁ ++ L₂) = listExpSum x L₁ + listExpSum x L₂ := by
  induction L₁ with
  | nil => simp [listExpSum]
  | cons hd rest ih =>
    rcases hd with ⟨s, b⟩
    simp [listExpSum, ih, add_assoc]

/-- Exponent sum homomorphism `exp_x : FreeGroup S →* Multiplicative ℤ`. -/
def expSum (x : S) : FreeGroup S →* Multiplicative ℤ :=
  FreeGroup.lift (fun s => Multiplicative.ofAdd (if s = x then (1 : ℤ) else 0))

/-- Integer-valued exponent sum of `x` in `w`. -/
def expSumInt (x : S) (w : FreeGroup S) : ℤ :=
  Multiplicative.toAdd (expSum x w)

lemma expSumInt_one (x : S) : expSumInt x 1 = 0 := by
  simp [expSumInt]

lemma expSumInt_mul (x : S) (u v : FreeGroup S) :
    expSumInt x (u * v) = expSumInt x u + expSumInt x v := by
  simp [expSumInt, map_mul]

lemma expSumInt_inv (x : S) (u : FreeGroup S) :
    expSumInt x u⁻¹ = -expSumInt x u := by
  simp [expSumInt, map_inv]

lemma expSumInt_zpow (x : S) (u : FreeGroup S) (k : ℤ) :
    expSumInt x (u ^ k) = k * expSumInt x u := by
  simp [expSumInt, map_zpow]

lemma expSumInt_conj (x : S) (g u : FreeGroup S) :
    expSumInt x (g * u * g⁻¹) = expSumInt x u := by
  rw [expSumInt_mul, expSumInt_mul, expSumInt_inv]
  ring

lemma expSumInt_of (x s : S) :
    expSumInt x (FreeGroup.of s) = if s = x then 1 else 0 := by
  simp [expSumInt, expSum]

lemma expSumInt_mk (x : S) (L : List (S × Bool)) :
    expSumInt x (FreeGroup.mk L) = listExpSum x L := by
  induction L with
  | nil => simp [listExpSum, expSumInt]; rfl
  | cons hd rest ih =>
    rcases hd with ⟨s, b⟩
    have hmk : FreeGroup.mk ((s, b) :: rest) =
        (if b then FreeGroup.of s else (FreeGroup.of s)⁻¹) * FreeGroup.mk rest := by
      cases b
      · change FreeGroup.mk ([(s, false)] ++ rest) = (FreeGroup.of s)⁻¹ * FreeGroup.mk rest
        rw [← FreeGroup.mul_mk]; rfl
      · change FreeGroup.mk ([(s, true)] ++ rest) = FreeGroup.of s * FreeGroup.mk rest
        rw [← FreeGroup.mul_mk]; rfl
    rw [hmk, expSumInt_mul, ih]
    cases b <;> by_cases hs : s = x <;> simp [listExpSum, hs, expSumInt_inv, expSumInt_of]

lemma expSumInt_toWord (x : S) (w : FreeGroup S) :
    listExpSum x w.toWord = expSumInt x w := by
  rw [← expSumInt_mk, FreeGroup.mk_toWord]

lemma exists_mem_of_listExpSum_ne_zero {x : S} {L : List (S × Bool)}
    (h : listExpSum x L ≠ 0) : ∃ b : Bool, (x, b) ∈ L := by
  induction L with
  | nil => exact absurd rfl h
  | cons hd rest ih =>
    rcases hd with ⟨s, b⟩
    by_cases hs : s = x
    · subst hs; exact ⟨b, by simp⟩
    · simp only [listExpSum, hs, ↓reduceIte, zero_add] at h
      obtain ⟨b', hb'⟩ := ih h
      exact ⟨b', by simp [hb']⟩

lemma exists_mem_of_expSumInt_ne_zero {x : S} {w : FreeGroup S}
    (h : expSumInt x w ≠ 0) : ∃ b : Bool, (x, b) ∈ w.toWord :=
  exists_mem_of_listExpSum_ne_zero (by rwa [expSumInt_toWord])

/-- No adjacent inverse pairs implies `FreeGroup.reduce L = L`. -/
lemma reduce_eq_self_of_no_adj :
    ∀ L : List (S × Bool),
      (∀ L₁ L₂ s b, L ≠ L₁ ++ (s, b) :: (s, !b) :: L₂) → FreeGroup.reduce L = L
  | [], _ => rfl
  | [_], _ => rfl
  | (s, b) :: (t, c) :: rest, hno => by
    have hrest : FreeGroup.reduce ((t, c) :: rest) = (t, c) :: rest :=
      reduce_eq_self_of_no_adj ((t, c) :: rest) fun L₁ L₂ z d heq =>
        hno ((s, b) :: L₁) L₂ z d (by simpa using congrArg (List.cons (s, b)) heq)
    rw [FreeGroup.reduce.cons, hrest]
    dsimp only
    split_ifs with h
    · exfalso
      rcases h with ⟨hst, hbc⟩
      subst hst
      have hc : c = !b := by cases b <;> cases c <;> simp at hbc ⊢
      subst hc
      exact hno [] rest s b rfl
    · rfl

lemma reduced_iff_no_adj (L : List (S × Bool)) :
    FreeGroup.reduce L = L ↔ ∀ L₁ L₂ s b, L ≠ L₁ ++ (s, b) :: (s, !b) :: L₂ := by
  constructor
  · intro hred L₁ L₂ s b heq
    exact FreeGroup.reduce.not (L₁ := L) (L₂ := L₁) (L₃ := L₂) (hred.trans heq)
  · exact reduce_eq_self_of_no_adj L

lemma reduced_sublist_mid {A B C : List (S × Bool)}
    (h : FreeGroup.reduce (A ++ B ++ C) = A ++ B ++ C) : FreeGroup.reduce B = B := by
  rw [reduced_iff_no_adj] at h ⊢
  intro L₁ L₂ s b heq
  apply h (A ++ L₁) (L₂ ++ C) s b
  rw [heq]
  simp [List.append_assoc]

omit [DecidableEq S] in
lemma countP_le_of_red_step (f : S × Bool → Bool) {L₁ L₂ : List (S × Bool)}
    (h : FreeGroup.Red.Step L₁ L₂) : L₂.countP f ≤ L₁.countP f := by
  cases h with
  | @not A B s b =>
    simp only [List.countP_append, List.countP_cons]
    omega

omit [DecidableEq S] in
lemma countP_le_of_red (f : S × Bool → Bool) {L₁ L₂ : List (S × Bool)}
    (h : FreeGroup.Red L₁ L₂) : L₂.countP f ≤ L₁.countP f := by
  induction h with
  | refl => exact le_refl _
  | tail _ hstep ih => exact (countP_le_of_red_step f hstep).trans ih

lemma countP_toWord_mk_le (f : S × Bool → Bool) (L : List (S × Bool)) :
    (FreeGroup.mk L).toWord.countP f ≤ L.countP f := by
  rw [FreeGroup.toWord_mk]
  exact countP_le_of_red f FreeGroup.reduce.red

/-- A free-group element is cyclically reduced if its reduced word does not start and end
with mutually inverse letters. -/
def IsCyclicallyReduced (r : FreeGroup S) : Prop :=
  ∀ s b m, r.toWord ≠ (s, b) :: m ++ [(s, !b)]

lemma exists_cyclicallyReduced_conj (r : FreeGroup S) :
    ∃ g r₀ : FreeGroup S,
      r₀ = g * r * g⁻¹ ∧ IsCyclicallyReduced r₀ ∧
      ∀ f : S × Bool → Bool, r₀.toWord.countP f ≤ r.toWord.countP f := by
  suffices h : ∀ n : ℕ, ∀ r : FreeGroup S, r.toWord.length ≤ n →
      ∃ g r₀ : FreeGroup S,
        r₀ = g * r * g⁻¹ ∧ IsCyclicallyReduced r₀ ∧
        ∀ f : S × Bool → Bool, r₀.toWord.countP f ≤ r.toWord.countP f from
    h r.toWord.length r (le_refl _)
  intro n
  induction n with
  | zero =>
    intro r hr
    refine ⟨1, r, by group, ?_, fun _ => le_refl _⟩
    intro s b m heq
    have := congrArg List.length heq
    simp at this
    omega
  | succ n ih =>
    intro r hr
    by_cases hcr : IsCyclicallyReduced r
    · exact ⟨1, r, by group, hcr, fun _ => le_refl _⟩
    · unfold IsCyclicallyReduced at hcr
      push Not at hcr
      obtain ⟨s, b, m, heq⟩ := hcr
      have hm_red : FreeGroup.reduce m = m := by
        have hred : FreeGroup.reduce ([(s, b)] ++ m ++ [(s, !b)]) = [(s, b)] ++ m ++ [(s, !b)] := by
          simpa [heq] using FreeGroup.reduce_toWord r
        exact reduced_sublist_mid hred
      let r' : FreeGroup S := FreeGroup.mk m
      have hr'_word : r'.toWord = m := by
        simp [r', FreeGroup.toWord_mk, hm_red]
      have hlen : r'.toWord.length ≤ n := by
        have := congrArg List.length heq
        simp at this
        rw [hr'_word]; omega
      have hconj_step : r' = (FreeGroup.mk [(s, b)])⁻¹ * r * FreeGroup.mk [(s, b)] := by
        have hr_eq : r = FreeGroup.mk [(s, b)] * r' * (FreeGroup.mk [(s, b)])⁻¹ := by
          have h1 : r = FreeGroup.mk ((s, b) :: m ++ [(s, !b)]) := by
            rw [← heq, FreeGroup.mk_toWord]
          have h2 : FreeGroup.mk [(s, !b)] = (FreeGroup.mk [(s, b)])⁻¹ := by
            cases b <;> rfl
          rw [h1]
          change FreeGroup.mk ([(s, b)] ++ m ++ [(s, !b)]) = _
          rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, h2]
        rw [hr_eq]; group
      obtain ⟨g', r₀, hr₀_eq, hr₀_cr, hr₀_cnt⟩ := ih r' hlen
      refine ⟨g' * (FreeGroup.mk [(s, b)])⁻¹, r₀, ?_, hr₀_cr, fun f => ?_⟩
      · rw [hr₀_eq, hconj_step]; group
      · refine (hr₀_cnt f).trans ?_
        rw [hr'_word, heq]
        simp only [List.countP_cons, List.countP_append]
        omega

lemma freeGroup_map_toWord {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (w : FreeGroup α) :
    (FreeGroup.map f w).toWord = w.toWord.map (fun p => (f p.1, p.2)) := by
  have hred : FreeGroup.reduce (w.toWord.map (fun p => (f p.1, p.2))) =
      w.toWord.map (fun p => (f p.1, p.2)) := by
    rw [reduced_iff_no_adj]
    intro L₁ L₂ y b heq
    have hidx : L₁.length + 1 < w.toWord.length := by
      have hlen := congrArg List.length heq
      simp at hlen
      omega
    have h1 : (w.toWord.map (fun p => (f p.1, p.2)))[L₁.length]'(by simp; omega) = (y, b) := by
      simp [heq]
    have h2 : (w.toWord.map (fun p => (f p.1, p.2)))[L₁.length + 1]'(by simp; omega) = (y, !b) := by
      simp [heq]
    simp only [List.getElem_map] at h1 h2
    have hfst : (w.toWord[L₁.length]'(by omega)).1 = (w.toWord[L₁.length + 1]'hidx).1 := by
      apply hf
      exact (congrArg Prod.fst h1).trans (congrArg Prod.fst h2).symm
    have hsnd : (w.toWord[L₁.length + 1]'hidx).2 = !(w.toWord[L₁.length]'(by omega)).2 := by
      have h1' := congrArg Prod.snd h1
      have h2' := congrArg Prod.snd h2
      rw [h1', h2']
    let a := (w.toWord[L₁.length]'(by omega)).1
    let c := (w.toWord[L₁.length]'(by omega)).2
    have hsplit : w.toWord = w.toWord.take L₁.length ++
        (a, c) :: (a, !c) :: w.toWord.drop (L₁.length + 2) := by
      conv_lhs => rw [← List.take_append_drop L₁.length w.toWord]
      congr 1
      rw [List.drop_eq_getElem_cons (by omega)]
      rw [List.drop_eq_getElem_cons hidx]
      have hp1 : w.toWord[L₁.length]'(by omega) = (a, c) := rfl
      have hp2 : w.toWord[L₁.length + 1]'hidx = (a, !c) :=
        Prod.ext hfst.symm hsnd
      rw [hp1, hp2]
    exact FreeGroup.reduce.not ((FreeGroup.reduce_toWord w).trans hsplit)
  conv_lhs => rw [← FreeGroup.mk_toWord (x := w)]
  rw [FreeGroup.map.mk, FreeGroup.toWord_mk, hred]

lemma freeGroup_map_injective {α β : Type*}
    {f : α → β} (hf : Function.Injective f) : Function.Injective (FreeGroup.map f) :=
  FreeGroup.map_injective hf

lemma countP_lt_length_of_mem_false {α : Type*} {L : List α} {f : α → Bool} {a : α}
    (ha : a ∈ L) (hf : f a = false) : L.countP f < L.length := by
  induction L with
  | nil => cases ha
  | cons hd rest ih =>
    simp only [List.countP_cons, List.length_cons]
    rcases List.mem_cons.1 ha with rfl | ha'
    · rw [hf]
      have hle : rest.countP f ≤ rest.length := List.countP_le_length
      simp; omega
    · have hlt := ih ha'
      cases h : f hd
      · simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [↓reduceIte]; omega

/-- Lift a list of letters whose generators all satisfy `P` to a list over `{s : S // P s}`. -/
def liftListToSub {P : S → Prop} :
    ∀ (L : List (S × Bool)), (∀ p ∈ L, P p.1) → List ({s : S // P s} × Bool)
  | [], _ => []
  | (s, b) :: rest, hP =>
    (⟨s, hP (s, b) (by simp)⟩, b) :: liftListToSub rest (fun p hp => hP p (by simp [hp]))

omit [DecidableEq S] in
lemma liftListToSub_map {P : S → Prop} (L : List (S × Bool)) (hP : ∀ p ∈ L, P p.1) :
    (liftListToSub L hP).map (fun p => (p.1.val, p.2)) = L := by
  induction L with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨s, b⟩
    simp [liftListToSub, ih]

omit [DecidableEq S] in
lemma liftListToSub_length {P : S → Prop} (L : List (S × Bool)) (hP : ∀ p ∈ L, P p.1) :
    (liftListToSub L hP).length = L.length := by
  have := congrArg List.length (liftListToSub_map L hP)
  simpa using this

omit [DecidableEq S] in
lemma map_mk_liftListToSub {P : S → Prop} (L : List (S × Bool)) (hP : ∀ p ∈ L, P p.1) :
    FreeGroup.map Subtype.val (FreeGroup.mk (liftListToSub L hP)) = FreeGroup.mk L := by
  rw [FreeGroup.map.mk, liftListToSub_map]

lemma liftListToSub_reduced {P : S → Prop} {L : List (S × Bool)} (hP : ∀ p ∈ L, P p.1)
    (hred : FreeGroup.reduce L = L) :
    FreeGroup.reduce (liftListToSub L hP) = liftListToSub L hP := by
  rw [reduced_iff_no_adj] at hred ⊢
  intro L₁ L₂ s b heq
  have hm := congrArg (List.map (fun p : {s : S // P s} × Bool => (p.1.val, p.2))) heq
  rw [liftListToSub_map] at hm
  simp only [List.map_append, List.map_cons] at hm
  exact hred _ _ s.val b hm

lemma liftListToSub_cyclicallyReduced {P : S → Prop} {L : List (S × Bool)} (hP : ∀ p ∈ L, P p.1)
    (hred : FreeGroup.reduce L = L)
    (hcr : IsCyclicallyReduced (FreeGroup.mk L)) :
    IsCyclicallyReduced (FreeGroup.mk (liftListToSub L hP)) := by
  intro s b m heq
  rw [FreeGroup.toWord_mk, liftListToSub_reduced hP hred] at heq
  have hm := congrArg (List.map (fun p : {s : S // P s} × Bool => (p.1.val, p.2))) heq
  rw [liftListToSub_map] at hm
  simp only [List.map_cons, List.map_append, List.map_nil] at hm
  exact hcr s.val b (m.map (fun p => (p.1.val, p.2))) (by rw [FreeGroup.toWord_mk, hred]; exact hm)

omit [DecidableEq S] in
lemma mem_liftListToSub_iff {P : S → Prop} {L : List (S × Bool)} (hP : ∀ p ∈ L, P p.1)
    {s : {s : S // P s}} {b : Bool} :
    (s, b) ∈ liftListToSub L hP ↔ (s.val, b) ∈ L := by
  constructor
  · intro h
    have := List.mem_map_of_mem (f := fun p : {s : S // P s} × Bool => (p.1.val, p.2)) h
    rwa [liftListToSub_map] at this
  · intro h
    rw [← liftListToSub_map L hP, List.mem_map] at h
    rcases h with ⟨⟨s', b'⟩, hmem, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨hs, hb⟩
    have hs' : s' = s := Subtype.ext hs
    subst hs'; subst hb
    exact hmem

end WordHelpers

/-! ### Section 2: Schreier rewrite for `ker(exp_x)` -/

section SchreierRewrite

variable {S : Type*} [DecidableEq S]

/-- A reduced list consisting solely of `x` has all entries of the same sign. -/
lemma reduced_all_eq_same_sign {x : S} :
    ∀ L : List (S × Bool),
      FreeGroup.reduce L = L → (∀ p ∈ L, p.1 = x) →
      (∀ p ∈ L, p = (x, true)) ∨ (∀ p ∈ L, p = (x, false))
  | [], _, _ => Or.inl (fun _ h => by cases h)
  | [(s, b)], _, hall => by
    have hs : s = x := hall (s, b) (by simp)
    subst hs
    cases b
    · right; intro p hp; exact List.mem_singleton.mp hp
    · left; intro p hp; exact List.mem_singleton.mp hp
  | (s, b) :: (t, c) :: rest, hred, hall => by
    have hs : s = x := hall (s, b) (by simp)
    have ht : t = x := hall (t, c) (by simp)
    rw [hs, ht] at hred hall ⊢
    have hbc : b = c := by
      by_contra hne
      have hc : c = !b := by cases b <;> cases c <;> simp at hne ⊢
      rw [hc] at hred
      exact FreeGroup.reduce.not (L₁ := (x, b) :: (x, !b) :: rest) (L₂ := []) (L₃ := rest) hred
    rw [← hbc] at hred hall ⊢
    have hred_tail : FreeGroup.reduce ((x, b) :: rest) = (x, b) :: rest := by
      have h := reduced_sublist_mid (A := [(x, b)]) (B := (x, b) :: rest) (C := [])
        (by simpa using hred)
      exact h
    have hall_tail : ∀ p ∈ (x, b) :: rest, p.1 = x := fun p hp => hall p (by simp [hp])
    rcases reduced_all_eq_same_sign ((x, b) :: rest) hred_tail hall_tail with hT | hF
    · left
      intro p hp
      rcases List.mem_cons.1 hp with rfl | hp'
      · exact hT (x, b) (by simp)
      · exact hT p hp'
    · right
      intro p hp
      rcases List.mem_cons.1 hp with rfl | hp'
      · exact hF (x, b) (by simp)
      · exact hF p hp'

lemma listExpSum_all_true {x : S} {L : List (S × Bool)} (h : ∀ p ∈ L, p = (x, true)) :
    listExpSum x L = L.length := by
  induction L with
  | nil => rfl
  | cons hd rest ih =>
    have hhd : hd = (x, true) := h hd (by simp)
    subst hhd
    have hrest := ih (fun p hp => h p (by simp [hp]))
    simp only [listExpSum, ↓reduceIte, hrest, List.length_cons, Nat.cast_add, Nat.cast_one]
    ring

lemma listExpSum_all_false {x : S} {L : List (S × Bool)} (h : ∀ p ∈ L, p = (x, false)) :
    listExpSum x L = -(L.length : ℤ) := by
  induction L with
  | nil => rfl
  | cons hd rest ih =>
    have hhd : hd = (x, false) := h hd (by simp)
    subst hhd
    have hrest := ih (fun p hp => h p (by simp [hp]))
    simp only [listExpSum, ↓reduceIte, Bool.false_eq_true, hrest, List.length_cons,
      Nat.cast_add, Nat.cast_one]
    ring

lemma reduced_all_eq_nil_of_expSum_zero {x : S} {L : List (S × Bool)}
    (hred : FreeGroup.reduce L = L) (hall : ∀ p ∈ L, p.1 = x) (hsum : listExpSum x L = 0) :
    L = [] := by
  rcases reduced_all_eq_same_sign L hred hall with hT | hF
  · rw [listExpSum_all_true hT] at hsum
    exact List.eq_nil_of_length_eq_zero (by omega)
  · rw [listExpSum_all_false hF] at hsum
    exact List.eq_nil_of_length_eq_zero (by omega)

lemma exists_init_last_of_ne_nil {α : Type*} :
    ∀ {L : List α}, L ≠ [] → ∃ init last, L = init ++ [last]
  | [], h => absurd rfl h
  | [a], _ => ⟨[], a, rfl⟩
  | a :: b :: rest, _ => by
    obtain ⟨init, last, heq⟩ := exists_init_last_of_ne_nil (List.cons_ne_nil b rest)
    exact ⟨a :: init, last, by rw [heq]; rfl⟩

lemma reduced_all_eq_pos {x : S} {L : List (S × Bool)}
    (hred : FreeGroup.reduce L = L) (hall : ∀ p ∈ L, p.1 = x) (hsum : 0 < listExpSum x L) :
    (∃ rest, L = (x, true) :: rest) ∧ (∃ init, L = init ++ [(x, true)]) := by
  rcases reduced_all_eq_same_sign L hred hall with hT | hF
  · have hne : L ≠ [] := by
      intro hnil; subst hnil; simp [listExpSum] at hsum
    constructor
    · cases L with
      | nil => exact absurd rfl hne
      | cons hd rest =>
        have hhd : hd = (x, true) := hT hd (by simp)
        exact ⟨rest, by rw [hhd]⟩
    · obtain ⟨init, lst, hlast⟩ := exists_init_last_of_ne_nil hne
      have hlst : lst = (x, true) := hT lst (by rw [hlast]; simp)
      exact ⟨init, by rw [hlast, hlst]⟩
  · rw [listExpSum_all_false hF] at hsum
    omega

lemma reduced_all_eq_neg {x : S} {L : List (S × Bool)}
    (hred : FreeGroup.reduce L = L) (hall : ∀ p ∈ L, p.1 = x) (hsum : listExpSum x L < 0) :
    (∃ rest, L = (x, false) :: rest) ∧ (∃ init, L = init ++ [(x, false)]) := by
  rcases reduced_all_eq_same_sign L hred hall with hT | hF
  · rw [listExpSum_all_true hT] at hsum
    omega
  · have hne : L ≠ [] := by
      intro hnil; subst hnil; simp [listExpSum] at hsum
    constructor
    · cases L with
      | nil => exact absurd rfl hne
      | cons hd rest =>
        have hhd : hd = (x, false) := hF hd (by simp)
        exact ⟨rest, by rw [hhd]⟩
    · obtain ⟨init, lst, hlast⟩ := exists_init_last_of_ne_nil hne
      have hlst : lst = (x, false) := hF lst (by rw [hlast]; simp)
      exact ⟨init, by rw [hlast, hlst]⟩

/-- Schreier embedding `F({s ≠ x} × ℤ) →* F(S)` sending `(s, i) ↦ x^i s x^(-i)`. -/
def schreierEmbed (x : S) : FreeGroup ({s : S // s ≠ x} × ℤ) →* FreeGroup S :=
  FreeGroup.lift (fun p => FreeGroup.of x ^ p.2 * FreeGroup.of p.1.val * FreeGroup.of x ^ (-p.2))

/-- Rewrite a word `L` over `S` starting at `x`-exponent `k` into a word over `{s ≠ x} × ℤ`. -/
def rewriteList (x : S) : ℤ → List (S × Bool) → List (({s : S // s ≠ x} × ℤ) × Bool)
  | _, [] => []
  | k, (s, b) :: rest =>
    if h : s = x then
      rewriteList x (k + if b then 1 else -1) rest
    else
      ((⟨s, h⟩, k), b) :: rewriteList x k rest

lemma rewriteList_length (x : S) (k : ℤ) (L : List (S × Bool)) :
    (rewriteList x k L).length = L.countP (fun p => decide (p.1 ≠ x)) := by
  induction L generalizing k with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨s, b⟩
    unfold rewriteList
    by_cases h : s = x
    · simp [h, ih]
    · simp [h, ih]

lemma rewriteList_append (x : S) (k : ℤ) (L₁ L₂ : List (S × Bool)) :
    rewriteList x k (L₁ ++ L₂) =
      rewriteList x k L₁ ++ rewriteList x (k + listExpSum x L₁) L₂ := by
  induction L₁ generalizing k with
  | nil => simp [rewriteList, listExpSum]
  | cons hd rest ih =>
    rcases hd with ⟨s, b⟩
    simp only [List.cons_append, rewriteList, listExpSum]
    by_cases h : s = x
    · simp only [h, ↓reduceDIte, ↓reduceIte]
      rw [ih (k + if b then 1 else -1), add_assoc]
    · simp only [h, ↓reduceDIte, ↓reduceIte, zero_add, List.cons_append]
      rw [ih k]

lemma schreierEmbed_rewriteList (x : S) (k : ℤ) (L : List (S × Bool)) :
    schreierEmbed x (FreeGroup.mk (rewriteList x k L)) =
      FreeGroup.of x ^ k * FreeGroup.mk L * FreeGroup.of x ^ (-(k + listExpSum x L)) := by
  induction L generalizing k with
  | nil =>
    simp only [rewriteList, listExpSum, add_zero]
    change (1 : FreeGroup S) = FreeGroup.of x ^ k * 1 * FreeGroup.of x ^ (-k)
    group
  | cons hd rest ih =>
    rcases hd with ⟨s, b⟩
    have hmk : FreeGroup.mk ((s, b) :: rest) =
        (if b then FreeGroup.of s else (FreeGroup.of s)⁻¹) * FreeGroup.mk rest := by
      cases b
      · change FreeGroup.mk ([(s, false)] ++ rest) = (FreeGroup.of s)⁻¹ * FreeGroup.mk rest
        rw [← FreeGroup.mul_mk]; rfl
      · change FreeGroup.mk ([(s, true)] ++ rest) = FreeGroup.of s * FreeGroup.mk rest
        rw [← FreeGroup.mul_mk]; rfl
    simp only [rewriteList, listExpSum]
    by_cases h : s = x
    · subst h
      simp only [↓reduceDIte, ↓reduceIte]
      rw [ih (k + if b then 1 else -1), hmk]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have h1 : FreeGroup.of s ^ (k + -1) = FreeGroup.of s ^ k * (FreeGroup.of s)⁻¹ := by
          rw [zpow_add, zpow_neg_one]
        have h2 : -(k + -1 + listExpSum s rest) = -(k + (-1 + listExpSum s rest)) := by ring
        rw [h1, h2]; group
      · simp only [↓reduceIte]
        have h1 : FreeGroup.of s ^ (k + 1) = FreeGroup.of s ^ k * FreeGroup.of s := by
          rw [zpow_add, zpow_one]
        have h2 : -(k + 1 + listExpSum s rest) = -(k + (1 + listExpSum s rest)) := by ring
        rw [h1, h2]; group
    · simp only [h, ↓reduceDIte, ↓reduceIte, zero_add]
      have hmk' : FreeGroup.mk (((⟨s, h⟩, k), b) :: rewriteList x k rest) =
          (if b then FreeGroup.of (⟨s, h⟩, k) else (FreeGroup.of (⟨s, h⟩, k))⁻¹) *
            FreeGroup.mk (rewriteList x k rest) := by
        cases b
        · change FreeGroup.mk ([((⟨s, h⟩, k), false)] ++ rewriteList x k rest) = _
          rw [← FreeGroup.mul_mk]; rfl
        · change FreeGroup.mk ([((⟨s, h⟩, k), true)] ++ rewriteList x k rest) = _
          rw [← FreeGroup.mul_mk]; rfl
      rw [hmk', map_mul, ih k, hmk]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, map_inv, schreierEmbed, FreeGroup.lift_apply_of]
        group
      · simp only [↓reduceIte, schreierEmbed, FreeGroup.lift_apply_of]
        group

lemma schreierEmbed_rewriteList_zero {x : S} {w : FreeGroup S} (hsum : expSumInt x w = 0) :
    schreierEmbed x (FreeGroup.mk (rewriteList x 0 w.toWord)) = w := by
  have h := schreierEmbed_rewriteList x 0 w.toWord
  rw [expSumInt_toWord, hsum, FreeGroup.mk_toWord] at h
  simpa using h

lemma mem_rewriteList_of_mem {x s : S} (hs : s ≠ x) {b : Bool} {k : ℤ} {L : List (S × Bool)}
    (hmem : (s, b) ∈ L) : ∃ j : ℤ, ((⟨s, hs⟩, j), b) ∈ rewriteList x k L := by
  induction L generalizing k with
  | nil => cases hmem
  | cons hd rest ih =>
    rcases hd with ⟨s', b'⟩
    simp only [rewriteList]
    rcases List.mem_cons.1 hmem with heq | hmem'
    · injection heq with hs' hb'
      subst hs'; subst hb'
      simp only [hs, ↓reduceDIte]
      exact ⟨k, by simp⟩
    · by_cases hs' : s' = x
      · simp only [hs', ↓reduceDIte]
        exact ih hmem'
      · simp only [hs', ↓reduceDIte]
        obtain ⟨j, hj⟩ := ih (k := k) hmem'
        exact ⟨j, List.mem_cons_of_mem _ hj⟩

lemma mem_of_mem_rewriteList {x : S} {p : ({s : S // s ≠ x} × ℤ) × Bool} {k : ℤ}
    {L : List (S × Bool)} (hmem : p ∈ rewriteList x k L) : (p.1.1.val, p.2) ∈ L := by
  induction L generalizing k with
  | nil => simp [rewriteList] at hmem
  | cons hd rest ih =>
    rcases hd with ⟨s', b'⟩
    simp only [rewriteList] at hmem
    by_cases hs' : s' = x
    · simp only [hs', ↓reduceDIte] at hmem
      exact List.mem_cons_of_mem _ (ih hmem)
    · simp only [hs', ↓reduceDIte, List.mem_cons] at hmem
      rcases hmem with rfl | hmem'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hmem')

lemma rewriteList_eq_nil_iff {x : S} {k : ℤ} {L : List (S × Bool)} :
    rewriteList x k L = [] ↔ ∀ p ∈ L, p.1 = x := by
  induction L generalizing k with
  | nil => simp [rewriteList]
  | cons hd rest ih =>
    rcases hd with ⟨s, b⟩
    simp only [rewriteList]
    by_cases hs : s = x
    · simp [hs, ih]
    · simp [hs]

lemma rewriteList_eq_cons {x : S} {k : ℤ} {L : List (S × Bool)}
    {s : {s : S // s ≠ x}} {j : ℤ} {b : Bool} {M' : List (({s : S // s ≠ x} × ℤ) × Bool)}
    (h : rewriteList x k L = ((s, j), b) :: M') :
    ∃ X L', L = X ++ (s.val, b) :: L' ∧ (∀ p ∈ X, p.1 = x) ∧
      k + listExpSum x X = j ∧ rewriteList x j L' = M' := by
  induction L generalizing k with
  | nil => simp [rewriteList] at h
  | cons hd rest ih =>
    rcases hd with ⟨s', b'⟩
    simp only [rewriteList] at h
    by_cases hs' : s' = x
    · simp only [hs', ↓reduceDIte] at h
      obtain ⟨X, L', hL, hX, hsum, hM⟩ := ih h
      refine ⟨(s', b') :: X, L', by simp [hL], ?_, ?_, hM⟩
      · intro p hp
        rcases List.mem_cons.1 hp with rfl | hp'
        · exact hs'
        · exact hX p hp'
      · simp only [listExpSum, hs', ↓reduceIte]
        linarith
    · simp only [hs', ↓reduceDIte, List.cons.injEq, Prod.mk.injEq] at h
      rcases h with ⟨⟨⟨hs_eq, hj_eq⟩, hb_eq⟩, hM⟩
      rcases s with ⟨sv, hsv⟩
      simp only [Subtype.mk.injEq] at hs_eq
      subst hs_eq; subst hj_eq; subst hb_eq
      refine ⟨[], rest, rfl, ?_, by simp [listExpSum], hM⟩
      intro _ hp; cases hp

lemma rewriteList_eq_append {x : S} {k : ℤ} {L : List (S × Bool)}
    {M₁ M₂ : List (({s : S // s ≠ x} × ℤ) × Bool)}
    (h : rewriteList x k L = M₁ ++ M₂) :
    ∃ L₁ L₂, L = L₁ ++ L₂ ∧ rewriteList x k L₁ = M₁ ∧
      rewriteList x (k + listExpSum x L₁) L₂ = M₂ := by
  induction M₁ generalizing k L with
  | nil =>
    exact ⟨[], L, rfl, rfl, by simpa [listExpSum] using h⟩
  | cons hd M₁' ih =>
    rcases hd with ⟨⟨s, j⟩, b⟩
    simp only [List.cons_append] at h
    obtain ⟨X, L', hL, hX, hsum, hM⟩ := rewriteList_eq_cons h
    obtain ⟨L₁', L₂, hL', hM₁', hM₂⟩ := ih hM
    refine ⟨X ++ (s.val, b) :: L₁', L₂, ?_, ?_, ?_⟩
    · rw [hL, hL']; simp [List.append_assoc]
    · rw [rewriteList_append, rewriteList_eq_nil_iff.2 hX, List.nil_append, hsum]
      simp only [rewriteList, s.property, ↓reduceDIte, hM₁']
    · have hexp : listExpSum x (X ++ (s.val, b) :: L₁') = listExpSum x X + listExpSum x L₁' := by
        rw [listExpSum_append]
        simp [listExpSum, s.property]
      rw [hexp, ← add_assoc, hsum]
      exact hM₂

lemma rewriteList_reduced {x : S} {k : ℤ} {L : List (S × Bool)}
    (hred : FreeGroup.reduce L = L) :
    FreeGroup.reduce (rewriteList x k L) = rewriteList x k L := by
  rw [reduced_iff_no_adj]
  intro M₁ M₂ p b heq
  rcases p with ⟨s, j⟩
  obtain ⟨L₁, L₂, hL, _, hM₂⟩ := rewriteList_eq_append heq
  obtain ⟨X₁, L₂', hL₂, _, hsum₁, hM₂'⟩ := rewriteList_eq_cons hM₂
  obtain ⟨X₂, L₃, hL₂', hX₂, hsum₂, _⟩ := rewriteList_eq_cons hM₂'
  have hsumX₂ : listExpSum x X₂ = 0 := by linarith
  have hL_full : L = (L₁ ++ X₁ ++ [(s.val, b)]) ++ X₂ ++ ((s.val, !b) :: L₃) := by
    rw [hL, hL₂, hL₂']; simp [List.append_assoc]
  have hX₂_red : FreeGroup.reduce X₂ = X₂ := reduced_sublist_mid (hL_full ▸ hred)
  have hX₂_nil : X₂ = [] := reduced_all_eq_nil_of_expSum_zero hX₂_red hX₂ hsumX₂
  subst hX₂_nil
  rw [List.append_nil] at hL_full
  have hbad : L = (L₁ ++ X₁) ++ (s.val, b) :: (s.val, !b) :: L₃ := by
    simpa [List.append_assoc] using hL_full
  exact (reduced_iff_no_adj L).1 hred (L₁ ++ X₁) L₃ s.val b hbad

lemma rewriteList_cyclicallyReduced {x : S} {r : FreeGroup S}
    (hcr : IsCyclicallyReduced r) (hsum : expSumInt x r = 0) :
    IsCyclicallyReduced (FreeGroup.mk (rewriteList x 0 r.toWord)) := by
  have hredL : FreeGroup.reduce r.toWord = r.toWord := FreeGroup.reduce_toWord r
  have hredM : FreeGroup.reduce (rewriteList x 0 r.toWord) = rewriteList x 0 r.toWord :=
    rewriteList_reduced hredL
  have hsumL : listExpSum x r.toWord = 0 := by rw [expSumInt_toWord, hsum]
  intro p b Mmid heq
  rw [FreeGroup.toWord_mk, hredM] at heq
  rcases p with ⟨s, j⟩
  obtain ⟨X₁, L', hL, hX₁, hj₁, hM'⟩ := rewriteList_eq_cons heq
  obtain ⟨Lmid, L₂, hL', _, hMlast⟩ := rewriteList_eq_append hM'
  obtain ⟨X₂, X₃, hL₂, _, hj₂, hX₃nil⟩ := rewriteList_eq_cons hMlast
  have hX₃ : ∀ q ∈ X₃, q.1 = x := rewriteList_eq_nil_iff.1 hX₃nil
  have hL_split : r.toWord = X₁ ++ [(s.val, b)] ++ Lmid ++ X₂ ++ [(s.val, !b)] ++ X₃ := by
    rw [hL, hL', hL₂]; simp [List.append_assoc]
  have hsumX₁ : listExpSum x X₁ = j := by linarith
  have hsumX₃ : listExpSum x X₃ = -j := by
    have htot := congrArg (listExpSum x) hL_split
    rw [hsumL] at htot
    simp only [listExpSum_append, listExpSum, s.property, ↓reduceIte, zero_add] at htot
    have hmid_eq : j + listExpSum x Lmid + listExpSum x X₂ = j := by linarith
    linarith
  have hX₁_red : FreeGroup.reduce X₁ = X₁ := by
    have hred' : FreeGroup.reduce ([] ++ X₁ ++ ([(s.val, b)] ++ Lmid ++ X₂ ++ [(s.val, !b)] ++ X₃)) =
        [] ++ X₁ ++ ([(s.val, b)] ++ Lmid ++ X₂ ++ [(s.val, !b)] ++ X₃) := by
      have heq' : [] ++ X₁ ++ ([(s.val, b)] ++ Lmid ++ X₂ ++ [(s.val, !b)] ++ X₃) = r.toWord := by
        rw [hL_split]; simp [List.append_assoc]
      rw [heq']; exact hredL
    exact reduced_sublist_mid hred'
  have hX₃_red : FreeGroup.reduce X₃ = X₃ := by
    have hred' : FreeGroup.reduce ((X₁ ++ [(s.val, b)] ++ Lmid ++ X₂ ++ [(s.val, !b)]) ++ X₃ ++ []) =
        (X₁ ++ [(s.val, b)] ++ Lmid ++ X₂ ++ [(s.val, !b)]) ++ X₃ ++ [] := by
      have heq' : (X₁ ++ [(s.val, b)] ++ Lmid ++ X₂ ++ [(s.val, !b)]) ++ X₃ ++ [] = r.toWord := by
        rw [hL_split]; simp [List.append_assoc]
      rw [heq']; exact hredL
    exact reduced_sublist_mid hred'
  rcases lt_trichotomy j 0 with hj_neg | rfl | hj_pos
  · obtain ⟨rest₁, hX₁_hd⟩ := (reduced_all_eq_neg hX₁_red hX₁ (by linarith)).1
    obtain ⟨init₃, hX₃_last⟩ := (reduced_all_eq_pos hX₃_red hX₃ (by linarith)).2
    apply hcr x false (rest₁ ++ [(s.val, b)] ++ Lmid ++ X₂ ++ [(s.val, !b)] ++ init₃)
    rw [hL_split, hX₁_hd, hX₃_last]
    simp [List.append_assoc]
  · have h1 : X₁ = [] := reduced_all_eq_nil_of_expSum_zero hX₁_red hX₁ (by linarith)
    have h3 : X₃ = [] := reduced_all_eq_nil_of_expSum_zero hX₃_red hX₃ (by linarith)
    apply hcr s.val b (Lmid ++ X₂)
    rw [hL_split, h1, h3]
    simp [List.append_assoc]
  · obtain ⟨rest₁, hX₁_hd⟩ := (reduced_all_eq_pos hX₁_red hX₁ (by linarith)).1
    obtain ⟨init₃, hX₃_last⟩ := (reduced_all_eq_neg hX₃_red hX₃ (by linarith)).2
    apply hcr x true (rest₁ ++ [(s.val, b)] ++ Lmid ++ X₂ ++ [(s.val, !b)] ++ init₃)
    rw [hL_split, hX₁_hd, hX₃_last]
    simp [List.append_assoc]

/-- If a reduced word with `x`-exponent sum 0 rewrites with all indices 0,
then `x` does not occur. -/
lemma no_mem_of_rewriteList_all_zero {x : S} :
    ∀ (M : List (({s : S // s ≠ x} × ℤ) × Bool)) (L : List (S × Bool)),
      FreeGroup.reduce L = L → listExpSum x L = 0 →
      rewriteList x 0 L = M → (∀ q ∈ M, q.1.2 = 0) →
      ∀ p ∈ L, p.1 ≠ x
  | [], L, hred, hsum, hM, _ => by
    have hall : ∀ p ∈ L, p.1 = x := rewriteList_eq_nil_iff.1 hM
    have hnil : L = [] := reduced_all_eq_nil_of_expSum_zero hred hall hsum
    subst hnil; intro p hp; cases hp
  | ((s, j), b) :: M', L, hred, hsum, hM, hall0 => by
    have hj : j = 0 := hall0 ((s, j), b) (by simp)
    subst hj
    obtain ⟨X, L', hL, hX, hsumX, hM'⟩ := rewriteList_eq_cons hM
    have hX_red : FreeGroup.reduce X = X :=
      reduced_sublist_mid (A := []) (B := X) (C := (s.val, b) :: L') (by simpa [← hL] using hred)
    have hX_nil : X = [] := reduced_all_eq_nil_of_expSum_zero hX_red hX (by linarith)
    subst hX_nil
    simp only [List.nil_append] at hL
    subst hL
    have hL'_red : FreeGroup.reduce L' = L' :=
      reduced_sublist_mid (A := [(s.val, b)]) (B := L') (C := []) (by simpa using hred)
    have hL'_sum : listExpSum x L' = 0 := by
      simp only [listExpSum, s.property, ↓reduceIte, zero_add] at hsum
      exact hsum
    have hrest := no_mem_of_rewriteList_all_zero M' L' hL'_red hL'_sum hM'
      (fun q hq => hall0 q (by simp [hq]))
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp'
    · exact s.property
    · exact hrest p hp'

/-- In Subcase B (`exp_t(r) = 0`, `r` cyclically reduced, involving `t` and some non-`t` letter),
the rewritten word cannot have all indices equal. -/
lemma exists_distinct_indices_of_subcaseB {t : S} {r : FreeGroup S}
    (hcr : IsCyclicallyReduced r) (hsum : expSumInt t r = 0)
    (ht : ∃ b : Bool, (t, b) ∈ r.toWord) (hne : rewriteList t 0 r.toWord ≠ []) :
    ∃ p₁ ∈ rewriteList t 0 r.toWord, ∃ p₂ ∈ rewriteList t 0 r.toWord, p₁.1.2 ≠ p₂.1.2 := by
  by_contra hall_eq
  push Not at hall_eq
  cases hM : rewriteList t 0 r.toWord with
  | nil => exact hne hM
  | cons hd tail =>
    obtain ⟨m, hm_def⟩ : ∃ m : ℤ, hd.1.2 = m := ⟨hd.1.2, rfl⟩
    have hm : ∀ q ∈ rewriteList t 0 r.toWord, q.1.2 = m := by
      intro q hq
      exact (hall_eq q hq hd (by rw [hM]; simp)).trans hm_def
    have hredL : FreeGroup.reduce r.toWord = r.toWord := FreeGroup.reduce_toWord r
    have hsumL : listExpSum t r.toWord = 0 := by rw [expSumInt_toWord, hsum]
    rcases lt_trichotomy m 0 with hm_neg | hm_zero | hm_pos
    · -- m < 0: starts with (t, false) and ends with (t, true)
      rcases hd with ⟨⟨s₁, j₁⟩, b₁⟩
      have hj₁ : j₁ = m := hm_def
      rw [hj₁] at hM
      obtain ⟨X₁, L', hL, hX₁, hsumX₁, _⟩ := rewriteList_eq_cons hM
      obtain ⟨initM, lstM, hlastM⟩ := exists_init_last_of_ne_nil hne
      rcases lstM with ⟨⟨s₂, j₂⟩, b₂⟩
      have hj₂ : j₂ = m := hm ((s₂, j₂), b₂) (by rw [hlastM]; simp)
      rw [hj₂] at hlastM
      obtain ⟨Linit, Ltail, hL2, _, hMlast⟩ := rewriteList_eq_append hlastM
      obtain ⟨X₂, X₃, hLtail, _, hsum2, hX₃nil⟩ := rewriteList_eq_cons hMlast
      have hX₃ : ∀ q ∈ X₃, q.1 = t := rewriteList_eq_nil_iff.1 hX₃nil
      have hsumX₃ : listExpSum t X₃ = -m := by
        have htot := congrArg (listExpSum t) (hL2.trans (by rw [hLtail]))
        rw [hsumL] at htot
        simp only [listExpSum_append, listExpSum, s₂.property, ↓reduceIte, zero_add] at htot
        linarith
      have hX₁_red : FreeGroup.reduce X₁ = X₁ := by
        have hred' : FreeGroup.reduce ([] ++ X₁ ++ ((s₁.val, b₁) :: L')) =
            [] ++ X₁ ++ ((s₁.val, b₁) :: L') := by
          have heq' : [] ++ X₁ ++ ((s₁.val, b₁) :: L') = r.toWord := by rw [hL]; rfl
          rw [heq']; exact hredL
        exact reduced_sublist_mid hred'
      have hX₃_red : FreeGroup.reduce X₃ = X₃ := by
        have hred' : FreeGroup.reduce ((Linit ++ X₂ ++ [(s₂.val, b₂)]) ++ X₃ ++ []) =
            (Linit ++ X₂ ++ [(s₂.val, b₂)]) ++ X₃ ++ [] := by
          have heq' : (Linit ++ X₂ ++ [(s₂.val, b₂)]) ++ X₃ ++ [] = r.toWord := by
            rw [hL2, hLtail]; simp [List.append_assoc]
          rw [heq']; exact hredL
        exact reduced_sublist_mid hred'
      obtain ⟨rest₁, hX₁_hd⟩ := (reduced_all_eq_neg hX₁_red hX₁ (by linarith)).1
      obtain ⟨init₃, hX₃_last⟩ := (reduced_all_eq_pos hX₃_red hX₃ (by linarith)).2
      have hhd_eq : r.toWord = (t, false) :: (rest₁ ++ (s₁.val, b₁) :: L') := by
        rw [hL, hX₁_hd]; rfl
      have hlast_eq : r.toWord = (Linit ++ X₂ ++ [(s₂.val, b₂)] ++ init₃) ++ [(t, true)] := by
        rw [hL2, hLtail, hX₃_last]; simp [List.append_assoc]
      have hlen_ge : 2 ≤ r.toWord.length := by
        cases hrest : rest₁ ++ (s₁.val, b₁) :: L' with
        | nil =>
          have : (s₁.val, b₁) ∈ ([] : List (S × Bool)) := hrest ▸ by simp
          cases this
        | cons _ _ => rw [hhd_eq, hrest]; simp
      obtain ⟨mid, hmid⟩ : ∃ mid, r.toWord = (t, false) :: mid ++ [(t, true)] := by
        cases htail : rest₁ ++ (s₁.val, b₁) :: L' with
        | nil =>
          rw [hhd_eq, htail] at hlen_ge; simp at hlen_ge
        | cons y ys =>
          obtain ⟨init', last', hylast⟩ := exists_init_last_of_ne_nil (List.cons_ne_nil y ys)
          have h1 : r.toWord = ((t, false) :: init') ++ [last'] := by
            rw [hhd_eq, htail, hylast]; rfl
          have h2 := h1.symm.trans hlast_eq
          have hlast_t : last' = (t, true) := by simpa using List.append_inj_right' h2 rfl
          exact ⟨init', by rw [h1, hlast_t]⟩
      exact hcr t false mid hmid
    · -- m = 0: t never occurs in r.toWord
      have hno := no_mem_of_rewriteList_all_zero _ r.toWord hredL hsumL rfl
        (fun q hq => by rw [hm q hq, hm_zero])
      obtain ⟨b, hb⟩ := ht
      exact hno (t, b) hb rfl
    · -- m > 0: starts with (t, true) and ends with (t, false)
      rcases hd with ⟨⟨s₁, j₁⟩, b₁⟩
      have hj₁ : j₁ = m := hm_def
      rw [hj₁] at hM
      obtain ⟨X₁, L', hL, hX₁, hsumX₁, _⟩ := rewriteList_eq_cons hM
      obtain ⟨initM, lstM, hlastM⟩ := exists_init_last_of_ne_nil hne
      rcases lstM with ⟨⟨s₂, j₂⟩, b₂⟩
      have hj₂ : j₂ = m := hm ((s₂, j₂), b₂) (by rw [hlastM]; simp)
      rw [hj₂] at hlastM
      obtain ⟨Linit, Ltail, hL2, _, hMlast⟩ := rewriteList_eq_append hlastM
      obtain ⟨X₂, X₃, hLtail, _, hsum2, hX₃nil⟩ := rewriteList_eq_cons hMlast
      have hX₃ : ∀ q ∈ X₃, q.1 = t := rewriteList_eq_nil_iff.1 hX₃nil
      have hsumX₃ : listExpSum t X₃ = -m := by
        have htot := congrArg (listExpSum t) (hL2.trans (by rw [hLtail]))
        rw [hsumL] at htot
        simp only [listExpSum_append, listExpSum, s₂.property, ↓reduceIte, zero_add] at htot
        linarith
      have hX₁_red : FreeGroup.reduce X₁ = X₁ := by
        have hred' : FreeGroup.reduce ([] ++ X₁ ++ ((s₁.val, b₁) :: L')) =
            [] ++ X₁ ++ ((s₁.val, b₁) :: L') := by
          have heq' : [] ++ X₁ ++ ((s₁.val, b₁) :: L') = r.toWord := by rw [hL]; rfl
          rw [heq']; exact hredL
        exact reduced_sublist_mid hred'
      have hX₃_red : FreeGroup.reduce X₃ = X₃ := by
        have hred' : FreeGroup.reduce ((Linit ++ X₂ ++ [(s₂.val, b₂)]) ++ X₃ ++ []) =
            (Linit ++ X₂ ++ [(s₂.val, b₂)]) ++ X₃ ++ [] := by
          have heq' : (Linit ++ X₂ ++ [(s₂.val, b₂)]) ++ X₃ ++ [] = r.toWord := by
            rw [hL2, hLtail]; simp [List.append_assoc]
          rw [heq']; exact hredL
        exact reduced_sublist_mid hred'
      obtain ⟨rest₁, hX₁_hd⟩ := (reduced_all_eq_pos hX₁_red hX₁ (by linarith)).1
      obtain ⟨init₃, hX₃_last⟩ := (reduced_all_eq_neg hX₃_red hX₃ (by linarith)).2
      have hhd_eq : r.toWord = (t, true) :: (rest₁ ++ (s₁.val, b₁) :: L') := by
        rw [hL, hX₁_hd]; rfl
      have hlast_eq : r.toWord = (Linit ++ X₂ ++ [(s₂.val, b₂)] ++ init₃) ++ [(t, false)] := by
        rw [hL2, hLtail, hX₃_last]; simp [List.append_assoc]
      have hlen_ge : 2 ≤ r.toWord.length := by
        cases hrest : rest₁ ++ (s₁.val, b₁) :: L' with
        | nil =>
          have : (s₁.val, b₁) ∈ ([] : List (S × Bool)) := hrest ▸ by simp
          cases this
        | cons _ _ => rw [hhd_eq, hrest]; simp
      obtain ⟨mid, hmid⟩ : ∃ mid, r.toWord = (t, true) :: mid ++ [(t, false)] := by
        cases htail : rest₁ ++ (s₁.val, b₁) :: L' with
        | nil =>
          rw [hhd_eq, htail] at hlen_ge; simp at hlen_ge
        | cons y ys =>
          obtain ⟨init', last', hylast⟩ := exists_init_last_of_ne_nil (List.cons_ne_nil y ys)
          have h1 : r.toWord = ((t, true) :: init') ++ [last'] := by
            rw [hhd_eq, htail, hylast]; rfl
          have h2 := h1.symm.trans hlast_eq
          have hlast_f : last' = (t, false) := by simpa using List.append_inj_right' h2 rfl
          exact ⟨init', by rw [h1, hlast_f]⟩
      exact hcr t true mid hmid

end SchreierRewrite

/-! ### Section 3: Min/Max on nonempty lists of integers -/

lemma list_int_exists_min_max :
    ∀ L : List ℤ, L ≠ [] → ∃ m M : ℤ, m ∈ L ∧ M ∈ L ∧ ∀ z ∈ L, m ≤ z ∧ z ≤ M
  | [], h => absurd rfl h
  | [a], _ => ⟨a, a, by simp, by simp, fun z hz => by
      rw [List.mem_singleton] at hz
      subst z
      exact ⟨le_refl _, le_refl _⟩⟩
  | a :: b :: rest, _ => by
    obtain ⟨m, M, hm, hM, hbound⟩ := list_int_exists_min_max (b :: rest) (List.cons_ne_nil _ _)
    refine ⟨min a m, max a M, ?_, ?_, ?_⟩
    · rcases min_cases a m with ⟨heq, _⟩ | ⟨heq, _⟩ <;> simp [heq, hm]
    · rcases max_cases a M with ⟨heq, _⟩ | ⟨heq, _⟩ <;> simp [heq, hM]
    · intro z hz
      rcases List.mem_cons.1 hz with rfl | hz'
      · exact ⟨min_le_left _ _, le_max_left _ _⟩
      · obtain ⟨h1, h2⟩ := hbound z hz'
        exact ⟨le_trans (min_le_right _ _) h1, le_trans h2 (le_max_right _ _)⟩

/-! ### Section 4: Magnus's Freiheitssatz (McCool–Schupp induction) -/

/-- Statement of Magnus's Freiheitssatz for a fixed word length bound. -/
def FreiheitssatzAt (n : ℕ) : Prop :=
  ∀ (S : Type) [DecidableEq S] (r : FreeGroup S) (t : S),
    r.toWord.length = n →
    IsCyclicallyReduced r →
    (∃ b : Bool, (t, b) ∈ r.toWord) →
    Function.Injective
      ((PresentedGroup.mk ({r} : Set (FreeGroup S))).comp
        (FreeGroup.map (Subtype.val : {s : S // s ≠ t} → S)))

/-- Degenerate case: `r` involves only `t`. -/
lemma freiheitssatz_degenerate {S : Type} [DecidableEq S] (r : FreeGroup S) (t : S)
    (honly : ∀ p ∈ r.toWord, p.1 = t) :
    Function.Injective
      ((PresentedGroup.mk ({r} : Set (FreeGroup S))).comp
        (FreeGroup.map (Subtype.val : {s : S // s ≠ t} → S))) := by
  let f : S → FreeGroup {s : S // s ≠ t} := fun s =>
    if h : s = t then 1 else FreeGroup.of ⟨s, h⟩
  have hkill : FreeGroup.lift f r = 1 := by
    have hL : ∀ L : List (S × Bool), (∀ p ∈ L, p.1 = t) → FreeGroup.lift f (FreeGroup.mk L) = 1 :=
      by
      intro L hL
      induction L with
      | nil => exact map_one _
      | cons hd rest ih =>
        rcases hd with ⟨s, b⟩
        have hs : s = t := hL (s, b) (by simp)
        subst hs
        have hmk : FreeGroup.mk ((s, b) :: rest) =
            (if b then FreeGroup.of s else (FreeGroup.of s)⁻¹) * FreeGroup.mk rest := by
          cases b
          · change FreeGroup.mk ([(s, false)] ++ rest) = (FreeGroup.of s)⁻¹ * FreeGroup.mk rest
            rw [← FreeGroup.mul_mk]; rfl
          · change FreeGroup.mk ([(s, true)] ++ rest) = FreeGroup.of s * FreeGroup.mk rest
            rw [← FreeGroup.mul_mk]; rfl
        rw [hmk, map_mul, ih (fun p hp => hL p (by simp [hp])), mul_one]
        cases b <;> simp [f]
    rw [← FreeGroup.mk_toWord (x := r)]
    exact hL r.toWord honly
  let retr : PresentedGroup ({r} : Set (FreeGroup S)) →* FreeGroup {s : S // s ≠ t} :=
    PresentedGroup.toGroup (f := f) (fun w hw => by
      rw [Set.mem_singleton_iff] at hw; subst hw; exact hkill)
  have hleft : ∀ u : FreeGroup {s : S // s ≠ t},
      retr ((PresentedGroup.mk {r}) (FreeGroup.map Subtype.val u)) = u := by
    have hcomp : (retr.comp ((PresentedGroup.mk {r}).comp (FreeGroup.map Subtype.val))) =
        MonoidHom.id (FreeGroup {s : S // s ≠ t}) := by
      apply FreeGroup.ext_hom
      intro s
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, FreeGroup.map.of]
      change retr (PresentedGroup.of s.val) = FreeGroup.of s
      simp [retr, f, s.property]
    exact fun u => DFunLike.congr_fun hcomp u
  exact Function.LeftInverse.injective hleft

private abbrev BoundedLetter {S : Type} (t x : S) (m M : ℤ) :=
  {p : {s : S // s ≠ x} × ℤ // p.1.val = t → m ≤ p.2 ∧ p.2 ≤ M}

private abbrev LowerLetter {S : Type} (t x : S) (m M : ℤ) :=
  {p : BoundedLetter t x m M // p.val.1.val = t → p.val.2 < M}

private abbrev UpperLetter {S : Type} (t x : S) (m M : ℤ) :=
  {p : BoundedLetter t x m M // p.val.1.val = t → m < p.val.2}

private def shiftLetter {S : Type} (t x : S) (m M : ℤ) :
    LowerLetter t x m M ≃ UpperLetter t x m M :=
  { toFun := fun p =>
      ⟨⟨(p.val.val.1, p.val.val.2 + 1), fun hpt => by
        dsimp only at hpt ⊢
        have ⟨hlo, _⟩ := p.val.property hpt
        have hhi := p.property hpt
        omega⟩,
       fun hpt => by
        dsimp only at hpt ⊢
        have ⟨hlo, _⟩ := p.val.property hpt
        omega⟩
    invFun := fun q =>
      ⟨⟨(q.val.val.1, q.val.val.2 - 1), fun hqt => by
        dsimp only at hqt ⊢
        have ⟨_, hhi⟩ := q.val.property hqt
        have hlo := q.property hqt
        omega⟩,
       fun hqt => by
        dsimp only at hqt ⊢
        have ⟨_, hhi⟩ := q.val.property hqt
        omega⟩
    left_inv := fun p => by apply Subtype.ext; apply Subtype.ext; ext <;> simp
    right_inv := fun q => by apply Subtype.ext; apply Subtype.ext; ext <;> simp }

private def schreierRepresentation {S : Type} [DecidableEq S] {t x : S}
    (ht_ne : t ≠ x) {m M : ℤ} (hm_le_M : m ≤ M)
    {r0 : FreeGroup (BoundedLetter t x m M)} {G : Type*} [Group G]
    (ρ : PresentedGroup {r0} →* G) (τ : G) : FreeGroup S →* G :=
  let tm : BoundedLetter t x m M := ⟨(⟨t, ht_ne⟩, m), fun _ ↦ ⟨le_refl m, hm_le_M⟩⟩
  FreeGroup.lift (fun s =>
    if hsx : s = x then τ
    else if hst : s = t then τ ^ (-m) * ρ (PresentedGroup.of tm) * τ ^ m
    else ρ (PresentedGroup.of ⟨(⟨s, hsx⟩, 0), fun h => absurd h hst⟩))

private lemma schreierRepresentation_on_letters {S : Type} [DecidableEq S] {t x : S}
    (ht_ne : t ≠ x) {m M : ℤ} (hm_le_M : m ≤ M)
    {r0 : FreeGroup (BoundedLetter t x m M)} {G : Type*} [Group G]
    (ρ : PresentedGroup {r0} →* G) (τ : G)
    (hτ_gen : ∀ p : LowerLetter t x m M,
      τ * ρ (PresentedGroup.of p.val) * τ⁻¹ = ρ (PresentedGroup.of (shiftLetter t x m M p).val))
    (hτ_inv_gen : ∀ p : LowerLetter t x m M,
      τ⁻¹ * ρ (PresentedGroup.of (shiftLetter t x m M p).val) * τ = ρ (PresentedGroup.of p.val)) :
    ∀ p : BoundedLetter t x m M,
      schreierRepresentation ht_ne hm_le_M ρ τ (schreierEmbed x (FreeGroup.of p.val)) =
        ρ (PresentedGroup.of p) := by
  let S0 := BoundedLetter t x m M
  let A0 := LowerLetter t x m M
  let shift := shiftLetter t x m M
  let Ψ := schreierRepresentation ht_ne hm_le_M ρ τ
  let tm : S0 := ⟨(⟨t, ht_ne⟩, m), fun _ ↦ ⟨le_refl m, hm_le_M⟩⟩
  change ∀ p : S0, Ψ (schreierEmbed x (FreeGroup.of p.val)) = ρ (PresentedGroup.of p)
  rintro ⟨⟨⟨s, hsx⟩, i⟩, hp⟩
  simp only [schreierEmbed, FreeGroup.lift_apply_of, map_mul, map_zpow, Ψ, schreierRepresentation,
      ↓reduceDIte]
  by_cases hst : s = t
  · subst hst
    obtain ⟨hmi, hiM⟩ := hp rfl
    simp only [hsx, ↓reduceDIte]
    obtain ⟨k, hk⟩ : ∃ k : ℕ, i = m + (k : ℤ) := ⟨(i - m).toNat, by omega⟩
    have hstep : ∀ (k : ℕ) (hle : m + (k : ℤ) ≤ M),
        τ ^ (m + (k : ℤ)) * (τ ^ (-m) * ρ (PresentedGroup.of tm) * τ ^ m) *
          τ ^ (-(m + (k : ℤ))) =
        ρ (PresentedGroup.of ⟨(⟨s, hsx⟩, m + (k : ℤ)), fun _ => ⟨by omega, hle⟩⟩) := by
      intro k
      induction k with
      | zero =>
        intro hle
        simp only [Nat.cast_zero, add_zero]
        have h1 : τ ^ m * (τ ^ (-m) * ρ (PresentedGroup.of tm) * τ ^ m) * τ ^ (-m) =
            ρ (PresentedGroup.of tm) := by
          rw [← mul_assoc, ← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul,
            mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
        exact h1
      | succ k ihk =>
        intro hle
        have hprev := ihk (by omega)
        let pA : A0 :=
          ⟨⟨(⟨s, hsx⟩, m + (k : ℤ)), fun _ => ⟨by omega, by omega⟩⟩, fun _ => by dsimp only; omega⟩
        have hconj := hτ_gen pA
        have hshift_eq : (shift pA).val =
            (⟨(⟨s, hsx⟩, m + ((k + 1 : ℕ) : ℤ)), fun _ => ⟨by omega, hle⟩⟩ : S0) := by
          apply Subtype.ext
          apply Prod.ext
          · rfl
          · change m + (k : ℤ) + 1 = m + ((k + 1 : ℕ) : ℤ)
            push_cast; ring
        rw [hshift_eq] at hconj
        rw [← hconj, ← hprev]
        have hpow1 : τ ^ (m + ((k + 1 : ℕ) : ℤ)) = τ * τ ^ (m + (k : ℤ)) := by
          rw [← zpow_one_add]; congr 1; push_cast; ring
        have hpow2 : τ ^ (-(m + ((k + 1 : ℕ) : ℤ))) = τ ^ (-(m + (k : ℤ))) * τ⁻¹ := by
          rw [← zpow_neg_one, ← zpow_add]; congr 1; push_cast; ring
        rw [hpow1, hpow2]
        group
    subst hk
    exact hstep k hiM
  · simp only [hsx, hst, ↓reduceDIte]
    have hgen_z : ∀ j : ℤ,
        τ ^ j * ρ (PresentedGroup.of ⟨(⟨s, hsx⟩, 0), fun h => absurd h hst⟩) * τ ^ (-j) =
        ρ (PresentedGroup.of ⟨(⟨s, hsx⟩, j), fun h => absurd h hst⟩) := by
      intro j
      refine Int.induction_on j ?_ ?_ ?_
      · simp
      · intro k ihk
        let pA : A0 := ⟨⟨(⟨s, hsx⟩, (k : ℤ)), fun h => absurd h hst⟩, fun h => absurd h hst⟩
        have hconj := hτ_gen pA
        rw [← ihk] at hconj
        have hshift_eq : (shift pA).val =
            (⟨(⟨s, hsx⟩, (k : ℤ) + 1), fun h => absurd h hst⟩ : S0) := by
          apply Subtype.ext; rfl
        rw [hshift_eq] at hconj
        rw [← hconj]
        have h1 : τ ^ ((k : ℤ) + 1) = τ * τ ^ (k : ℤ) := by rw [add_comm, zpow_add, zpow_one]
        have h2 : τ ^ (-((k : ℤ) + 1)) = τ ^ (-(k : ℤ)) * τ⁻¹ := by
          rw [neg_add, zpow_add, zpow_neg_one]
        rw [h1, h2]; group
      · intro k ihk
        let pA : A0 := ⟨⟨(⟨s, hsx⟩, -(k : ℤ) - 1), fun h => absurd h hst⟩, fun h => absurd h hst⟩
        have hconj := hτ_inv_gen pA
        have hshift_eq : (shift pA).val =
            (⟨(⟨s, hsx⟩, -(k : ℤ)), fun h => absurd h hst⟩ : S0) := by
          apply Subtype.ext; ext
          · rfl
          · dsimp [shift, shiftLetter, pA]; ring
        rw [hshift_eq, ← ihk] at hconj
        rw [← hconj]
        have h1 : τ ^ (-(k : ℤ) - 1) = τ⁻¹ * τ ^ (-(k : ℤ)) := by
          rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one]
        have h2 : τ ^ (-(-(k : ℤ) - 1)) = τ ^ (-(-(k : ℤ))) * τ := by
          have : -(-(k : ℤ) - 1) = -(-(k : ℤ)) + 1 := by ring
          rw [this, zpow_add, zpow_one]
        rw [h1, h2]; group
    exact hgen_z i

private lemma injective_of_schreierRepresentation {S : Type} [DecidableEq S]
    (r : FreeGroup S) (t x : S) {m M : ℤ} (hsum : expSumInt x r = 0)
    {r0 : FreeGroup (BoundedLetter t x m M)} {G : Type*} [Group G]
    (ρ : PresentedGroup {r0} →* G) (hρ_inj : Function.Injective ρ)
    (Ψ : FreeGroup S →* G) (Ψ_bar : PresentedGroup {r} →* G)
    (hΨ_bar_mk : ∀ w : FreeGroup S, Ψ_bar (PresentedGroup.mk {r} w) = Ψ w)
    (hΨ_eq_ρ : Ψ.comp ((schreierEmbed x).comp
      (FreeGroup.map (Subtype.val : BoundedLetter t x m M → _))) =
        ρ.comp (PresentedGroup.mk {r0}))
    (hfA_inj : Function.Injective ((PresentedGroup.mk {r0}).comp
      (FreeGroup.map (Subtype.val : LowerLetter t x m M → BoundedLetter t x m M)))) :
    Function.Injective ((PresentedGroup.mk ({r} : Set (FreeGroup S))).comp
        (FreeGroup.map (Subtype.val : {s : S // s ≠ t} → S))) := by
  let P0 : {s : S // s ≠ x} × ℤ → Prop := fun p ↦ p.1.val = t → m ≤ p.2 ∧ p.2 ≤ M
  let S0 := BoundedLetter t x m M
  let A0 := LowerLetter t x m M
  let fA := (PresentedGroup.mk {r0}).comp (FreeGroup.map (Subtype.val : A0 → S0))
  -- Now prove injectivity on FreeGroup {s : S // s ≠ t}
  rw [injective_iff_map_eq_one]
  intro u hu
  simp only [MonoidHom.comp_apply] at hu
  let w : FreeGroup S := FreeGroup.map Subtype.val u
  -- exp_x(w) = 0 because exp_x factors through PresentedGroup {r}
  have hexp_w : expSumInt x w = 0 := by
    let exp_bar : PresentedGroup ({r} : Set (FreeGroup S)) →* Multiplicative ℤ :=
      PresentedGroup.toGroup (f := fun s => expSum x (FreeGroup.of s)) (fun w' hw' => by
        rw [Set.mem_singleton_iff] at hw'; rw [hw']
        have hlift : FreeGroup.lift (fun s => expSum x (FreeGroup.of s)) = expSum x := by
          apply FreeGroup.ext_hom; intro s; simp
        rw [hlift]
        change Multiplicative.ofAdd (expSumInt x r) = 1
        rw [hsum]; rfl)
    have hcomp : exp_bar.comp (PresentedGroup.mk {r}) = expSum x := by
      apply FreeGroup.ext_hom; intro s
      change exp_bar (PresentedGroup.of s) = expSum x (FreeGroup.of s)
      simp [exp_bar]
    have h1 : expSum x w = 1 := by
      rw [← DFunLike.congr_fun hcomp w, MonoidHom.comp_apply, hu, map_one]
    change Multiplicative.toAdd (expSum x w) = 0
    rw [h1]; rfl
  -- Every letter of w.toWord is ≠ t
  have hw_no_t : ∀ p ∈ w.toWord, p.1 ≠ t := by
    intro p hp
    have hword : w.toWord = u.toWord.map (fun q => (q.1.val, q.2)) :=
      freeGroup_map_toWord Subtype.val_injective u
    rw [hword, List.mem_map] at hp
    rcases hp with ⟨⟨s, _⟩, _, rfl⟩
    exact s.property
  -- Rewrite w into rewriteList x 0 w.toWord, which lies in A0 ⊆ S0
  let Mw := rewriteList x 0 w.toWord
  have hMw_no_t : ∀ p ∈ Mw, p.1.1.val ≠ t := fun p hp =>
    hw_no_t (p.1.1.val, p.2) (mem_of_mem_rewriteList hp)
  have hMw_P0 : ∀ p ∈ Mw, P0 p.1 := fun p hp hpt => absurd hpt (hMw_no_t p hp)
  let Mw_S0 := liftListToSub Mw hMw_P0
  have hMw_A0 : ∀ p ∈ Mw_S0, p.1.val.1.val = t → p.1.val.2 < M := by
    intro p hp hpt
    have hmem : (p.1.val, p.2) ∈ Mw := (mem_liftListToSub_iff hMw_P0).1 hp
    exact absurd hpt (hMw_no_t _ hmem)
  let v0 : FreeGroup A0 := FreeGroup.mk (liftListToSub Mw_S0 hMw_A0)
  have hw_eq : w = schreierEmbed x (FreeGroup.map (Subtype.val : S0 → _)
      (FreeGroup.map (Subtype.val : A0 → S0) v0)) := by
    rw [map_mk_liftListToSub Mw_S0 hMw_A0, map_mk_liftListToSub Mw hMw_P0]
    exact (schreierEmbed_rewriteList_zero hexp_w).symm
  -- Evaluate Ψ on w
  have hΨ_w : Ψ w = 1 := by
    rw [← hΨ_bar_mk w, hu, map_one]
  have hρ_v0 : ρ (fA v0) = 1 := by
    have h1 := DFunLike.congr_fun hΨ_eq_ρ (FreeGroup.map (Subtype.val : A0 → S0) v0)
    simp only [MonoidHom.comp_apply] at h1
    rw [← hw_eq, hΨ_w] at h1
    exact h1.symm
  have hv0_one : v0 = 1 :=
    hfA_inj (hρ_inj (hρ_v0.trans (map_one ρ).symm) |>.trans (map_one fA).symm)
  have hw_one : w = 1 := by
    rw [hw_eq, hv0_one, map_one, map_one, map_one]
  exact freeGroup_map_injective Subtype.val_injective (hw_one.trans (map_one _).symm)

/-- Shared HNN step for Subcase A and Subcase C: `x ≠ t`, `exp_x(r) = 0`, and
`|rewriteList x 0 r.toWord| < n`. -/
lemma freiheitssatz_expSum_zero_other {n : ℕ}
    (ih : ∀ m < n, FreiheitssatzAt m)
    {S : Type} [DecidableEq S] (r : FreeGroup S) (t x : S)
    (hxt : x ≠ t)
    (hcr : IsCyclicallyReduced r)
    (ht : ∃ b : Bool, (t, b) ∈ r.toWord)
    (hsum : expSumInt x r = 0)
    (hlen : (rewriteList x 0 r.toWord).length < n) :
    Function.Injective
      ((PresentedGroup.mk ({r} : Set (FreeGroup S))).comp
        (FreeGroup.map (Subtype.val : {s : S // s ≠ t} → S))) := by
  let M_raw := rewriteList x 0 r.toWord
  have hredM : FreeGroup.reduce M_raw = M_raw := rewriteList_reduced (FreeGroup.reduce_toWord r)
  have hcrM : IsCyclicallyReduced (FreeGroup.mk M_raw) := rewriteList_cyclicallyReduced hcr hsum
  have ht_ne : t ≠ x := hxt.symm
  -- Indices of t_i appearing in M_raw
  let tIdx : List ℤ := M_raw.filterMap (fun p => if p.1.1.val = t then some p.1.2 else none)
  have htIdx_ne : tIdx ≠ [] := by
    obtain ⟨b, hb⟩ := ht
    obtain ⟨j, hj⟩ := mem_rewriteList_of_mem ht_ne (k := 0) hb
    intro hnil
    have hj_mem : j ∈ tIdx := by
      simp only [tIdx, List.mem_filterMap]
      exact ⟨((⟨t, ht_ne⟩, j), b), hj, by simp⟩
    rw [hnil] at hj_mem
    cases hj_mem
  obtain ⟨m, M, hm_mem, hM_mem, hbound⟩ := list_int_exists_min_max tIdx htIdx_ne
  have hm_le_M : m ≤ M := (hbound M hM_mem).1
  -- Restrict to S₀ = { (s, i) : s = t → m ≤ i ≤ M }
  let P0 : ({s : S // s ≠ x} × ℤ) → Prop := fun p => p.1.val = t → m ≤ p.2 ∧ p.2 ≤ M
  have hP0_all : ∀ p ∈ M_raw, P0 p.1 := by
    intro p hp hpt
    have hmem : p.1.2 ∈ tIdx := by
      simp only [tIdx, List.mem_filterMap]
      exact ⟨p, hp, by simp [hpt]⟩
    exact hbound p.1.2 hmem
  let S0 := BoundedLetter t x m M
  let r0_list : List (S0 × Bool) := liftListToSub M_raw hP0_all
  let r0 : FreeGroup S0 := FreeGroup.mk r0_list
  have hr0_word : r0.toWord = r0_list := by
    dsimp only [r0]
    rw [FreeGroup.toWord_mk, liftListToSub_reduced hP0_all hredM]
  have hr0_len : r0.toWord.length < n := by
    rw [hr0_word, liftListToSub_length]; exact hlen
  have hr0_cr : IsCyclicallyReduced r0 :=
    liftListToSub_cyclicallyReduced hP0_all hredM hcrM
  let tM : S0 := ⟨(⟨t, ht_ne⟩, M), fun _ => ⟨hm_le_M, le_refl M⟩⟩
  let tm : S0 := ⟨(⟨t, ht_ne⟩, m), fun _ => ⟨le_refl m, hm_le_M⟩⟩
  have htM_mem : ∃ b : Bool, (tM, b) ∈ r0.toWord := by
    simp only [tIdx, List.mem_filterMap] at hM_mem
    rcases hM_mem with ⟨⟨⟨s, j⟩, b⟩, hmem, hsome⟩
    split_ifs at hsome with hst
    injection hsome with hjM
    have hs_eq : s = ⟨t, ht_ne⟩ := Subtype.ext hst
    subst hs_eq; subst hjM
    exact ⟨b, by rw [hr0_word, mem_liftListToSub_iff]; exact hmem⟩
  have htm_mem : ∃ b : Bool, (tm, b) ∈ r0.toWord := by
    simp only [tIdx, List.mem_filterMap] at hm_mem
    rcases hm_mem with ⟨⟨⟨s, j⟩, b⟩, hmem, hsome⟩
    split_ifs at hsome with hst
    injection hsome with hjm
    have hs_eq : s = ⟨t, ht_ne⟩ := Subtype.ext hst
    subst hs_eq; subst hjm
    exact ⟨b, by rw [hr0_word, mem_liftListToSub_iff]; exact hmem⟩
  -- Apply IH to r0 with tM and tm
  let H0 := PresentedGroup ({r0} : Set (FreeGroup S0))
  have hinj_M := ih r0.toWord.length hr0_len S0 r0 tM rfl hr0_cr htM_mem
  have hinj_m := ih r0.toWord.length hr0_len S0 r0 tm rfl hr0_cr htm_mem
  -- Define A0 and B0 inside S0
  let A0 := LowerLetter t x m M
  let B0 := UpperLetter t x m M
  let incA0 : A0 → {p : S0 // p ≠ tM} := fun p =>
    ⟨p.val, fun heq => by
      have h1 : p.val.val.1.val = t := congrArg (fun q : S0 => q.val.1.val) heq
      have h2 : p.val.val.2 = M := congrArg (fun q : S0 => q.val.2) heq
      have hlt := p.property h1
      omega⟩
  let incB0 : B0 → {p : S0 // p ≠ tm} := fun p =>
    ⟨p.val, fun heq => by
      have h1 : p.val.val.1.val = t := congrArg (fun q : S0 => q.val.1.val) heq
      have h2 : p.val.val.2 = m := congrArg (fun q : S0 => q.val.2) heq
      have hgt := p.property h1
      omega⟩
  have hincA0_inj : Function.Injective incA0 := fun _ _ h =>
    Subtype.ext (congrArg (Subtype.val : {p : S0 // p ≠ tM} → S0) h)
  have hincB0_inj : Function.Injective incB0 := fun _ _ h =>
    Subtype.ext (congrArg (Subtype.val : {p : S0 // p ≠ tm} → S0) h)
  let fA : FreeGroup A0 →* H0 :=
    (PresentedGroup.mk {r0}).comp (FreeGroup.map (Subtype.val : A0 → S0))
  let fB : FreeGroup B0 →* H0 :=
    (PresentedGroup.mk {r0}).comp (FreeGroup.map (Subtype.val : B0 → S0))
  have hfA_inj : Function.Injective fA := by
    have hcomp : fA = ((PresentedGroup.mk {r0}).comp (FreeGroup.map Subtype.val)).comp
        (FreeGroup.map incA0) := by
      apply FreeGroup.ext_hom; intro p; simp [fA, incA0]
    rw [hcomp]
    exact hinj_M.comp (freeGroup_map_injective hincA0_inj)
  have hfB_inj : Function.Injective fB := by
    have hcomp : fB = ((PresentedGroup.mk {r0}).comp (FreeGroup.map Subtype.val)).comp
        (FreeGroup.map incB0) := by
      apply FreeGroup.ext_hom; intro p; simp [fB, incB0]
    rw [hcomp]
    exact hinj_m.comp (freeGroup_map_injective hincB0_inj)
  let shift := shiftLetter t x m M
  let φ : fA.range ≃* fB.range :=
    ((MonoidHom.ofInjective hfA_inj).symm.trans (FreeGroup.freeGroupCongr shift)).trans
      (MonoidHom.ofInjective hfB_inj)
  -- Apply HNN Embedding Lemma
  obtain ⟨Ω, ρ, τ, hρ_inj, hτ_rel⟩ := exists_hnn_embedding fA.range fB.range φ
  -- Key conjugation relation on generators of A0
  have hτ_gen : ∀ p : A0,
      τ * ρ (PresentedGroup.of p.val) * τ⁻¹ = ρ (PresentedGroup.of (shift p).val) := by
    intro p
    have hmemA : PresentedGroup.of p.val ∈ fA.range :=
      ⟨FreeGroup.of p, by simp [fA, PresentedGroup.of]⟩
    have hφ_eq : (φ ⟨PresentedGroup.of p.val, hmemA⟩ : H0) = PresentedGroup.of (shift p).val := by
      have h1 : (MonoidHom.ofInjective hfA_inj).symm ⟨PresentedGroup.of p.val, hmemA⟩ =
          FreeGroup.of p := by
        apply (MonoidHom.ofInjective hfA_inj).injective
        rw [MulEquiv.apply_symm_apply]
        apply Subtype.ext
        change PresentedGroup.of p.val = fA (FreeGroup.of p)
        simp [fA, PresentedGroup.of]
      change (MonoidHom.ofInjective hfB_inj
        (FreeGroup.freeGroupCongr shift
          ((MonoidHom.ofInjective hfA_inj).symm ⟨PresentedGroup.of p.val, hmemA⟩)) : H0) = _
      rw [h1]
      change fB (FreeGroup.freeGroupCongr shift (FreeGroup.of p)) = PresentedGroup.of (shift p).val
      simp [fB, PresentedGroup.of]
    have hrel := hτ_rel ⟨PresentedGroup.of p.val, hmemA⟩
    rwa [hφ_eq] at hrel
  have hτ_inv_gen : ∀ p : A0,
      τ⁻¹ * ρ (PresentedGroup.of (shift p).val) * τ = ρ (PresentedGroup.of p.val) := by
    intro p
    have h := hτ_gen p
    calc τ⁻¹ * ρ (PresentedGroup.of (shift p).val) * τ
        = τ⁻¹ * (τ * ρ (PresentedGroup.of p.val) * τ⁻¹) * τ := by rw [h]
      _ = ρ (PresentedGroup.of p.val) := by group
  let Ψ := schreierRepresentation ht_ne hm_le_M ρ τ
  have hΨ_S0 := schreierRepresentation_on_letters ht_ne hm_le_M ρ τ hτ_gen hτ_inv_gen
  -- Homomorphism equality on FreeGroup S0
  have hΨ_eq_ρ : (Ψ.comp ((schreierEmbed x).comp (FreeGroup.map (Subtype.val : S0 → _)))) =
      ρ.comp (PresentedGroup.mk {r0}) := by
    apply FreeGroup.ext_hom
    intro p
    simpa [PresentedGroup.of] using hΨ_S0 p
  -- Hence Ψ kills r!
  have hΨ_r : Ψ r = 1 := by
    have hr_eq : r = schreierEmbed x (FreeGroup.map Subtype.val r0) := by
      rw [map_mk_liftListToSub M_raw hP0_all]
      exact (schreierEmbed_rewriteList_zero hsum).symm
    rw [hr_eq]
    have h1 := DFunLike.congr_fun hΨ_eq_ρ r0
    simp only [MonoidHom.comp_apply] at h1
    rw [h1, PresentedGroup.one_of_mem (Set.mem_singleton r0), map_one]
  -- So Ψ factors through PresentedGroup {r}
  let Ψ_bar : PresentedGroup ({r} : Set (FreeGroup S)) →* Equiv.Perm Ω :=
    PresentedGroup.toGroup (f := fun s => Ψ (FreeGroup.of s)) (fun w hw => by
      rw [Set.mem_singleton_iff] at hw; subst hw
      have hlift : FreeGroup.lift (fun s => Ψ (FreeGroup.of s)) = Ψ := by
        apply FreeGroup.ext_hom; intro s; simp
      rw [hlift]; exact hΨ_r)
  have hΨ_bar_mk : ∀ w : FreeGroup S, Ψ_bar (PresentedGroup.mk {r} w) = Ψ w := by
    have hcomp : Ψ_bar.comp (PresentedGroup.mk {r}) = Ψ := by
      apply FreeGroup.ext_hom; intro s
      change Ψ_bar (PresentedGroup.of s) = Ψ (FreeGroup.of s)
      simp [Ψ_bar]
    exact fun w => DFunLike.congr_fun hcomp w
  exact injective_of_schreierRepresentation r t x hsum ρ hρ_inj Ψ Ψ_bar
    hΨ_bar_mk hΨ_eq_ρ hfA_inj

/-- Subcase B: `exp_t(r) = 0`, `r` involves `t` and at least one other generator. -/
lemma freiheitssatz_expSum_zero_self {n : ℕ}
    (ih : ∀ m < n, FreiheitssatzAt m)
    {S : Type} [DecidableEq S] (r : FreeGroup S) (t : S)
    (hlen_r : r.toWord.length = n)
    (hcr : IsCyclicallyReduced r)
    (ht : ∃ b : Bool, (t, b) ∈ r.toWord)
    (hother : ∃ s : S, s ≠ t ∧ ∃ b : Bool, (s, b) ∈ r.toWord)
    (hsum : expSumInt t r = 0) :
    Function.Injective
      ((PresentedGroup.mk ({r} : Set (FreeGroup S))).comp
        (FreeGroup.map (Subtype.val : {s : S // s ≠ t} → S))) := by
  let M_raw := rewriteList t 0 r.toWord
  have hredM : FreeGroup.reduce M_raw = M_raw := rewriteList_reduced (FreeGroup.reduce_toWord r)
  have hcrM : IsCyclicallyReduced (FreeGroup.mk M_raw) := rewriteList_cyclicallyReduced hcr hsum
  have hM_len : M_raw.length < n := by
    rw [rewriteList_length, ← hlen_r]
    obtain ⟨b, hb⟩ := ht
    exact countP_lt_length_of_mem_false hb (by simp)
  have hM_ne : M_raw ≠ [] := by
    obtain ⟨s, hst, b, hb⟩ := hother
    obtain ⟨j, hj⟩ := mem_rewriteList_of_mem hst (k := 0) hb
    intro hnil
    change ((⟨s, hst⟩, j), b) ∈ M_raw at hj
    rw [hnil] at hj; cases hj
  -- Indices appearing in M_raw
  let idxList : List ℤ := M_raw.map (fun p => p.1.2)
  have hidx_ne : idxList ≠ [] := by
    intro hnil; exact hM_ne (List.map_eq_nil_iff.1 hnil)
  obtain ⟨m, M, hm_mem, hM_mem, hbound⟩ := list_int_exists_min_max idxList hidx_ne
  have hm_lt_M : m < M := by
    obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := exists_distinct_indices_of_subcaseB hcr hsum ht hM_ne
    have h1 := hbound p₁.1.2 (List.mem_map_of_mem hp₁)
    have h2 := hbound p₂.1.2 (List.mem_map_of_mem hp₂)
    omega
  -- Restrict to S₀ = { (s, i) : m ≤ i ≤ M }
  let P0 : ({s : S // s ≠ t} × ℤ) → Prop := fun p => m ≤ p.2 ∧ p.2 ≤ M
  have hP0_all : ∀ p ∈ M_raw, P0 p.1 := fun p hp => hbound p.1.2 (List.mem_map_of_mem hp)
  let S0 : Type := {p : {s : S // s ≠ t} × ℤ // P0 p}
  let r0_list : List (S0 × Bool) := liftListToSub M_raw hP0_all
  let r0 : FreeGroup S0 := FreeGroup.mk r0_list
  have hr0_word : r0.toWord = r0_list := by
    dsimp only [r0]
    rw [FreeGroup.toWord_mk, liftListToSub_reduced hP0_all hredM]
  have hr0_len : r0.toWord.length < n := by
    rw [hr0_word, liftListToSub_length]; exact hM_len
  have hr0_cr : IsCyclicallyReduced r0 :=
    liftListToSub_cyclicallyReduced hP0_all hredM hcrM
  -- Pick sM with (sM, M) in r0 and sm with (sm, m) in r0
  obtain ⟨pM, hpM_mem, hpM_eq⟩ := List.mem_map.1 hM_mem
  obtain ⟨pm, hpm_mem, hpm_eq⟩ := List.mem_map.1 hm_mem
  let gM : S0 := ⟨pM.1, hP0_all pM hpM_mem⟩
  let gm : S0 := ⟨pm.1, hP0_all pm hpm_mem⟩
  have hgM_mem : ∃ b : Bool, (gM, b) ∈ r0.toWord :=
    ⟨pM.2, by rw [hr0_word, mem_liftListToSub_iff]; exact hpM_mem⟩
  have hgm_mem : ∃ b : Bool, (gm, b) ∈ r0.toWord :=
    ⟨pm.2, by rw [hr0_word, mem_liftListToSub_iff]; exact hpm_mem⟩
  let H0 := PresentedGroup ({r0} : Set (FreeGroup S0))
  have hinj_M := ih r0.toWord.length hr0_len S0 r0 gM rfl hr0_cr hgM_mem
  have hinj_m := ih r0.toWord.length hr0_len S0 r0 gm rfl hr0_cr hgm_mem
  let A0 : Type := {p : S0 // p.val.2 < M}
  let B0 : Type := {p : S0 // m < p.val.2}
  let incA0 : A0 → {p : S0 // p ≠ gM} := fun p =>
    ⟨p.val, fun heq => by
      have h2 : p.val.val.2 = M := (congrArg (fun q : S0 => q.val.2) heq).trans hpM_eq
      have := p.property; omega⟩
  let incB0 : B0 → {p : S0 // p ≠ gm} := fun p =>
    ⟨p.val, fun heq => by
      have h2 : p.val.val.2 = m := (congrArg (fun q : S0 => q.val.2) heq).trans hpm_eq
      have := p.property; omega⟩
  have hincA0_inj : Function.Injective incA0 := fun _ _ h =>
    Subtype.ext (congrArg (Subtype.val : {p : S0 // p ≠ gM} → S0) h)
  have hincB0_inj : Function.Injective incB0 := fun _ _ h =>
    Subtype.ext (congrArg (Subtype.val : {p : S0 // p ≠ gm} → S0) h)
  let fA : FreeGroup A0 →* H0 :=
    (PresentedGroup.mk {r0}).comp (FreeGroup.map (Subtype.val : A0 → S0))
  let fB : FreeGroup B0 →* H0 :=
    (PresentedGroup.mk {r0}).comp (FreeGroup.map (Subtype.val : B0 → S0))
  have hfA_inj : Function.Injective fA := by
    have hcomp : fA = ((PresentedGroup.mk {r0}).comp (FreeGroup.map Subtype.val)).comp
        (FreeGroup.map incA0) := by
      apply FreeGroup.ext_hom; intro p; simp [fA, incA0]
    rw [hcomp]
    exact hinj_M.comp (freeGroup_map_injective hincA0_inj)
  have hfB_inj : Function.Injective fB := by
    have hcomp : fB = ((PresentedGroup.mk {r0}).comp (FreeGroup.map Subtype.val)).comp
        (FreeGroup.map incB0) := by
      apply FreeGroup.ext_hom; intro p; simp [fB, incB0]
    rw [hcomp]
    exact hinj_m.comp (freeGroup_map_injective hincB0_inj)
  let shift : A0 ≃ B0 :=
    { toFun := fun p =>
        ⟨⟨(p.val.val.1, p.val.val.2 + 1), ⟨by have := p.val.property.1; omega, by have := p.property; omega⟩⟩,
         by dsimp only; have := p.val.property.1; omega⟩
      invFun := fun q =>
        ⟨⟨(q.val.val.1, q.val.val.2 - 1), ⟨by have := q.property; omega, by have := q.val.property.2; omega⟩⟩,
         by dsimp only; have := q.val.property.2; omega⟩
      left_inv := fun p => by apply Subtype.ext; apply Subtype.ext; ext <;> simp
      right_inv := fun q => by apply Subtype.ext; apply Subtype.ext; ext <;> simp }
  let φ : fA.range ≃* fB.range :=
    ((MonoidHom.ofInjective hfA_inj).symm.trans (FreeGroup.freeGroupCongr shift)).trans
      (MonoidHom.ofInjective hfB_inj)
  obtain ⟨Ω, ρ, τ, hρ_inj, hτ_rel⟩ := exists_hnn_embedding fA.range fB.range φ
  have hτ_gen : ∀ p : A0,
      τ * ρ (PresentedGroup.of p.val) * τ⁻¹ = ρ (PresentedGroup.of (shift p).val) := by
    intro p
    have hmemA : PresentedGroup.of p.val ∈ fA.range :=
      ⟨FreeGroup.of p, by simp [fA, PresentedGroup.of]⟩
    have hφ_eq : (φ ⟨PresentedGroup.of p.val, hmemA⟩ : H0) = PresentedGroup.of (shift p).val := by
      have h1 : (MonoidHom.ofInjective hfA_inj).symm ⟨PresentedGroup.of p.val, hmemA⟩ =
          FreeGroup.of p := by
        apply (MonoidHom.ofInjective hfA_inj).injective
        rw [MulEquiv.apply_symm_apply]
        apply Subtype.ext
        change PresentedGroup.of p.val = fA (FreeGroup.of p)
        simp [fA, PresentedGroup.of]
      change (MonoidHom.ofInjective hfB_inj
        (FreeGroup.freeGroupCongr shift
          ((MonoidHom.ofInjective hfA_inj).symm ⟨PresentedGroup.of p.val, hmemA⟩)) : H0) = _
      rw [h1]
      change fB (FreeGroup.freeGroupCongr shift (FreeGroup.of p)) = PresentedGroup.of (shift p).val
      simp [fB, PresentedGroup.of]
    have hrel := hτ_rel ⟨PresentedGroup.of p.val, hmemA⟩
    rwa [hφ_eq] at hrel
  -- Define Ψ : FreeGroup S →* Equiv.Perm Ω
  let toA0_m : {s : S // s ≠ t} → A0 := fun s =>
    ⟨⟨(s, m), ⟨le_refl m, le_of_lt hm_lt_M⟩⟩, hm_lt_M⟩
  let Ψ : FreeGroup S →* Equiv.Perm Ω :=
    FreeGroup.lift (fun s =>
      if hst : s = t then τ
      else τ ^ (-m) * ρ (PresentedGroup.of (toA0_m ⟨s, hst⟩).val) * τ ^ m)
  have hΨ_S0 : ∀ p : S0,
      Ψ (schreierEmbed t (FreeGroup.of p.val)) = ρ (PresentedGroup.of p) := by
    rintro ⟨⟨s, i⟩, ⟨hmi, hiM⟩⟩
    simp only [schreierEmbed, FreeGroup.lift_apply_of, map_mul, map_zpow, Ψ, ↓reduceDIte, s.property]
    obtain ⟨k, hk⟩ : ∃ k : ℕ, i = m + (k : ℤ) := ⟨(i - m).toNat, by omega⟩
    have hstep : ∀ (k : ℕ) (hle : m + (k : ℤ) ≤ M),
        τ ^ (m + (k : ℤ)) * (τ ^ (-m) * ρ (PresentedGroup.of (toA0_m s).val) * τ ^ m) *
          τ ^ (-(m + (k : ℤ))) =
        ρ (PresentedGroup.of ⟨(s, m + (k : ℤ)), ⟨by omega, hle⟩⟩) := by
      intro k
      induction k with
      | zero =>
        intro hle
        simp only [Nat.cast_zero, add_zero]
        have h1 : τ ^ m * (τ ^ (-m) * ρ (PresentedGroup.of (toA0_m s).val) * τ ^ m) * τ ^ (-m) =
            ρ (PresentedGroup.of (toA0_m s).val) := by
          rw [← mul_assoc, ← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul,
            mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
        exact h1
      | succ k ihk =>
        intro hle
        have hprev := ihk (by omega)
        let pA : A0 := ⟨⟨(s, m + (k : ℤ)), ⟨by omega, by omega⟩⟩, by dsimp only; omega⟩
        have hconj := hτ_gen pA
        have hshift_eq : (shift pA).val =
            (⟨(s, m + ((k + 1 : ℕ) : ℤ)), ⟨by omega, hle⟩⟩ : S0) := by
          apply Subtype.ext
          apply Prod.ext
          · rfl
          · change m + (k : ℤ) + 1 = m + ((k + 1 : ℕ) : ℤ)
            push_cast; ring
        rw [hshift_eq] at hconj
        rw [← hconj, ← hprev]
        have hpow1 : τ ^ (m + ((k + 1 : ℕ) : ℤ)) = τ * τ ^ (m + (k : ℤ)) := by
          rw [← zpow_one_add]; congr 1; push_cast; ring
        have hpow2 : τ ^ (-(m + ((k + 1 : ℕ) : ℤ))) = τ ^ (-(m + (k : ℤ))) * τ⁻¹ := by
          rw [← zpow_neg_one, ← zpow_add]; congr 1; push_cast; ring
        rw [hpow1, hpow2]
        group
    subst hk
    exact hstep k hiM
  have hΨ_eq_ρ : (Ψ.comp ((schreierEmbed t).comp (FreeGroup.map (Subtype.val : S0 → _)))) =
      ρ.comp (PresentedGroup.mk {r0}) := by
    apply FreeGroup.ext_hom; intro p; simpa [PresentedGroup.of] using hΨ_S0 p
  have hΨ_r : Ψ r = 1 := by
    have hr_eq : r = schreierEmbed t (FreeGroup.map Subtype.val r0) := by
      rw [map_mk_liftListToSub M_raw hP0_all]
      exact (schreierEmbed_rewriteList_zero hsum).symm
    rw [hr_eq]
    have h1 := DFunLike.congr_fun hΨ_eq_ρ r0
    simp only [MonoidHom.comp_apply] at h1
    rw [h1, PresentedGroup.one_of_mem (Set.mem_singleton r0), map_one]
  let Ψ_bar : PresentedGroup ({r} : Set (FreeGroup S)) →* Equiv.Perm Ω :=
    PresentedGroup.toGroup (f := fun s => Ψ (FreeGroup.of s)) (fun w hw => by
      rw [Set.mem_singleton_iff] at hw; subst hw
      have hlift : FreeGroup.lift (fun s => Ψ (FreeGroup.of s)) = Ψ := by
        apply FreeGroup.ext_hom; intro s; simp
      rw [hlift]; exact hΨ_r)
  have hΨ_comp : Ψ_bar.comp ((PresentedGroup.mk {r}).comp
        (FreeGroup.map (Subtype.val : {s : S // s ≠ t} → S))) =
      ((MulAut.conj (τ ^ (-m))).toMonoidHom.comp (ρ.comp (fA.comp (FreeGroup.map toA0_m)))) := by
    apply FreeGroup.ext_hom
    intro s
    rcases s with ⟨sv, hsv⟩
    simp only [MonoidHom.comp_apply, FreeGroup.map.of, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    change Ψ_bar (PresentedGroup.of sv) =
      τ ^ (-m) * ρ (fA (FreeGroup.of (toA0_m ⟨sv, hsv⟩))) * (τ ^ (-m))⁻¹
    have hinv : (τ ^ (-m))⁻¹ = τ ^ m := by group
    rw [hinv, PresentedGroup.toGroup.of]
    dsimp only [Ψ, fA, MonoidHom.comp_apply, PresentedGroup.of]
    rw [FreeGroup.lift_apply_of, dite_eq_right hsv, FreeGroup.map.of]
  have htoA0_inj : Function.Injective toA0_m := fun s₁ s₂ h => by
    have := congrArg (fun p : A0 => p.val.val.1) h
    exact this
  have hcomp_inj : Function.Injective
      (Ψ_bar.comp ((PresentedGroup.mk {r}).comp
        (FreeGroup.map (Subtype.val : {s : S // s ≠ t} → S)))) := by
    rw [hΨ_comp]
    exact (MulAut.conj (τ ^ (-m))).injective.comp
      (hρ_inj.comp (hfA_inj.comp (freeGroup_map_injective htoA0_inj)))
  exact Function.Injective.of_comp (f := Ψ_bar) hcomp_inj

private abbrev SubstitutionAlphabet {S : Type} (t b : S) :=
  {s : S // s ≠ b ∧ s ≠ t} ⊕ Bool

private def substituteNonzeroExponents {S : Type} [DecidableEq S] (t b : S) (α β : ℤ) :
    FreeGroup S →* FreeGroup (SubstitutionAlphabet t b) :=
  let gx : SubstitutionAlphabet t b := Sum.inr false
  let gy : SubstitutionAlphabet t b := Sum.inr true
  FreeGroup.lift (fun s =>
      if hsb : s = b then FreeGroup.of gx ^ β
      else if hst : s = t then FreeGroup.of gy * FreeGroup.of gx ^ (-α)
      else FreeGroup.of (Sum.inl ⟨s, hsb, hst⟩))

private lemma reduced_expanded_substitution {S : Type} [DecidableEq S] {t b : S}
    (hbt : b ≠ t) (β : ℤ)
    (mapLetter : S × Bool → List (SubstitutionAlphabet t b × Bool))
    (hmapLetter_nonempty : ∀ p, mapLetter p ≠ [])
    (hmapLetter_all_eq : ∀ p, ∀ q ∈ mapLetter p,
      q = if hsb : p.1 = b then (Sum.inr false, decide (0 ≤ if p.2 = true then β else -β))
          else if hst : p.1 = t then (Sum.inr true, p.2)
          else (Sum.inl ⟨p.1, hsb, hst⟩, p.2)) :
    ∀ L : List (S × Bool), FreeGroup.reduce L = L →
      FreeGroup.reduce (L.flatMap mapLetter) = L.flatMap mapLetter := by
  intro L hred
  -- First show two distinct adjacent elements in flatMap cannot be inverse pairs
  have hno : ∀ L' : List (S × Bool), FreeGroup.reduce L' = L' →
      ∀ A B y c, L'.flatMap mapLetter ≠ A ++ (y, c) :: (y, !c) :: B := by
    intro L'
    induction L' with
    | nil => intro _ A B y c h; cases A <;> simp at h
    | cons hd rest ihL =>
      intro hred' A B y c heq
      rw [List.flatMap_cons] at heq
      -- Either the pair is inside mapLetter hd, straddles the boundary, or is in rest.flatMap
      by_cases hlenA : A.length + 1 < (mapLetter hd).length
      · -- Both elements are inside mapLetter hd!
        have h1 : (mapLetter hd)[A.length]'(by omega) = (y, c) := by
          have h := congrArg (fun l => l[A.length]?) heq
          simp only [List.getElem?_append_left (by omega : A.length < (mapLetter hd).length),
            List.getElem?_append_right (le_refl A.length), Nat.sub_self,
            List.getElem?_cons_zero] at h
          rw [List.getElem?_eq_getElem (by omega)] at h
          exact Option.some.inj h
        have h2 : (mapLetter hd)[A.length + 1]'hlenA = (y, !c) := by
          have h := congrArg (fun l => l[A.length + 1]?) heq
          simp only [List.getElem?_append_left hlenA,
            List.getElem?_append_right (by omega : A.length ≤ A.length + 1),
            Nat.add_sub_cancel_left, List.getElem?_cons_succ, List.getElem?_cons_zero] at h
          rw [List.getElem?_eq_getElem hlenA] at h
          exact Option.some.inj h
        have eq1 := hmapLetter_all_eq hd _ (h1 ▸ List.getElem_mem (by omega))
        have eq2 := hmapLetter_all_eq hd _ (h2 ▸ List.getElem_mem hlenA)
        have hcontra : (y, c) = (y, !c) := eq1.trans eq2.symm
        have : c = !c := congrArg Prod.snd hcontra
        cases c <;> simp at this
      · by_cases hlenA2 : A.length + 1 = (mapLetter hd).length
        · -- Pair straddles mapLetter hd and rest.flatMap mapLetter!
          cases rest with
          | nil =>
            have hlen := congrArg List.length heq
            simp at hlen; omega
          | cons hd2 rest2 =>
            rw [List.flatMap_cons] at heq
            have h1 : (mapLetter hd)[A.length]'(by omega) = (y, c) := by
              have h := congrArg (fun l => l[A.length]?) heq
              simp only [List.getElem?_append_left (by omega : A.length < (mapLetter hd).length),
                List.getElem?_append_right (le_refl A.length), Nat.sub_self,
                List.getElem?_cons_zero] at h
              rw [List.getElem?_eq_getElem (by omega)] at h
              exact Option.some.inj h
            have hpos := List.length_pos_of_ne_nil (hmapLetter_nonempty hd2)
            have h2 : (mapLetter hd2)[0]'hpos = (y, !c) := by
              have h := congrArg (fun l => l[(mapLetter hd).length]?) heq
              rw [List.getElem?_append_right (le_refl _), Nat.sub_self,
                List.getElem?_append_left (List.length_pos_of_ne_nil (hmapLetter_nonempty hd2)),
                ← hlenA2, List.getElem?_append_right (by omega : A.length ≤ A.length + 1),
                Nat.add_sub_cancel_left] at h
              simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at h
              rw [List.getElem?_eq_getElem hpos] at h
              exact Option.some.inj h
            have eq1 := hmapLetter_all_eq hd _ (h1 ▸ List.getElem_mem (by omega))
            have eq2 := hmapLetter_all_eq hd2 _ (h2 ▸ List.getElem_mem _)
            -- Compare the generators and signs of hd and hd2!
            rcases hd with ⟨s₁, e₁⟩
            rcases hd2 with ⟨s₂, e₂⟩
            have hne_adj : ¬(s₁ = s₂ ∧ e₁ = !e₂) := by
              rintro ⟨rfl, rfl⟩
              have hred'' : FreeGroup.reduce ((s₁, !e₂) :: (s₁, !(!e₂)) :: rest2) =
                  (s₁, !e₂) :: (s₁, !(!e₂)) :: rest2 := by
                rw [Bool.not_not]; exact hred'
              exact FreeGroup.reduce.not (L₂ := []) (L₃ := rest2) hred''
            by_cases h1b : s₁ = b <;> by_cases h2b : s₂ = b
            · simp only [h1b, h2b, ↓reduceDIte] at eq1 eq2
              have hs1 := congrArg Prod.snd eq1
              have hs2 := congrArg Prod.snd eq2
              simp only at hs1 hs2
              have he12 : e₁ = !e₂ := by
                cases e₁ <;> cases e₂
                · exfalso
                  have hcc : c = !c := hs1.trans hs2.symm
                  cases c <;> cases hcc
                · rfl
                · rfl
                · exfalso
                  have hcc : c = !c := hs1.trans hs2.symm
                  cases c <;> cases hcc
              exact hne_adj ⟨h1b.trans h2b.symm, he12⟩
            · by_cases h2t : s₂ = t
              · simp only [h1b, h2t, hbt.symm, ↓reduceDIte] at eq1 eq2
                have h1 := congrArg Prod.fst eq1
                have h2 := congrArg Prod.fst eq2
                simp only at h1 h2
                have := h1.symm.trans h2
                simp at this
              · simp only [h1b, h2b, h2t, ↓reduceDIte] at eq1 eq2
                have h1 := congrArg Prod.fst eq1
                have h2 := congrArg Prod.fst eq2
                simp only at h1 h2
                have := h1.symm.trans h2
                simp at this
            · by_cases h1t : s₁ = t
              · simp only [h1t, h2b, hbt.symm, ↓reduceDIte] at eq1 eq2
                have h1 := congrArg Prod.fst eq1
                have h2 := congrArg Prod.fst eq2
                simp only at h1 h2
                have := h1.symm.trans h2
                simp at this
              · simp only [h1b, h1t, h2b, ↓reduceDIte] at eq1 eq2
                have h1 := congrArg Prod.fst eq1
                have h2 := congrArg Prod.fst eq2
                simp only at h1 h2
                have := h1.symm.trans h2
                simp at this
            · by_cases h1t : s₁ = t <;> by_cases h2t : s₂ = t
              · simp only [h1t, h2t, hbt.symm, ↓reduceDIte] at eq1 eq2
                have hs1 := congrArg Prod.snd eq1
                have hs2 := congrArg Prod.snd eq2
                simp only at hs1 hs2
                exact hne_adj ⟨h1t.trans h2t.symm, by rw [← hs1, ← hs2, Bool.not_not]⟩
              · simp only [h1t, h2b, h2t, hbt.symm, ↓reduceDIte] at eq1 eq2
                have h1 := congrArg Prod.fst eq1
                have h2 := congrArg Prod.fst eq2
                simp only at h1 h2
                have := h1.symm.trans h2
                simp at this
              · simp only [h1b, h1t, h2t, hbt.symm, ↓reduceDIte] at eq1 eq2
                have h1 := congrArg Prod.fst eq1
                have h2 := congrArg Prod.fst eq2
                simp only at h1 h2
                have := h1.symm.trans h2
                simp at this
              · simp only [h1b, h1t, h2b, h2t, ↓reduceDIte] at eq1 eq2
                have h1 := congrArg Prod.fst eq1
                have h2 := congrArg Prod.fst eq2
                simp only at h1 h2
                have hf := h1.symm.trans h2
                have hs1 := congrArg Prod.snd eq1
                have hs2 := congrArg Prod.snd eq2
                injection hf with hf'
                injection hf' with hf''
                simp only at hs1 hs2
                exact hne_adj ⟨hf'', by rw [← hs1, ← hs2, Bool.not_not]⟩
        · -- Both elements are in rest.flatMap mapLetter!
          have hge : (mapLetter hd).length ≤ A.length := by omega
          have hdrop := congrArg (List.drop (mapLetter hd).length) heq
          rw [List.drop_append_of_le_length (le_refl _), List.drop_length, List.nil_append,
            List.drop_append_of_le_length hge] at hdrop
          have hred_rest : FreeGroup.reduce rest = rest := by
            apply reduced_sublist_mid (A := [hd]) (B := rest) (C := [])
            rw [List.singleton_append, List.append_nil]
            exact hred'
          exact ihL hred_rest (A.drop (mapLetter hd).length) B y c hdrop
  exact reduce_eq_self_of_no_adj _ (hno L hred)

private lemma substituteNonzeroExponents_injective {S : Type} [DecidableEq S]
    (t b : S) (hbt : b ≠ t) (α β : ℤ) (hβ : β ≠ 0) :
    Function.Injective (substituteNonzeroExponents t b α β) := by
  let SStar := SubstitutionAlphabet t b
  let gx : SStar := Sum.inr false
  let gy : SStar := Sum.inr true
  let ι : FreeGroup S →* FreeGroup SStar :=
    FreeGroup.lift fun s ↦
      if hsb : s = b then FreeGroup.of gx ^ β
      else if hst : s = t then FreeGroup.of gy * FreeGroup.of gx ^ (-α)
      else FreeGroup.of (Sum.inl ⟨s, hsb, hst⟩)
  -- Nielsen automorphism ν : y ↦ y * x^α, so ν ∘ ι sends b ↦ x^β, t ↦ y, s ↦ s
  let ν : FreeGroup SStar →* FreeGroup SStar :=
    FreeGroup.lift (fun p =>
      match p with
      | Sum.inl s => FreeGroup.of (Sum.inl s)
      | Sum.inr false => FreeGroup.of gx
      | Sum.inr true => FreeGroup.of gy * FreeGroup.of gx ^ α)
  -- Prove ν ∘ ι is injective by expanding reduced words
  let expandZpow : SStar → ℤ → List (SStar × Bool) := fun g k =>
    if 0 ≤ k then List.replicate k.toNat (g, true) else List.replicate (-k).toNat (g, false)
  have hexpand_mk : ∀ (g : SStar) (k : ℤ), FreeGroup.mk (expandZpow g k) = FreeGroup.of g ^ k := by
    intro g k
    unfold expandZpow
    split_ifs with hk
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m : ℤ) := ⟨k.toNat, by omega⟩
      clear hk
      simp only [Int.toNat_natCast, zpow_natCast]
      induction m with
      | zero => rfl
      | succ m ihm =>
        rw [List.replicate_succ, pow_succ']
        change FreeGroup.mk ([(g, true)] ++ List.replicate m (g, true)) =
          FreeGroup.of g * FreeGroup.of g ^ m
        rw [← FreeGroup.mul_mk, ihm]; rfl
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, -k = (m : ℤ) := ⟨(-k).toNat, by omega⟩
      have hk_eq : k = -(m : ℤ) := by omega
      rw [hk_eq, neg_neg, Int.toNat_natCast, zpow_neg, zpow_natCast]
      clear hk hm hk_eq
      induction m with
      | zero => simp; rfl
      | succ m ihm =>
        rw [List.replicate_succ, pow_succ, mul_inv_rev]
        change FreeGroup.mk ([(g, false)] ++ List.replicate m (g, false)) =
          (FreeGroup.of g)⁻¹ * (FreeGroup.of g ^ m)⁻¹
        rw [← FreeGroup.mul_mk, ihm]; rfl
  let mapLetter : S × Bool → List (SStar × Bool) := fun ⟨s, e⟩ =>
    if hsb : s = b then expandZpow gx (if e then β else -β)
    else if hst : s = t then [(gy, e)]
    else [(Sum.inl ⟨s, hsb, hst⟩, e)]
  have hmapLetter_mk : ∀ p : S × Bool,
      FreeGroup.mk (mapLetter p) = ν (ι (FreeGroup.mk [p])) := by
    rintro ⟨s, e⟩
    have hmk_p : FreeGroup.mk [(s, e)] = if e then FreeGroup.of s else (FreeGroup.of s)⁻¹ := by
      cases e <;> rfl
    rw [hmk_p]
    simp only [mapLetter]
    by_cases hsb : s = b
    · simp only [hsb, ↓reduceDIte]
      rw [hexpand_mk]
      cases e <;> simp [ι, ν, gx, map_zpow, zpow_neg]
    · by_cases hst : s = t
      · simp only [hst, hbt.symm, ↓reduceDIte]
        cases e
        · simp only [Bool.false_eq_true, ↓reduceIte, map_inv, ι, FreeGroup.lift_apply_of,
            hbt.symm, ↓reduceDIte, map_mul, map_zpow, ν, gx, gy]
          change (FreeGroup.of (Sum.inr true))⁻¹ =
            (FreeGroup.of (Sum.inr true) * FreeGroup.of (Sum.inr false) ^ α *
              FreeGroup.of (Sum.inr false) ^ (-α))⁻¹
          group
        · simp only [↓reduceIte, ι, FreeGroup.lift_apply_of,
            hbt.symm, ↓reduceDIte, map_mul, map_zpow, ν, gx, gy]
          change FreeGroup.of (Sum.inr true) =
            FreeGroup.of (Sum.inr true) * FreeGroup.of (Sum.inr false) ^ α *
              FreeGroup.of (Sum.inr false) ^ (-α)
          group
      · simp only [hsb, hst, ↓reduceDIte]
        cases e <;> simp [ι, ν, hsb, hst] <;> rfl
  have hflat_mk : ∀ L : List (S × Bool),
      FreeGroup.mk (L.flatMap mapLetter) = ν (ι (FreeGroup.mk L)) := by
    intro L
    induction L with
    | nil => simp; rfl
    | cons hd rest ih =>
      rw [List.flatMap_cons, ← FreeGroup.mul_mk, hmapLetter_mk, ih, ← map_mul, ← map_mul]
      congr 2
  -- Check that L reduced implies L.flatMap mapLetter is reduced!
  have hmapLetter_nonempty : ∀ p : S × Bool, mapLetter p ≠ [] := by
    rintro ⟨s, e⟩
    simp only [mapLetter]
    by_cases hsb : s = b
    · simp only [hsb, ↓reduceDIte, expandZpow]
      cases e <;> split_ifs <;> simp <;> omega
    · by_cases hst : s = t
      · simp [hst, hbt.symm]
      · simp [hsb, hst]
  have hmapLetter_all_eq : ∀ (p : S × Bool) (q : SStar × Bool),
      q ∈ mapLetter p →
      q = (if hsb : p.1 = b then (gx, decide (0 ≤ (if p.2 then β else -β)))
           else if hst : p.1 = t then (gy, p.2)
           else (Sum.inl ⟨p.1, hsb, hst⟩, p.2)) := by
    rintro ⟨s, e⟩ q hq
    simp only [mapLetter] at hq
    by_cases hsb : s = b
    · simp only [hsb, ↓reduceDIte, expandZpow] at hq ⊢
      by_cases hpos : 0 ≤ (if e then β else -β)
      · simp only [hpos, ↓reduceIte, List.mem_replicate] at hq
        rw [hq.2]; exact congrArg (Prod.mk gx) (decide_eq_true hpos).symm
      · simp only [hpos, ↓reduceIte, List.mem_replicate] at hq
        rw [hq.2]; exact congrArg (Prod.mk gx) (decide_eq_false hpos).symm
    · by_cases hst : s = t
      · simp only [hst, hbt.symm, ↓reduceDIte, List.mem_singleton] at hq ⊢
        exact hq
      · simp only [hsb, hst, ↓reduceDIte, List.mem_singleton] at hq ⊢
        exact hq
  have hflat_reduced :=
    reduced_expanded_substitution hbt β mapLetter hmapLetter_nonempty hmapLetter_all_eq
  change Function.Injective ι
  apply Function.Injective.of_comp (f := ν)
  change Function.Injective (ν.comp ι)
  rw [injective_iff_map_eq_one]
  intro w hw
  simp only [MonoidHom.comp_apply] at hw
  have h1 : (ν (ι w)).toWord = w.toWord.flatMap mapLetter := by
    conv_lhs => rw [← FreeGroup.mk_toWord (x := w)]
    rw [← hflat_mk, FreeGroup.toWord_mk, hflat_reduced w.toWord (FreeGroup.reduce_toWord w)]
  rw [hw, FreeGroup.toWord_one] at h1
  cases htw : w.toWord with
  | nil => exact FreeGroup.toWord_eq_nil_iff.1 htw
  | cons hd rest =>
    rw [htw, List.flatMap_cons] at h1
    have hne := hmapLetter_nonempty hd
    have : mapLetter hd = [] := (List.append_eq_nil_iff.1 h1.symm).1
    exact absurd this hne

private lemma substituteNonzeroExponents_count {S : Type} [DecidableEq S]
    (t b : S) (hbt : b ≠ t) (α β : ℤ) (r : FreeGroup S) :
    (substituteNonzeroExponents t b α β r).toWord.countP (fun p ↦ decide (p.1 ≠ Sum.inr false)) ≤
      r.toWord.countP (fun p ↦ decide (p.1 ≠ b)) := by
  let SStar := SubstitutionAlphabet t b
  let gx : SStar := Sum.inr false
  let gy : SStar := Sum.inr true
  have hyx : gy ≠ gx := by intro h; unfold gx gy at h; cases h
  let ι : FreeGroup S →* FreeGroup SStar :=
    FreeGroup.lift fun s ↦
      if hsb : s = b then FreeGroup.of gx ^ β
      else if hst : s = t then FreeGroup.of gy * FreeGroup.of gx ^ (-α)
      else FreeGroup.of (Sum.inl ⟨s, hsb, hst⟩)
  change (ι r).toWord.countP (fun p ↦ decide (p.1 ≠ gx)) ≤ _
  let expandZpow : SStar → ℤ → List (SStar × Bool) := fun g k =>
    if 0 ≤ k then List.replicate k.toNat (g, true) else List.replicate (-k).toNat (g, false)
  have hexpand_mk : ∀ (g : SStar) (k : ℤ), FreeGroup.mk (expandZpow g k) = FreeGroup.of g ^ k := by
    intro g k
    unfold expandZpow
    split_ifs with hk
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m : ℤ) := ⟨k.toNat, by omega⟩
      clear hk
      simp only [Int.toNat_natCast, zpow_natCast]
      induction m with
      | zero => rfl
      | succ m ihm =>
        rw [List.replicate_succ, pow_succ']
        change FreeGroup.mk ([(g, true)] ++ List.replicate m (g, true)) =
          FreeGroup.of g * FreeGroup.of g ^ m
        rw [← FreeGroup.mul_mk, ihm]; rfl
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, -k = (m : ℤ) := ⟨(-k).toNat, by omega⟩
      have hk_eq : k = -(m : ℤ) := by omega
      rw [hk_eq, neg_neg, Int.toNat_natCast, zpow_neg, zpow_natCast]
      clear hk hm hk_eq
      induction m with
      | zero => simp; rfl
      | succ m ihm =>
        rw [List.replicate_succ, pow_succ, mul_inv_rev]
        change FreeGroup.mk ([(g, false)] ++ List.replicate m (g, false)) =
          (FreeGroup.of g)⁻¹ * (FreeGroup.of g ^ m)⁻¹
        rw [← FreeGroup.mul_mk, ihm]; rfl
  let expandι : S × Bool → List (SStar × Bool) := fun ⟨s, e⟩ =>
    if hsb : s = b then expandZpow gx (if e then β else -β)
    else if hst : s = t then
      if e then (gy, true) :: expandZpow gx (-α)
      else expandZpow gx α ++ [(gy, false)]
    else [(Sum.inl ⟨s, hsb, hst⟩, e)]
  have hexpandι_mk : ∀ L : List (S × Bool),
      FreeGroup.mk (L.flatMap expandι) = ι (FreeGroup.mk L) := by
    intro L
    induction L with
    | nil => simp; rfl
    | cons hd rest ih =>
      rcases hd with ⟨s, e⟩
      rw [List.flatMap_cons, ← FreeGroup.mul_mk, ih]
      have hmk_hd : FreeGroup.mk ((s, e) :: rest) =
          (if e then FreeGroup.of s else (FreeGroup.of s)⁻¹) * FreeGroup.mk rest := by
        cases e
        · change FreeGroup.mk ([(s, false)] ++ rest) = (FreeGroup.of s)⁻¹ * FreeGroup.mk rest
          rw [← FreeGroup.mul_mk]; rfl
        · change FreeGroup.mk ([(s, true)] ++ rest) = FreeGroup.of s * FreeGroup.mk rest
          rw [← FreeGroup.mul_mk]; rfl
      rw [hmk_hd, map_mul]
      congr 1
      simp only [expandι]
      by_cases hsb : s = b
      · subst hsb; simp only [↓reduceDIte]; rw [hexpand_mk]
        cases e <;> simp [ι, zpow_neg]
      · by_cases hst : s = t
        · subst hst; simp only [hsb, ↓reduceDIte]
          cases e
          · simp only [Bool.false_eq_true, ↓reduceIte, ← FreeGroup.mul_mk, hexpand_mk,
              map_inv, ι, FreeGroup.lift_apply_of, hsb, ↓reduceDIte, mul_inv_rev, zpow_neg, inv_inv]
            rfl
          · simp only [↓reduceIte]
            change FreeGroup.mk ([(gy, true)] ++ expandZpow gx (-α)) = _
            rw [← FreeGroup.mul_mk, hexpand_mk]
            simp [ι, hsb]; rfl
        · simp only [hsb, hst, ↓reduceDIte]
          cases e <;> simp [ι, hsb, hst] <;> rfl
  have hexpandZpow_no_nonX : ∀ k : ℤ,
      (expandZpow gx k).countP (fun p => decide (p.1 ≠ gx)) = 0 := by
    intro k
    unfold expandZpow
    split_ifs <;> simp
  have hr_eq : ι r = FreeGroup.mk (r.toWord.flatMap expandι) := by
    rw [hexpandι_mk, FreeGroup.mk_toWord]
  rw [hr_eq]
  refine (countP_toWord_mk_le _ _).trans ?_
  have hstep : ∀ L : List (S × Bool),
      (L.flatMap expandι).countP (fun p => decide (p.1 ≠ gx)) ≤
      L.countP (fun p => decide (p.1 ≠ b)) := by
    intro L
    induction L with
    | nil => simp
    | cons hd rest ihL =>
      rcases hd with ⟨s, e⟩
      rw [List.flatMap_cons, List.countP_append, List.countP_cons]
      dsimp only
      have h1 : (expandι (s, e)).countP (fun p => decide (p.1 ≠ gx)) ≤
          if decide (s ≠ b) then 1 else 0 := by
        simp only [expandι]
        by_cases hsb : s = b
        · simp only [hsb, ↓reduceDIte, hexpandZpow_no_nonX]; omega
        · by_cases hst : s = t
          · simp only [hst, hbt.symm, ↓reduceDIte]
            cases e
            · simp only [Bool.false_eq_true, ↓reduceIte, List.countP_append,
                hexpandZpow_no_nonX, List.countP_cons, List.countP_nil]
              simp [hyx, hbt.symm]
            · simp only [↓reduceIte, List.countP_cons, hexpandZpow_no_nonX]
              simp [hyx, hbt.symm]
          · simp only [hsb, hst, ↓reduceDIte, List.countP_cons, List.countP_nil, gx]
            simp [hsb]
      calc (expandι (s, e)).countP (fun p => decide (p.1 ≠ gx)) +
            (rest.flatMap expandι).countP (fun p => decide (p.1 ≠ gx))
          ≤ (if decide (s ≠ b) then 1 else 0) + rest.countP (fun p => decide (p.1 ≠ b)) :=
            Nat.add_le_add h1 ihL
        _ = _ := by
            by_cases hsb : s = b <;> simp [hsb]; omega
  exact hstep r.toWord

/-- Subcase C: `β = exp_t(r) ≠ 0`, `b ≠ t` appears in `r`, `α = exp_b(r) ≠ 0`. -/
lemma freiheitssatz_subcase_C {n : ℕ}
    (ih : ∀ m < n, FreiheitssatzAt m)
    {S : Type} [DecidableEq S] (r : FreeGroup S) (t b : S)
    (hbt : b ≠ t)
    (hlen_r : r.toWord.length = n)
    (hb_mem : ∃ e : Bool, (b, e) ∈ r.toWord)
    (hα : expSumInt b r ≠ 0)
    (hβ : expSumInt t r ≠ 0) :
    Function.Injective
      ((PresentedGroup.mk ({r} : Set (FreeGroup S))).comp
        (FreeGroup.map (Subtype.val : {s : S // s ≠ t} → S))) := by
  set α : ℤ := expSumInt b r
  set β : ℤ := expSumInt t r
  let SStar := SubstitutionAlphabet t b
  let gx : SStar := Sum.inr false
  let gy : SStar := Sum.inr true
  have hxy : gx ≠ gy := by intro hc; unfold gx gy at hc; cases hc
  have hyx : gy ≠ gx := hxy.symm
  let ι : FreeGroup S →* FreeGroup SStar :=
    FreeGroup.lift fun s ↦
      if hsb : s = b then FreeGroup.of gx ^ β
      else if hst : s = t then FreeGroup.of gy * FreeGroup.of gx ^ (-α)
      else FreeGroup.of (Sum.inl ⟨s, hsb, hst⟩)
  have hι_inj := substituteNonzeroExponents_injective t b hbt α β hβ
  -- Compute expSumInt gx (ι r) = 0 and expSumInt gy (ι r) = β ≠ 0
  have hexp_x_ι : expSumInt gx (ι r) = 0 := by
    have hhom : (expSum gx).comp ι = FreeGroup.lift (fun s =>
        Multiplicative.ofAdd (if s = b then β else if s = t then -α else 0)) := by
      apply FreeGroup.ext_hom
      intro s
      simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of, ι]
      by_cases hsb : s = b
      · simp [hsb, expSum, gx, map_zpow, ← ofAdd_zsmul]
      · by_cases hst : s = t
        · simp [hst, hbt.symm, expSum, hyx, map_mul, map_zpow, ← ofAdd_zsmul, ofAdd_zero]
        · simp [hsb, hst, expSum, gx]
    have hval : ∀ w : FreeGroup S,
        expSumInt gx (ι w) = β * expSumInt b w - α * expSumInt t w := by
      intro w
      have hhom2 : (expSum gx).comp ι =
          { toFun := fun u => Multiplicative.ofAdd (β * expSumInt b u - α * expSumInt t u)
            map_one' := by simp [expSumInt_one]
            map_mul' := fun u v => by
              simp only [expSumInt_mul, ← ofAdd_add]
              congr 1; ring } := by
        apply FreeGroup.ext_hom
        intro s
        rw [hhom]
        simp only [FreeGroup.lift_apply_of, MonoidHom.coe_mk, OneHom.coe_mk, expSumInt_of]
        by_cases hsb : s = b
        · subst hsb; simp [hbt]
        · by_cases hst : s = t
          · subst hst; simp [hsb]
          · simp [hsb, hst]
      have h := DFunLike.congr_fun hhom2 w
      change Multiplicative.toAdd (((expSum gx).comp ι) w) = _
      rw [h]; rfl
    rw [hval r]; ring
  have hexp_y_ι : expSumInt gy (ι r) = β := by
    have hhom : (expSum gy).comp ι = expSum t := by
      apply FreeGroup.ext_hom
      intro s
      simp only [MonoidHom.comp_apply, ι, FreeGroup.lift_apply_of]
      by_cases hsb : s = b
      · subst hsb
        simp [hbt, expSum, hxy, map_zpow, ofAdd_zero]
      · by_cases hst : s = t
        · subst hst
          simp [hsb, expSum, hxy, map_mul, map_zpow, ofAdd_zero]
        · simp [hsb, hst, expSum, gy]
    change Multiplicative.toAdd (((expSum gy).comp ι) r) = β
    rw [hhom]; rfl
  have hcount_ι : (ι r).toWord.countP (fun p ↦ decide (p.1 ≠ gx)) ≤
      r.toWord.countP (fun p ↦ decide (p.1 ≠ b)) :=
    substituteNonzeroExponents_count t b hbt α β r
  -- Cyclically reduce ι r to r*
  obtain ⟨gStar, rStar, hrStar_eq, hrStar_cr, hrStar_cnt⟩ := exists_cyclicallyReduced_conj (ι r)
  have hexp_x_star : expSumInt gx rStar = 0 := by
    rw [hrStar_eq, expSumInt_conj, hexp_x_ι]
  have hexp_y_star : expSumInt gy rStar = β := by
    rw [hrStar_eq, expSumInt_conj, hexp_y_ι]
  have hy_mem : ∃ e : Bool, (gy, e) ∈ rStar.toWord :=
    exists_mem_of_expSumInt_ne_zero (by rw [hexp_y_star]; exact hβ)
  have hlen_star : (rewriteList gx 0 rStar.toWord).length < n := by
    rw [rewriteList_length]
    have h1 := hrStar_cnt (fun p => decide (p.1 ≠ gx))
    have h2 : r.toWord.countP (fun p => decide (p.1 ≠ b)) < r.toWord.length := by
      obtain ⟨e, he⟩ := hb_mem
      exact countP_lt_length_of_mem_false he (by simp)
    omega
  -- Apply shared HNN step to (SStar, rStar, gy, gx)!
  have hinj_star := freiheitssatz_expSum_zero_other ih rStar gy gx
    (by intro hc; unfold gx gy at hc; cases hc)
    hrStar_cr hy_mem hexp_x_star hlen_star
  -- Map PresentedGroup {r} →* PresentedGroup {rStar} via ι
  have hι_kill : PresentedGroup.mk ({rStar} : Set (FreeGroup SStar)) (ι r) = 1 := by
    have h1 : PresentedGroup.mk ({rStar} : Set (FreeGroup SStar)) (gStar * ι r * gStar⁻¹) = 1 := by
      rw [← hrStar_eq]
      exact PresentedGroup.one_of_mem (Set.mem_singleton rStar)
    rw [map_mul, map_mul, map_inv] at h1
    have h2 : PresentedGroup.mk {rStar} gStar * PresentedGroup.mk {rStar} (ι r) =
        PresentedGroup.mk {rStar} gStar := by
      calc PresentedGroup.mk {rStar} gStar * PresentedGroup.mk {rStar} (ι r)
          = (PresentedGroup.mk {rStar} gStar * PresentedGroup.mk {rStar} (ι r) *
              (PresentedGroup.mk {rStar} gStar)⁻¹) * PresentedGroup.mk {rStar} gStar := by group
        _ = 1 * PresentedGroup.mk {rStar} gStar := by rw [h1]
        _ = PresentedGroup.mk {rStar} gStar := one_mul _
    exact mul_left_cancel (h2.trans (mul_one _).symm)
  let ι_bar : PresentedGroup ({r} : Set (FreeGroup S)) →*
      PresentedGroup ({rStar} : Set (FreeGroup SStar)) :=
    PresentedGroup.toGroup (f := fun s => PresentedGroup.mk {rStar} (ι (FreeGroup.of s)))
      (fun w hw => by
        rw [Set.mem_singleton_iff] at hw; subst hw
        have hlift : FreeGroup.lift (fun s => PresentedGroup.mk {rStar} (ι (FreeGroup.of s))) =
            (PresentedGroup.mk {rStar}).comp ι := by
          apply FreeGroup.ext_hom; intro s; simp
        rw [hlift]; exact hι_kill)
  -- Factor ι|_{F(S \ {t})} through F(SStar \ {gy})
  let ι_sub : FreeGroup {s : S // s ≠ t} →* FreeGroup {p : SStar // p ≠ gy} :=
    FreeGroup.lift (fun s =>
      if hsb : s.val = b then FreeGroup.of ⟨gx, by intro hc; unfold gx gy at hc; cases hc⟩ ^ β
      else FreeGroup.of ⟨Sum.inl ⟨s.val, hsb, s.property⟩, by intro hc; unfold gy at hc; cases hc⟩)
  have hι_factor : (FreeGroup.map (Subtype.val : {p : SStar // p ≠ gy} → SStar)).comp ι_sub =
      ι.comp (FreeGroup.map (Subtype.val : {s : S // s ≠ t} → S)) := by
    apply FreeGroup.ext_hom
    intro s
    simp only [MonoidHom.comp_apply, FreeGroup.map.of, ι_sub, ι, FreeGroup.lift_apply_of]
    by_cases hsb : s.val = b
    · simp [hsb, map_zpow]
    · simp [hsb, s.property]
  have hι_sub_inj : Function.Injective ι_sub := by
    let inclusion := FreeGroup.map (Subtype.val : {p : SStar // p ≠ gy} → SStar)
    apply Function.Injective.of_comp (f := inclusion)
    change Function.Injective ((FreeGroup.map Subtype.val).comp ι_sub)
    rw [hι_factor]
    exact hι_inj.comp (freeGroup_map_injective Subtype.val_injective)
  have hbar_comp : ι_bar.comp ((PresentedGroup.mk {r}).comp
        (FreeGroup.map (Subtype.val : {s : S // s ≠ t} → S))) =
      ((PresentedGroup.mk {rStar}).comp
        (FreeGroup.map (Subtype.val : {p : SStar // p ≠ gy} → SStar))).comp ι_sub := by
    apply FreeGroup.ext_hom
    intro s
    simp only [MonoidHom.comp_apply, FreeGroup.map.of]
    change ι_bar (PresentedGroup.of s.val) =
      PresentedGroup.mk {rStar} ((FreeGroup.map Subtype.val).comp ι_sub (FreeGroup.of s))
    rw [hι_factor]
    simp [ι_bar]
  have hcomp_inj : Function.Injective
      (ι_bar.comp ((PresentedGroup.mk {r}).comp
        (FreeGroup.map (Subtype.val : {s : S // s ≠ t} → S)))) := by
    rw [hbar_comp]
    exact hinj_star.comp hι_sub_inj
  exact Function.Injective.of_comp (f := ι_bar) hcomp_inj

/-- **Magnus's Freiheitssatz (1930):** If `r ∈ F(S)` is cyclically reduced and involves `t ∈ S`,
then the canonical homomorphism `F(S \ {t}) → F(S) / ⟨⟨r⟩⟩` is injective. -/
theorem magnus_freiheitssatz {S : Type} [DecidableEq S] (r : FreeGroup S) (t : S)
    (hcr : IsCyclicallyReduced r) (ht : ∃ b : Bool, (t, b) ∈ r.toWord) :
    Function.Injective
      ((PresentedGroup.mk ({r} : Set (FreeGroup S))).comp
        (FreeGroup.map (Subtype.val : {s : S // s ≠ t} → S))) := by
  suffices h : ∀ n : ℕ, FreiheitssatzAt n from h r.toWord.length S r t rfl hcr ht
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih S _ r t hlen hcr ht
  by_cases hother : ∃ s : S, s ≠ t ∧ ∃ b : Bool, (s, b) ∈ r.toWord
  · -- Non-degenerate: r involves t and some other generator
    by_cases hsum_t : expSumInt t r = 0
    · exact freiheitssatz_expSum_zero_self ih r t hlen hcr ht hother hsum_t
    · -- Check if any x ≠ t appearing in r has exp_x(r) = 0
      by_cases hex_zero : ∃ x : S, x ≠ t ∧ (∃ b : Bool, (x, b) ∈ r.toWord) ∧ expSumInt x r = 0
      · obtain ⟨x, hxt, ⟨bx, hbx⟩, hsum_x⟩ := hex_zero
        have hlen_x : (rewriteList x 0 r.toWord).length < n := by
          rw [rewriteList_length, ← hlen]
          exact countP_lt_length_of_mem_false hbx (by simp)
        exact freiheitssatz_expSum_zero_other ih r t x hxt hcr ht hsum_x hlen_x
      · push Not at hex_zero
        obtain ⟨b, hbt, hb_mem⟩ := hother
        have hα : expSumInt b r ≠ 0 := hex_zero b hbt hb_mem
        exact freiheitssatz_subcase_C ih r t b hbt hlen hb_mem hα hsum_t
  · -- Degenerate: r involves only t
    push Not at hother
    have honly : ∀ p ∈ r.toWord, p.1 = t := by
      rintro ⟨s, b⟩ hp
      by_contra hst
      exact hother s hst b hp
    exact freiheitssatz_degenerate r t honly

end LNB2501C273.Freiheitssatz
