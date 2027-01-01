/-
Copyright (c) 2026 Rodrigo Nogueira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Nogueira
-/
module

public import LeanPool.DolevYao1983.Model
public import LeanPool.DolevYao1983.Words

/-!
# Theorem 1 of Dolev and Yao (1983)

A two-party cascade protocol is secure iff its first word contains `E_X` or `E_Y` and it is
balanced.

## Proof

*Necessity.* Every message is `N₁ = α₁(X, Y)` preceded by words the saboteur `Z` can apply, so `T`
is insecure iff `Z` can apply a word with the value `α₁(X, Y)⁻¹` in the free group. `Z` has
every `E_u` and `D_Z`. If `α₁(X, Y)` has neither `E_X` nor `E_Y`, it is a power of `D_X`, and its
inverse is a power of `E_X`. If a step is not balanced, applying it to `(X, Z)` or `(Z, X)` gives
a word over `E_Z` and `D_X` holding `D_X`, from which `Z` isolates `D_X`; likewise `D_Y`. Then `Z`
has the inverse of every letter of `α₁(X, Y)`.

*Sufficiency* rests on the paper's Lemma 1: for `A ≠ Z`, the reduced form of a word `Z` can apply
has the balancing property with respect to `A`. The paper proves it through the linkage property of
Appendix I, stated on arbitrary words, whose parts are first reduced with respect to `A`. Here the
invariant is stated on reduced words only, where that step does nothing. Cut a reduced word at
every `D_u` with `u ≠ A`; every piece that holds `D_A` must hold `E_A` (`Good`). Multiplying by one
word of `Σ₁(Z) ∪ Σ₂ ∪ Σ₃` cancels a suffix `C` of the reduced word against a prefix of the new word
(`toWord_mul_eq`), and `good_mul` shows that `Good` survives. The one delicate case is a step that
decrypts with `D_A`: then `C` consists of cuts, `E_A` and `D_A`, and a run of `C` without cuts is a
power of `E_A` or of `D_A` (`not_mem_both`), which forces the needed `E_A` into the part that stays
(`leftE_of_dec_mem`).
-/

@[expose] public section

namespace DolevYao1983

open FreeGroup

variable {U : Type*}

/-! ## Letters -/

@[simp] theorem E_ne_D (a b : U) : E a ≠ D b := by simp [E, D]

@[simp] theorem D_ne_E (a b : U) : D a ≠ E b := by simp [E, D]

@[simp] theorem E_inj {a b : U} : E a = E b ↔ a = b := by simp [E]

@[simp] theorem D_inj {a b : U} : D a = D b ↔ a = b := by simp [D]

theorem E_mem_invRev {a : U} {L : List (Op U)} : E a ∈ invRev L ↔ D a ∈ L := by
  simp [mem_invRev, E, D]

theorem D_mem_invRev {a : U} {L : List (Op U)} : D a ∈ invRev L ↔ E a ∈ L := by
  simp [mem_invRev, E, D]

theorem inv_mk_E (a : U) : (FreeGroup.mk [E a])⁻¹ = FreeGroup.mk [D a] := by
  simp [inv_mk, invRev, E, D]

theorem inv_mk_D (a : U) : (FreeGroup.mk [D a])⁻¹ = FreeGroup.mk [E a] := by
  simp [inv_mk, invRev, E, D]

theorem mem_word {s : List Sym} {x y : U} {o : Op U} :
    o ∈ word s x y ↔ ∃ t ∈ s, t.inst x y = o := by
  simp [word]

theorem D_mem_word {s : List Sym} {x y a : U} :
    D a ∈ word s x y ↔ (Sym.decX ∈ s ∧ x = a) ∨ (Sym.decY ∈ s ∧ y = a) := by
  rw [mem_word]
  constructor
  · rintro ⟨t, ht, e⟩
    cases t <;> simp_all [Sym.inst]
  · rintro (⟨h, rfl⟩ | ⟨h, rfl⟩)
    exacts [⟨_, h, rfl⟩, ⟨_, h, rfl⟩]

theorem E_mem_word {s : List Sym} {x y a : U} :
    E a ∈ word s x y ↔ (Sym.encX ∈ s ∧ x = a) ∨ (Sym.encY ∈ s ∧ y = a) := by
  rw [mem_word]
  constructor
  · rintro ⟨t, ht, e⟩
    cases t <;> simp_all [Sym.inst]
  · rintro (⟨h, rfl⟩ | ⟨h, rfl⟩)
    exacts [⟨_, h, rfl⟩, ⟨_, h, rfl⟩]

/-- The letters of `w(X, Y)`. -/
theorem mem_word_cases {s : List Sym} {x y : U} {o : Op U} (h : o ∈ word s x y) :
    (o = E x ∧ Sym.encX ∈ s) ∨ (o = E y ∧ Sym.encY ∈ s) ∨ (o = D x ∧ Sym.decX ∈ s) ∨
      (o = D y ∧ Sym.decY ∈ s) := by
  obtain ⟨t, ht, rfl⟩ := mem_word.1 h
  cases t <;> simp [Sym.inst, ht]

theorem isReduced_word {s : List Sym} (hs : s.IsChain fun a b => ¬ a.cancels b) {x y : U}
    (hxy : x ≠ y) : FreeGroup.IsReduced (word s x y) := by
  rw [FreeGroup.IsReduced, word, List.isChain_map]
  refine hs.imp fun a b hab => ?_
  cases a <;> cases b <;> simp_all [Sym.inst, Sym.cancels, E, D, hxy.symm]

/-! ## Pieces of a reduced word -/

/-- `l` holds no decryption `D_u` with `u ≠ a`, that is, no cut between pieces relative to `a`. -/
def SepFree (a : U) (l : List (Op U)) : Prop := ∀ p ∈ l, p.2 = false → p.1 = a

/-- `p` ends with an `E_a` followed by no cut. -/
def LeftE (a : U) (p : List (Op U)) : Prop := ∃ p₁ p₂, p = p₁ ++ E a :: p₂ ∧ SepFree a p₂

/-- `q` starts with no cut followed by an `E_a`. -/
def RightE (a : U) (q : List (Op U)) : Prop := ∃ q₁ q₂, q = q₁ ++ E a :: q₂ ∧ SepFree a q₁

/-- Cut `s` at every `D_u` with `u ≠ a`: every piece that holds `D_a` also holds `E_a`. -/
def Good (a : U) (s : List (Op U)) : Prop :=
  ∀ p q, s = p ++ D a :: q → LeftE a p ∨ RightE a q

theorem sepFree_append {a : U} {l m : List (Op U)} :
    SepFree a (l ++ m) ↔ SepFree a l ∧ SepFree a m := by
  simp only [SepFree, List.mem_append, or_imp, forall_and]

theorem sepFree_cons {a : U} {p : Op U} {l : List (Op U)} :
    SepFree a (p :: l) ↔ (p.2 = false → p.1 = a) ∧ SepFree a l := by
  simp [SepFree]

theorem rightE_append_right {a : U} {q : List (Op U)} (h : RightE a q) (r : List (Op U)) :
    RightE a (q ++ r) := by
  obtain ⟨q₁, q₂, rfl, h⟩ := h
  exact ⟨q₁, q₂ ++ r, by simp, h⟩

theorem leftE_append_left {a : U} {p : List (Op U)} (h : LeftE a p) (r : List (Op U)) :
    LeftE a (r ++ p) := by
  obtain ⟨p₁, p₂, rfl, h⟩ := h
  exact ⟨r ++ p₁, p₂, by simp, h⟩

theorem leftE_append_sepFree {a : U} {p r : List (Op U)} (h : LeftE a p) (hr : SepFree a r) :
    LeftE a (p ++ r) := by
  obtain ⟨p₁, p₂, rfl, h⟩ := h
  exact ⟨p₁, p₂ ++ r, by simp, sepFree_append.2 ⟨h, hr⟩⟩

theorem rightE_of_sepFree {a : U} {q : List (Op U)} (hq : SepFree a q) (h : E a ∈ q) :
    RightE a q := by
  obtain ⟨q₁, q₂, rfl⟩ := List.append_of_mem h
  exact ⟨q₁, q₂, rfl, (sepFree_append.1 hq).1⟩

theorem leftE_of_sepFree {a : U} {p : List (Op U)} (hp : SepFree a p) (h : E a ∈ p) :
    LeftE a p := by
  obtain ⟨p₁, p₂, rfl⟩ := List.append_of_mem h
  exact ⟨p₁, p₂, rfl, (sepFree_cons.1 (sepFree_append.1 hp).2).2⟩

theorem rightE_append_cases {a : U} {q c : List (Op U)} (h : RightE a (q ++ c)) :
    RightE a q ∨ (SepFree a q ∧ RightE a c) := by
  obtain ⟨q₁, q₂, e, hq₁⟩ := h
  rcases List.append_eq_append_iff.1 e with ⟨a', rfl, rfl⟩ | ⟨c', rfl, e'⟩
  · exact Or.inr ⟨(sepFree_append.1 hq₁).1, a', q₂, rfl, (sepFree_append.1 hq₁).2⟩
  · cases c' with
    | nil => exact Or.inr ⟨by simpa using hq₁, [], q₂, by simp [e'], by simp [SepFree]⟩
    | cons x c' =>
      simp only [List.cons_append, List.cons.injEq] at e'
      obtain ⟨rfl, rfl⟩ := e'
      exact Or.inl ⟨q₁, c', rfl, hq₁⟩

theorem leftE_append_cases {a : U} {p c : List (Op U)} (h : LeftE a (p ++ c)) :
    (LeftE a p ∧ SepFree a c) ∨ LeftE a c := by
  obtain ⟨p₁, p₂, e, hp₂⟩ := h
  rcases List.append_eq_append_iff.1 e with ⟨a', rfl, rfl⟩ | ⟨c', rfl, e'⟩
  · exact Or.inr ⟨a', p₂, rfl, hp₂⟩
  · cases c' with
    | nil => exact Or.inr ⟨[], p₂, by simp [e'], hp₂⟩
    | cons x c' =>
      simp only [List.cons_append, List.cons.injEq] at e'
      obtain ⟨rfl, rfl⟩ := e'
      exact Or.inl ⟨⟨p₁, c', rfl, (sepFree_append.1 hp₂).1⟩, (sepFree_append.1 hp₂).2⟩

/-- Locate one letter of `P ++ Q`. -/
theorem split_occ {P Q p q : List (Op U)} {x : Op U} (h : P ++ Q = p ++ x :: q) :
    (∃ q', P = p ++ x :: q' ∧ q = q' ++ Q) ∨ (∃ p', p = P ++ p' ∧ Q = p' ++ x :: q) := by
  rcases List.append_eq_append_iff.1 h with ⟨a', rfl, e⟩ | ⟨c', rfl, e⟩
  · exact Or.inr ⟨a', rfl, e⟩
  · cases c' with
    | nil => exact Or.inr ⟨[], by simp, by simpa using e.symm⟩
    | cons y c' =>
      simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact Or.inl ⟨c', rfl, rfl⟩

theorem good_nil (a : U) : Good a [] := by
  intro p q h
  simpa using congrArg List.length h

theorem Good.balancing {a : U} {s : List (Op U)} (h : Good a s) : Balancing s a := by
  intro hd
  obtain ⟨p, q, rfl⟩ := List.append_of_mem hd
  rcases h p q rfl with ⟨p₁, p₂, rfl, -⟩ | ⟨q₁, q₂, rfl, -⟩ <;> simp

/-- In a reduced word, a run without cuts whose letters are `E_a` or `D_a` cannot hold both. -/
theorem not_run {a : U} {s l : List (Op U)} (hs : FreeGroup.IsReduced s) (hl : l <:+: s)
    (ha : ∀ p ∈ l, p.1 = a) (hd : D a ∈ l) (he : E a ∈ l) : False :=
  not_mem_both (hs.infix hl) ha hd he

/-- If a suffix `C` of a `Good` reduced word consists of cuts, `E_a` and `D_a`, and holds `D_a`,
the `E_a` of the piece of that `D_a` lies before `C`. -/
theorem leftE_of_dec_mem {a : U} {P C : List (Op U)} (hr : FreeGroup.IsReduced (P ++ C))
    (hg : Good a (P ++ C)) (hC : ∀ c ∈ C, c.2 = false ∨ c = E a) (hd : D a ∈ C) : LeftE a P := by
  obtain ⟨c₀, c₁, rfl⟩ := List.append_of_mem hd
  have run : ∀ l : List (Op U), (∀ p ∈ l, p ∈ c₀ ++ D a :: c₁) → SepFree a l →
      ∀ p ∈ l, p.1 = a := by
    intro l hl hs p hp
    rcases hC p (hl p hp) with h | rfl
    · exact hs p hp h
    · rfl
  rcases hg (P ++ c₀) c₁ (by simp) with h | ⟨q₁, q₂, rfl, hq₁⟩
  · rcases leftE_append_cases h with ⟨h, -⟩ | ⟨p₁, p₂, rfl, hp₂⟩
    · exact h
    · have hl : ∀ p ∈ E a :: p₂ ++ [D a], p ∈ (p₁ ++ E a :: p₂) ++ D a :: c₁ := by
        intro p hp
        simp only [List.cons_append, List.mem_cons, List.mem_append] at hp ⊢
        tauto
      have hs : SepFree a (E a :: p₂ ++ [D a]) :=
        sepFree_append.2 ⟨sepFree_cons.2 ⟨by simp [E], hp₂⟩,
          sepFree_cons.2 ⟨by simp [D], by simp [SepFree]⟩⟩
      exact (not_run hr ⟨P ++ p₁, c₁, by simp⟩ (run _ hl hs) (by simp) (by simp)).elim
  · have hl : ∀ p ∈ D a :: q₁ ++ [E a], p ∈ c₀ ++ D a :: (q₁ ++ E a :: q₂) := by
      intro p hp
      simp only [List.cons_append, List.mem_cons, List.mem_append] at hp ⊢
      tauto
    have hs : SepFree a (D a :: q₁ ++ [E a]) :=
      sepFree_append.2 ⟨sepFree_cons.2 ⟨by simp [D], hq₁⟩,
        sepFree_cons.2 ⟨by simp [E], by simp [SepFree]⟩⟩
    exact (not_run hr ⟨P ++ c₀, q₂, by simp⟩ (run _ hl hs) (by simp) (by simp)).elim

/-- The letters of `C` when `C⁻¹` is a prefix of a word without cuts. -/
theorem cut_letters {a : U} {C Q : List (Op U)} (h : SepFree a (invRev C ++ Q)) :
    ∀ c ∈ C, c.2 = false ∨ c = E a := by
  intro c hc
  obtain ⟨u, b⟩ := c
  cases b with
  | false => exact Or.inl rfl
  | true =>
    have : (u, false) ∈ invRev C := mem_invRev.2 (by simpa using hc)
    have := h _ (List.mem_append_left _ this) rfl
    simp only at this
    simp [this, E]

/-- `Good` survives the multiplication by a reduced word `x` that has no `D_a`, or that has no cut
and the balancing property with respect to `a`. -/
theorem good_mul {a : U} {P C Q : List (Op U)} (hr : FreeGroup.IsReduced (P ++ C))
    (hg : Good a (P ++ C))
    (hx : D a ∉ invRev C ++ Q ∨
      (SepFree a (invRev C ++ Q) ∧ Balancing (invRev C ++ Q) a)) :
    Good a (P ++ Q) := by
  intro p q hpq
  rcases split_occ hpq with ⟨p', rfl, rfl⟩ | ⟨q', rfl, rfl⟩
  · -- the `D_a` lies in `P`
    rcases hg p (p' ++ C) (by simp) with h | h
    · exact Or.inl h
    rcases rightE_append_cases h with h | ⟨hp', hC⟩
    · exact Or.inr (rightE_append_right h Q)
    have hEC : E a ∈ C := by
      obtain ⟨_, _, rfl, _⟩ := hC
      simp
    have hDx : D a ∈ invRev C ++ Q := List.mem_append_left _ (D_mem_invRev.2 hEC)
    rcases hx with hx | ⟨hxs, hxb⟩
    · exact absurd hDx hx
    rcases List.mem_append.1 (hxb hDx) with hE | hE
    · have hL := leftE_of_dec_mem hr hg (cut_letters hxs) (E_mem_invRev.1 hE)
      rcases leftE_append_cases (p := p) (c := D a :: p') hL with ⟨h, -⟩ | ⟨p₁, p₂, e, -⟩
      · exact Or.inl h
      · cases p₁ with
        | nil => simp at e
        | cons y p₁ =>
          simp only [List.cons_append, List.cons.injEq] at e
          obtain ⟨-, rfl⟩ := e
          exact Or.inr (rightE_append_right (rightE_of_sepFree hp' (by simp)) Q)
    · exact Or.inr (rightE_of_sepFree (sepFree_append.2 ⟨hp', (sepFree_append.1 hxs).2⟩)
        (List.mem_append_right _ hE))
  · -- the `D_a` lies in `Q`
    have hDx : D a ∈ invRev C ++ (q' ++ D a :: q) := by simp
    rcases hx with hx | ⟨hxs, hxb⟩
    · exact absurd hDx hx
    have hQ := (sepFree_append.1 hxs).2
    have hq' := (sepFree_append.1 hQ).1
    have hq := (sepFree_cons.1 (sepFree_append.1 hQ).2).2
    rcases List.mem_append.1 (hxb hDx) with hE | hE
    · exact Or.inl (leftE_append_sepFree
        (leftE_of_dec_mem hr hg (cut_letters hxs) (E_mem_invRev.1 hE)) hq')
    · simp only [List.mem_append, List.mem_cons, E_ne_D, false_or] at hE
      rcases hE with hE | hE
      · exact Or.inl (leftE_append_left (leftE_of_sepFree hq' hE) P)
      · exact Or.inr (rightE_of_sepFree hq hE)

/-! ## Lemma 1 -/

namespace Protocol

/-- The balance conditions of Definition 5, read on the symbols. -/
def SymBalanced (T : Protocol) : Prop :=
  (∀ (i : ℕ) (hi : i < T.α.length), 1 ≤ i → Sym.decX ∈ T.α[i] → Sym.encX ∈ T.α[i]) ∧
    ∀ (i : ℕ) (hi : i < T.β.length), Sym.decY ∈ T.β[i] → Sym.encY ∈ T.β[i]

theorem balanced_iff {T : Protocol} {x y : U} (hxy : x ≠ y) : T.Balanced x y ↔ T.SymBalanced := by
  simp [Balanced, RepliesBalanced, SymBalanced, Balancing, D_mem_word, E_mem_word, hxy, hxy.symm]

/-- A word of `Σ₁(Z) ∪ Σ₂ ∪ Σ₃`. -/
def Gen (T : Protocol) (z : U) (w : List (Op U)) : Prop :=
  (w ∈ Sigma1 z ∨ w ∈ Sigma2 U T) ∨ w ∈ Sigma3 U T

theorem mem_admissible {T : Protocol} {z : U} {s : List (Op U)} :
    s ∈ T.admissible z ↔ ∃ L : List (List (Op U)), s = L.flatten ∧ ∀ g ∈ L, T.Gen z g := by
  simp only [admissible, Language.mem_kstar, Language.mem_add, Gen]

theorem nil_mem_admissible (T : Protocol) (z : U) : [] ∈ T.admissible z :=
  mem_admissible.2 ⟨[], rfl, by simp⟩

theorem append_mem_admissible {T : Protocol} {z : U} {s t : List (Op U)}
    (hs : s ∈ T.admissible z) (ht : t ∈ T.admissible z) : s ++ t ∈ T.admissible z := by
  obtain ⟨L, rfl, hL⟩ := mem_admissible.1 hs
  obtain ⟨M, rfl, hM⟩ := mem_admissible.1 ht
  refine mem_admissible.2 ⟨L ++ M, by simp, fun g hg => ?_⟩
  rcases List.mem_append.1 hg with h | h
  exacts [hL g h, hM g h]

theorem mem_admissible_of_gen {T : Protocol} {z : U} {g : List (Op U)} (h : T.Gen z g) :
    g ∈ T.admissible z :=
  mem_admissible.2 ⟨[g], by simp, by simpa using h⟩

/-- Each word of `Σ₁(Z) ∪ Σ₂ ∪ Σ₃` is reduced and, for `A ≠ Z`, either has no `D_A` or has no
cut and the balancing property with respect to `A`. -/
theorem gen_props {T : Protocol} (hb : T.SymBalanced) {z a : U} (haz : a ≠ z) {w : List (Op U)}
    (hw : T.Gen z w) :
    FreeGroup.IsReduced w ∧ (D a ∉ w ∨ (SepFree a w ∧ Balancing w a)) := by
  rcases hw with ((⟨b, rfl⟩ | rfl) | ⟨i, hi, h1, u, v, huv, rfl⟩) | ⟨i, hi, u, v, huv, rfl⟩
  · exact ⟨IsReduced.singleton, Or.inl (by simp)⟩
  · exact ⟨IsReduced.singleton, Or.inl (by simp [haz])⟩
  · have hmem := T.α_mem _ (List.getElem_mem hi)
    refine ⟨isReduced_word (T.α_reduced _ (List.getElem_mem hi)) huv, ?_⟩
    by_cases hua : u = a
    · subst hua
      refine Or.inr ⟨fun p hp hp2 => ?_, fun hd => ?_⟩
      · rcases mem_word_cases hp with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, h⟩
        · simp [E] at hp2
        · simp [E] at hp2
        · rfl
        · exact absurd h hmem
      · rw [D_mem_word] at hd
        rcases hd with ⟨hd, -⟩ | ⟨hd, -⟩
        · exact E_mem_word.2 (Or.inl ⟨hb.1 i hi h1 hd, rfl⟩)
        · exact absurd hd hmem
    · refine Or.inl fun hd => ?_
      rw [D_mem_word] at hd
      rcases hd with ⟨-, h⟩ | ⟨hd, -⟩
      · exact hua h
      · exact hmem hd
  · have hmem := T.β_mem _ (List.getElem_mem hi)
    refine ⟨isReduced_word (T.β_reduced _ (List.getElem_mem hi)) huv, ?_⟩
    by_cases hva : v = a
    · subst hva
      refine Or.inr ⟨fun p hp hp2 => ?_, fun hd => ?_⟩
      · rcases mem_word_cases hp with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, h⟩ | ⟨rfl, -⟩
        · simp [E] at hp2
        · simp [E] at hp2
        · exact absurd h hmem
        · rfl
      · rw [D_mem_word] at hd
        rcases hd with ⟨hd, -⟩ | ⟨hd, -⟩
        · exact absurd hd hmem
        · exact E_mem_word.2 (Or.inr ⟨hb.2 i hi hd, rfl⟩)
    · refine Or.inl fun hd => ?_
      rw [D_mem_word] at hd
      rcases hd with ⟨hd, -⟩ | ⟨-, h⟩
      · exact hmem hd
      · exact hva h

/-- A product of reduced words is `Good` if each of them either has no `D_A` or has no cut and the
balancing property with respect to `A`. -/
theorem good_flatten [DecidableEq U] {a : U} {L : List (List (Op U))}
    (hL : ∀ w ∈ L, FreeGroup.IsReduced w ∧ (D a ∉ w ∨ (SepFree a w ∧ Balancing w a))) :
    Good a (reduce L.flatten) := by
  rw [← toWord_mk]
  induction L using List.reverseRecOn with
  | nil => simpa [← one_eq_mk] using good_nil a
  | append_singleton L w ih =>
    obtain ⟨hwr, hw⟩ := hL w (by simp)
    have ih := ih fun g hg => hL g (by simp [hg])
    rw [List.flatten_append, List.flatten_singleton, ← mul_mk]
    obtain ⟨P, C, Q, h1, h2, h3⟩ := toWord_mul_eq (FreeGroup.mk L.flatten) (FreeGroup.mk w)
    rw [toWord_mk, hwr.reduce_eq] at h2
    rw [h3]
    rw [h1] at ih
    refine good_mul (h1 ▸ isReduced_toWord) ih ?_
    rwa [← h2]

/-- If `T` is balanced, the reduced form of every word the saboteur `Z` can apply is `Good` with
respect to every `A ≠ Z`. -/
theorem good_reduce [DecidableEq U] {T : Protocol} (hb : T.SymBalanced) {z a : U} (haz : a ≠ z)
    {γ : List (Op U)} (hγ : γ ∈ T.admissible z) : Good a (reduce γ) := by
  obtain ⟨L, rfl, hL⟩ := mem_admissible.1 hγ
  exact good_flatten fun w hw => gen_props hb haz (hL w hw)

/-- **Lemma 1** (Dolev and Yao). If `T` is balanced, the reduced form of every word the saboteur
`Z` can apply has the balancing property with respect to every `A ≠ Z`. -/
theorem lemma1 [DecidableEq U] {T : Protocol} {x y : U} (hxy : x ≠ y) (hb : T.Balanced x y)
    {z a : U} (haz : a ≠ z) {γ : List (Op U)} (hγ : γ ∈ T.admissible z) :
    Balancing (reduce γ) a :=
  (good_reduce ((balanced_iff hxy).1 hb) haz hγ).balancing

/-! ## Messages -/

theorem size_pos (T : Protocol) : 0 < T.size := by
  have := T.α_pos
  unfold size; omega

theorem step_cases (T : Protocol) (m : ℕ) (hm : m < T.size) :
    (∃ (i : ℕ) (hi : i < T.α.length), m = 2 * i ∧ T.step m hm = T.α[i]) ∨
      (∃ (i : ℕ) (hi : i < T.β.length), m = 2 * i + 1 ∧ T.step m hm = T.β[i]) := by
  have hl := T.β_length
  by_cases h : Even m
  · obtain ⟨i, rfl⟩ := h.two_dvd
    have hi : i < T.α.length := by unfold size at hm; omega
    exact Or.inl ⟨i, hi, rfl, by simp [step]⟩
  · obtain ⟨i, rfl⟩ := Nat.not_even_iff_odd.1 h
    have hi : i < T.β.length := by unfold size at hm; omega
    refine Or.inr ⟨i, hi, rfl, ?_⟩
    have h2 : (2 * i + 1) / 2 = i := by omega
    simp only [step, h, dite_false, h2]

/-- Every step after the first, for any two users, is a word the saboteur can apply. -/
theorem step_mem_admissible {T : Protocol} {z : U} {m : ℕ} (hm : m < T.size) (h0 : 0 < m)
    {a b : U} (hab : a ≠ b) : word (T.step m hm) a b ∈ T.admissible z := by
  apply mem_admissible_of_gen
  rcases T.step_cases m hm with ⟨i, hi, hmi, e⟩ | ⟨i, hi, -, e⟩
  · exact Or.inl (Or.inr ⟨i, hi, by omega, a, b, hab, by rw [e]⟩)
  · exact Or.inr ⟨i, hi, a, b, hab, by rw [e]⟩

/-- Every message is `N₁` preceded by a word the saboteur can apply. -/
theorem exists_N_eq (T : Protocol) {x y : U} (hxy : x ≠ y) (z : U) (m : ℕ) (hm : m < T.size) :
    ∃ δ ∈ T.admissible z, T.N x y m hm = δ ++ word (T.α[0]'T.α_pos) x y := by
  induction m with
  | zero => exact ⟨[], T.nil_mem_admissible z, by simp [N, step]⟩
  | succ m ih =>
    obtain ⟨δ, hδ, e⟩ := ih (by omega)
    exact ⟨_, append_mem_admissible (step_mem_admissible hm (by omega) hxy) hδ, by
      rw [N, e, List.append_assoc]⟩

theorem secure_iff (T : Protocol) {x y : U} (hxy : x ≠ y) (z : U) :
    T.Secure x y z ↔
      ∀ γ ∈ T.admissible z, FreeGroup.mk γ ≠ (FreeGroup.mk (word (T.α[0]'T.α_pos) x y))⁻¹ := by
  have key : ∀ γ : List (Op U), FreeGroup.mk (γ ++ word (T.α[0]'T.α_pos) x y) = 1 ↔
      FreeGroup.mk γ = (FreeGroup.mk (word (T.α[0]'T.α_pos) x y))⁻¹ := fun γ => by
    rw [← mul_mk, mul_eq_one_iff_eq_inv]
  constructor
  · intro h γ hγ e
    exact h ⟨γ, hγ, 0, T.size_pos, red_nil_iff.2 ((key γ).2 e) |> fun r => by
      simpa [N, step] using r⟩
  · rintro h ⟨γ, hγ, m, hm, hr⟩
    obtain ⟨δ, hδ, e⟩ := T.exists_N_eq hxy z m hm
    rw [e, ← List.append_assoc] at hr
    exact h _ (append_mem_admissible hγ hδ) ((key _).1 (red_nil_iff.1 hr))

/-! ## Necessity -/

/-- The group elements of the words the saboteur can apply. -/
def Obtainable (T : Protocol) (z : U) (g : FreeGroup U) : Prop :=
  ∃ γ ∈ T.admissible z, FreeGroup.mk γ = g

theorem obt_one (T : Protocol) (z : U) : T.Obtainable z 1 :=
  ⟨[], T.nil_mem_admissible z, rfl⟩

theorem Obtainable.mul {T : Protocol} {z : U} {g h : FreeGroup U} (hg : T.Obtainable z g)
    (hh : T.Obtainable z h) : T.Obtainable z (g * h) := by
  obtain ⟨γ, hγ, rfl⟩ := hg
  obtain ⟨δ, hδ, rfl⟩ := hh
  exact ⟨γ ++ δ, append_mem_admissible hγ hδ, by rw [mul_mk]⟩

theorem obt_gen {T : Protocol} {z : U} {w : List (Op U)} (h : T.Gen z w) :
    T.Obtainable z (FreeGroup.mk w) :=
  ⟨w, mem_admissible_of_gen h, rfl⟩

theorem obt_E (T : Protocol) (z b : U) : T.Obtainable z (FreeGroup.mk [E b]) :=
  obt_gen (Or.inl (Or.inl (Or.inl ⟨b, rfl⟩)))

theorem obt_D (T : Protocol) (z : U) : T.Obtainable z (FreeGroup.mk [D z]) :=
  obt_gen (Or.inl (Or.inl (Or.inr rfl)))

theorem obt_inv {T : Protocol} {z : U} {w : List (Op U)}
    (h : ∀ p ∈ w, T.Obtainable z (FreeGroup.mk [p])⁻¹) : T.Obtainable z (FreeGroup.mk w)⁻¹ := by
  induction w with
  | nil => simpa [← one_eq_mk] using T.obt_one z
  | cons p w ih =>
    rw [show p :: w = [p] ++ w from rfl, ← mul_mk, mul_inv_rev]
    exact (ih fun q hq => h q (by simp [hq])).mul (h p (by simp))

/-- The inverse of `E_Z` and of every `D_u` is obtainable. -/
theorem obt_inv_letter (T : Protocol) {z : U} {p : Op U} (h : p = E z ∨ p.2 = false) :
    T.Obtainable z (FreeGroup.mk [p])⁻¹ := by
  rcases h with rfl | h
  · rw [inv_mk_E]; exact T.obt_D z
  · obtain ⟨u, b⟩ := p
    simp only at h
    subst h
    rw [show ((u, false) : Op U) = D u from rfl, inv_mk_D]
    exact T.obt_E z u

/-- From an obtainable word over `E_Z` and decryptions, the saboteur isolates any of its `D_u`. -/
theorem obt_dec {T : Protocol} {z u : U} {w : List (Op U)}
    (hw : T.Obtainable z (FreeGroup.mk w)) (hl : ∀ p ∈ w, p = E z ∨ p.2 = false)
    (hd : D u ∈ w) : T.Obtainable z (FreeGroup.mk [D u]) := by
  obtain ⟨p, q, rfl⟩ := List.append_of_mem hd
  have hp := obt_inv (w := p) fun r hr => T.obt_inv_letter (hl r (by simp [hr]))
  have hq := obt_inv (w := q) fun r hr => T.obt_inv_letter (hl r (by simp [hr]))
  have e : FreeGroup.mk [D u] =
      (FreeGroup.mk p)⁻¹ * FreeGroup.mk (p ++ D u :: q) * (FreeGroup.mk q)⁻¹ := by
    rw [show p ++ D u :: q = p ++ ([D u] ++ q) from rfl, ← mul_mk, ← mul_mk]
    simp only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel, mul_one]
  rw [e]
  exact (hp.mul hw).mul hq

theorem insecure_of_obt {T : Protocol} {x y z : U} (hxy : x ≠ y)
    (h : T.Obtainable z (FreeGroup.mk (word (T.α[0]'T.α_pos) x y))⁻¹) : ¬ T.Secure x y z := by
  obtain ⟨γ, hγ, e⟩ := h
  exact fun hs => (T.secure_iff hxy z).1 hs γ hγ e

/-- If a step is not balanced, the saboteur obtains `D_u` for every `u ≠ Z`. -/
theorem obt_D_of_not_balanced {T : Protocol} (hb : ¬ T.SymBalanced) {z u : U} (huz : u ≠ z) :
    T.Obtainable z (FreeGroup.mk [D u]) := by
  simp only [SymBalanced, not_and_or, not_forall] at hb
  rcases hb with ⟨i, hi, h1, hd, he⟩ | ⟨i, hi, hd, he⟩
  · have hmem := T.α_mem _ (List.getElem_mem hi)
    refine obt_dec (w := word T.α[i] u z) (obt_gen (Or.inl (Or.inr ⟨i, hi, h1, u, z, huz, rfl⟩)))
      (fun p hp => ?_) (D_mem_word.2 (Or.inl ⟨hd, rfl⟩))
    rcases mem_word_cases hp with ⟨-, h⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, h⟩
    · exact absurd h he
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd h hmem
  · have hmem := T.β_mem _ (List.getElem_mem hi)
    refine obt_dec (w := word T.β[i] z u) (obt_gen (Or.inr ⟨i, hi, z, u, huz.symm, rfl⟩))
      (fun p hp => ?_) (D_mem_word.2 (Or.inr ⟨hd, rfl⟩))
    rcases mem_word_cases hp with ⟨rfl, -⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨rfl, -⟩
    · exact Or.inl rfl
    · exact absurd h he
    · exact absurd h hmem
    · exact Or.inr rfl

end Protocol

open Protocol

/-- **Theorem 1 of Dolev and Yao (1983).** Let `X`, `Y`, `Z` be distinct users. A two-party cascade
protocol `T` is secure iff `α₁(X, Y)` contains `E_X` or `E_Y`, and `T` is balanced. -/
theorem theorem1 (T : Protocol) (x y z : U) (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) :
    T.Secure x y z ↔ T.InitialCondition x y ∧ T.Balanced x y := by
  classical
  set α₁ := word (T.α[0]'T.α_pos) x y with hα₁
  have hmem := T.α_mem _ (T.α.getElem_mem T.α_pos)
  constructor
  · intro hs
    refine ⟨?_, ?_⟩
    · -- without `E_X` and `E_Y`, `α₁` is a power of `D_X`
      by_contra hic
      simp only [InitialCondition, not_or] at hic
      refine insecure_of_obt hxy (obt_inv fun p hp => T.obt_inv_letter (Or.inr ?_)) hs
      rcases mem_word_cases hp with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact absurd hp hic.1
      · exact absurd hp hic.2
      · rfl
      · rfl
    · -- an unbalanced step gives `D_X` and `D_Y`
      by_contra hb
      rw [balanced_iff hxy] at hb
      refine insecure_of_obt hxy (obt_inv fun p hp => ?_) hs
      rcases mem_word_cases hp with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, h⟩
      · rw [inv_mk_E]; exact obt_D_of_not_balanced hb hzx.symm
      · rw [inv_mk_E]; exact obt_D_of_not_balanced hb hzy.symm
      · rw [inv_mk_D]; exact T.obt_E z x
      · exact absurd h hmem
  · rintro ⟨hic, hb⟩
    rw [T.secure_iff hxy z]
    intro γ hγ e
    have hred : FreeGroup.IsReduced α₁ :=
      isReduced_word (T.α_reduced _ (T.α.getElem_mem T.α_pos)) hxy
    -- the reduced form of `γ` is `α₁⁻¹`
    have hw : reduce γ = invRev α₁ := by
      rw [← toWord_mk, e, toWord_inv, toWord_mk, hred.reduce_eq]
    have bal : ∀ a, a ≠ z → E a ∈ α₁ → D a ∈ α₁ := fun a haz h => by
      have := lemma1 hxy hb haz hγ
      rw [hw, Balancing, D_mem_invRev, E_mem_invRev] at this
      exact this h
    rcases hic with hx | hy
    · by_cases hy : E y ∈ α₁
      · have := bal y hzy.symm hy
        rw [hα₁, D_mem_word] at this
        rcases this with ⟨-, h⟩ | ⟨h, -⟩
        · exact hxy h
        · exact hmem h
      · -- `α₁` is over `E_X` and `D_X` and holds both
        refine not_mem_both hred (a := x) (fun p hp => ?_) (bal x hzx.symm hx) hx
        rcases mem_word_cases hp with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, h⟩
        · rfl
        · exact absurd hp hy
        · rfl
        · exact absurd h hmem
    · have := bal y hzy.symm hy
      rw [hα₁, D_mem_word] at this
      rcases this with ⟨-, h⟩ | ⟨h, -⟩
      · exact hxy h
      · exact hmem h

end DolevYao1983
