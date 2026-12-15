/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P32.Def
public import LeanPool.Dart.Proofs.Radicals.MSystem

/-! # Database of Ring Theory logic entry 000195 -/

@[expose] public section

namespace DartLean

namespace T195

variable {R : Type*} [Ring R]

section Words

variable (c : R)

/-- Evaluate a word over the alphabet `S ∪ {c}`: entries are tagged, `none` standing for the
distinguished element `c` and `some s` for an alphabet letter `s`. Tagging (rather than working
with a bare `List R`) is what makes "number of occurrences of `c`" a decidable, well-behaved
measure for the descent below. -/
def wordProd (l : List (Option R)) : R := (l.map (fun o => o.getD c)).prod

@[simp] theorem wordProd_nil : wordProd c ([] : List (Option R)) = 1 := rfl

@[simp] theorem wordProd_cons (o : Option R) (l : List (Option R)) :
    wordProd c (o :: l) = o.getD c * wordProd c l := rfl

theorem wordProd_append (l l' : List (Option R)) :
    wordProd c (l ++ l') = wordProd c l * wordProd c l' := by
  simp [wordProd, List.prod_append]

/-- A word is *valid over `S`* when every tagged letter lies in `S`. -/
def ValidWord (S : Set R) (l : List (Option R)) : Prop := ∀ o ∈ l, ∀ s : R, o = some s → s ∈ S

/-- The multiplicative closure of `S ∪ {c}`, presented as the set of values of nonempty valid
words. -/
def wordSet (S : Set R) : Set R :=
  {x : R | ∃ l : List (Option R), l ≠ [] ∧ ValidWord S l ∧ wordProd c l = x}

theorem isMSystem_wordSet (S : Set R) : IsMSystem (wordSet c S) := by
  rintro x ⟨l, hl, hlv, rfl⟩ y ⟨l', hl', hlv', rfl⟩
  refine ⟨1, l ++ l', ?_, ?_, ?_⟩
  · cases l with
    | nil => exact absurd rfl hl
    | cons _ _ => simp
  · intro o ho s hs
    rcases List.mem_append.mp ho with h | h
    · exact hlv o h s hs
    · exact hlv' o h s hs
  · rw [wordProd_append, mul_one]

theorem subset_wordSet (S : Set R) : S ⊆ wordSet c S := by
  intro s hs
  refine ⟨[some s], by simp, ?_, by simp⟩
  intro o ho t ht
  rw [List.mem_singleton] at ho
  subst ho
  exact Option.some.inj ht ▸ hs

theorem self_mem_wordSet (S : Set R) : c ∈ wordSet c S := by
  refine ⟨[none], by simp, ?_, by simp⟩
  intro o ho t ht
  rw [List.mem_singleton] at ho
  subst ho
  exact absurd ht (by simp)

end Words

/-- **The ring-theoretic core of `T195`.** In a semicommutative ring, if `S` is an m-system
avoiding `0` and `a, b ∈ S` while `a * b ∉ S`, then no nonempty word over the alphabet
`S ∪ {a * b}` evaluates to `0`.

The descent: peel the first two letters of a word whose product is `0`.
* two `S`-letters `x, y`: semicommutativity turns `x * (y * rest) = 0` into
  `x * r * (y * rest) = 0` for *every* `r`; choosing `r` with `x * r * y ∈ S` (m-system)
  replaces the two letters by one, shortening the word;
* an `S`-letter `x` then `a * b`: choose `r` with `x * r * a ∈ S` and rewrite the word as
  `(x * r * a), b, …` — same length, one fewer occurrence of `a * b`;
* a leading `a * b`: choose `r` with `a * r * b ∈ S` and rewrite as `(a * r * b), …` — same
  length, one fewer occurrence of `a * b`.

So `2 * (occurrences of a * b) + length` strictly drops, and the one-letter words are handled
directly (`0 ∉ S`, and `a * b = 0` would make `a * r * b = 0` for all `r`, contradicting the
m-system property for `a, b ∈ S`). -/
theorem wordProd_ne_zero (hsc : ∀ x y : R, x * y = 0 → ∀ z : R, x * z * y = 0)
    {S : Set R} (hS : IsMSystem S) (h0 : (0 : R) ∉ S) {a b : R} (ha : a ∈ S) (hb : b ∈ S) :
    ∀ (n : ℕ) (l : List (Option R)),
      2 * (l.countP fun o => o.isNone) + l.length ≤ n → ValidWord S l → l ≠ [] →
        wordProd (a * b) l ≠ 0 := by
  -- `a * b ≠ 0`, since otherwise every `a * r * b` vanishes and the m-system property fails.
  have hab : a * b ≠ 0 := by
    intro h
    obtain ⟨r, hr⟩ := hS a ha b hb
    exact h0 ((hsc a b h r) ▸ hr)
  intro n
  induction n with
  | zero =>
    intro l hle _ hne
    exact absurd (List.length_eq_zero_iff.mp (Nat.le_zero.mp (le_trans (Nat.le_add_left _ _) hle)))
      hne
  | succ n ih =>
    rintro (_ | ⟨o₁, _ | ⟨o₂, t⟩⟩) hle hv hne
    · exact absurd rfl hne
    · -- one-letter words
      match o₁ with
      | some s =>
        have hs : s ∈ S := hv _ (by simp) s rfl
        intro hz
        simp only [wordProd_cons, wordProd_nil, Option.getD_some, mul_one] at hz
        exact h0 (hz ▸ hs)
      | none => simpa using hab
    · -- at least two letters: peel and descend
      have hvt : ValidWord S t := fun o ho s hs => hv o (by simp [ho]) s hs
      have hv₂ : ValidWord S (o₂ :: t) := fun o ho s hs => hv o (by simp [ho]) s hs
      set rest : R := wordProd (a * b) t with hrest
      intro hzero
      match o₁ with
      | none =>
        -- leading `a * b`: replace it by an `S`-letter `a * r * b`
        have hz : a * (b * (o₂.getD (a * b) * rest)) = 0 := by
          simpa [mul_assoc] using hzero
        obtain ⟨r, hr⟩ := hS a ha b hb
        have hz' : a * r * (b * (o₂.getD (a * b) * rest)) = 0 := hsc _ _ hz r
        refine ih (some (a * r * b) :: o₂ :: t) ?_ ?_ (by simp) ?_
        · simp only [List.countP_cons, List.length_cons] at hle ⊢
          simp only [Option.isNone_some, Bool.false_eq_true, ite_false, Option.isNone_none,
            ite_true] at hle ⊢
          omega
        · intro o ho s hs
          rcases List.mem_cons.mp ho with rfl | ho'
          · exact Option.some.inj hs ▸ hr
          · exact hv₂ o ho' s hs
        · simpa [mul_assoc] using hz'
      | some x =>
        have hx : x ∈ S := hv _ (by simp) x rfl
        match o₂ with
        | some y =>
          -- two `S`-letters: splice them into one, shortening the word
          have hy : y ∈ S := hv₂ _ (by simp) y rfl
          have hz : x * (y * rest) = 0 := by simpa [mul_assoc] using hzero
          obtain ⟨r, hr⟩ := hS x hx y hy
          have hz' : x * r * (y * rest) = 0 := hsc _ _ hz r
          refine ih (some (x * r * y) :: t) ?_ ?_ (by simp) ?_
          · simp only [List.countP_cons, List.length_cons] at hle ⊢
            simp only [Option.isNone_some, Bool.false_eq_true, ite_false] at hle ⊢
            omega
          · intro o ho s hs
            rcases List.mem_cons.mp ho with rfl | ho'
            · exact Option.some.inj hs ▸ hr
            · exact hvt o ho' s hs
          · simpa [mul_assoc] using hz'
        | none =>
          -- `S`-letter then `a * b`: absorb `a` on the left, leaving letters `x * r * a` and `b`
          have hz : x * (a * (b * rest)) = 0 := by simpa [mul_assoc] using hzero
          obtain ⟨r, hr⟩ := hS x hx a ha
          have hz' : x * r * (a * (b * rest)) = 0 := hsc _ _ hz r
          refine ih (some (x * r * a) :: some b :: t) ?_ ?_ (by simp) ?_
          · simp only [List.countP_cons, List.length_cons] at hle ⊢
            simp only [Option.isNone_some, Bool.false_eq_true, ite_false, Option.isNone_none,
              ite_true] at hle ⊢
            omega
          · intro o ho s hs
            rcases List.mem_cons.mp ho with rfl | ho'
            · exact Option.some.inj hs ▸ hr
            · rcases List.mem_cons.mp ho' with rfl | ho''
              · exact Option.some.inj hs ▸ hb
              · exact hvt o ho'' s hs
          · simpa [mul_assoc] using hz'

end T195

variable {R : Type*} [Ring R]

open T195 in
/-- DART `LOG_000195`: *"ring is semicommutative ===> ring is 2-primal."*

Both properties are recorded by DART with side code `0` and are `SymmetricRingProperty`s here
(`P32` semicommutative, `P34` 2-primal in the "every minimal prime is completely prime" form), so
the statement needs no `.left`/`.right` decoration. The rule is a genuine theorem — Shin,
*Prime ideals and sheaf representation of a pseudo symmetric ring*, Trans. AMS 184 (1973),
Prop. 1.11.

Proof: let `P` be a minimal prime with `a * b ∈ P`, and suppose `a ∉ P` and `b ∉ P`. The
complement `S = Pᶜ` is then an m-system containing `a` and `b` but not `a * b` nor `0`. The
multiplicative closure `N` of `S ∪ {a * b}` is an m-system containing `S`, and by
`wordProd_ne_zero` (the semicommutative descent, proved above) `0 ∉ N`; minimality of `P` then
forces `N ⊆ S` (`subset_compl_of_isMinimalPrimeIdeal`), contradicting `a * b ∈ N \ S`.

`subset_compl_of_isMinimalPrimeIdeal` (in `DartLean.Slop.Radicals.MSystem`) — a minimal prime
    absorbs every
`0`-free m-system above its complement — is shared noncommutative prime-ideal theory. -/
@[dart_ring_theorem]
theorem T195 : P32 R → P34 R := by
  dsimp [P32, P34]
  intro hsc P hP
  refine ⟨fun htop => hP.1.1 ((TwoSidedIdeal.one_mem_iff P).mp ?_), fun {a b} hab => ?_⟩
  · rw [← TwoSidedIdeal.mem_asIdeal, htop]; trivial
  replace hab : a * b ∈ P := hab
  by_contra hcon
  push Not at hcon
  obtain ⟨ha, hb⟩ := hcon
  have hS : IsMSystem {x : R | x ∉ P} := isMSystem_compl hP.1
  have h0 : (0 : R) ∉ {x : R | x ∉ P} := by
    simp only [Set.mem_ofPred_eq, not_not]
    exact TwoSidedIdeal.zero_mem P
  have hne : ∀ (l : List (Option R)), l ≠ [] → ValidWord {x : R | x ∉ P} l →
      wordProd (a * b) l ≠ 0 := fun l hl hv =>
    wordProd_ne_zero hsc hS h0 ha hb _ l le_rfl hv hl
  have h0N : (0 : R) ∉ wordSet (a * b) {x : R | x ∉ P} := by
    rintro ⟨l, hl, hv, hval⟩
    exact hne l hl hv hval
  have hsub := subset_compl_of_isMinimalPrimeIdeal hP (isMSystem_wordSet (a * b) _) h0N
    (subset_wordSet (a * b) _)
  exact hsub (self_mem_wordSet (a * b) _) hab

end DartLean
