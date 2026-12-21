/-
Copyright (c) 2026 Christian Rolando. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Rolando
-/
/- Modified for Lean Pool. The upstream source is MIT-licensed.
The original MIT copyright and permission notice is reproduced in LeanPool/SturmianEnergy.lean.
-/
module

public import LeanPool.SturmianEnergy.Words
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Find

/-!
# Sturmian energy — Autonomous classification of binary singular words

This module proves, completely autonomously (without assuming De Luca–Edson–Zamboni's
Theorem 3 as an external axiom or hypothesis), that every binary singular word `x`
of length `s` with `r ≥ 2` occurrences of `a` starting and ending with `a` satisfies
`setOfWord x = AStar s r ∨ setOfWord x = R s (AStar s r)`.

Proof outline:
1. Define the word order `wordLt` (`a < b`, proper extension `<` proper prefix)
   and the singularity predicate `IsSingular`.
2. Show `IsSingular x → IsSingular x.reverse`.
3. Show `IsSingular x → IsBalanced x` (minimal-length counterexample gives disjoint
   `a p a` and `b p b`, contradicting singularity on both cases `p < p^R` and `p^R ≤ p`).
4. Show `IsSingular x → x[0] = a →` every factor of `x[0..s-2]` of length `L` has at most
   `countA (x.take L)` occurrences of `a` (Property A).
5. Show `IsBalanced x → x[0] = a → x[s-1] = a → ¬ wordLt x x.reverse →`
   `countA (x.take L) ≤ countA (x.drop (s - L))` (Property B).
6. Average cyclic factor `a`-counts on `W = x.take (s - 1) ++ [b]` to deduce
   `countA (x.take L) = (L * (r - 1) + s - 1) / s` for all `1 ≤ L ≤ s - 1`.
7. Deduce `setOfWord x = AStar s r` when `¬ wordLt x x.reverse`, hence
   `setOfWord x = AStar s r ∨ setOfWord x = R s (AStar s r)` in general.
-/

@[expose] public section

namespace SturmianEnergy

/-! ### 1. Word order and singularity -/

/-- Lexicographic order on binary words with `a < b` and proper extension `<` proper prefix. -/
def wordLt : Word → Word → Prop
  | [], [] => False
  | _ :: _, [] => True
  | [], _ :: _ => False
  | c1 :: u, c2 :: w => if c1 = c2 then wordLt u w else c1 = Letter.a

lemma wordLt_irrefl (u : Word) : ¬ wordLt u u := by
  induction u with
  | nil => simp [wordLt]
  | cons c u ih => simp [wordLt, ih]

lemma wordLt_asymm {u w : Word} : wordLt u w → ¬ wordLt w u := by
  induction u generalizing w with
  | nil =>
    cases w with
    | nil => simp [wordLt]
    | cons _ _ => simp [wordLt]
  | cons c1 u ih =>
    cases w with
    | nil => simp [wordLt]
    | cons c2 w =>
      simp only [wordLt]
      by_cases h : c1 = c2
      · subst h; simp only [↓reduceIte]; exact ih
      · have h' : c2 ≠ c1 := Ne.symm h
        simp only [h, h', ↓reduceIte]
        cases c1 <;> cases c2 <;> simp at h ⊢

lemma wordLt_ne {u w : Word} (h : wordLt u w) : u ≠ w := by
  intro heq; subst heq; exact wordLt_irrefl u h

lemma wordLt_trichotomy (u w : Word) : wordLt u w ∨ u = w ∨ wordLt w u := by
  induction u generalizing w with
  | nil =>
    cases w with
    | nil => exact Or.inr (Or.inl rfl)
    | cons _ _ => exact Or.inr (Or.inr trivial)
  | cons c1 u ih =>
    cases w with
    | nil => exact Or.inl trivial
    | cons c2 w =>
      by_cases h : c1 = c2
      · subst h
        rcases ih w with hlt | rfl | hgt
        · exact Or.inl (by simp [wordLt, hlt])
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (by simp [wordLt, hgt]))
      · cases c1 <;> cases c2
        · exact absurd rfl h
        · exact Or.inl (by simp [wordLt])
        · exact Or.inr (Or.inr (by simp [wordLt]))
        · exact absurd rfl h

lemma wordLt_append_left (p u w : Word) : wordLt (p ++ u) (p ++ w) ↔ wordLt u w := by
  induction p with
  | nil => simp
  | cons c p ih => simp [wordLt, ih]

lemma wordLt_of_eq_len_append {p1 p2 s1 s2 : Word}
    (hlen : p1.length = p2.length) (h : wordLt p1 p2) :
    wordLt (p1 ++ s1) (p2 ++ s2) := by
  induction p1 generalizing p2 with
  | nil =>
    cases p2 with
    | nil => exact False.elim h
    | cons _ _ => simp at hlen
  | cons c1 p1 ih =>
    cases p2 with
    | nil => simp at hlen
    | cons c2 p2 =>
      simp only [List.cons_append, wordLt] at h ⊢
      by_cases hc : c1 = c2
      · simp only [hc, ↓reduceIte] at h ⊢
        exact ih (by simpa using hlen) h
      · simp only [hc, ↓reduceIte] at h ⊢
        exact h

lemma wordLt_nonempty_nil {w : Word} (hw : w ≠ []) : wordLt w [] := by
  cases w with
  | nil => exact absurd rfl hw
  | cons _ _ => trivial

/-- Singularity condition (De Luca–Edson–Zamboni, Definition 2.1):
for every factorization `x = u^R ++ v ++ w` with `v ≠ []`, `u ≠ w`, `v ≠ v^R`,
we have `v < v^R ↔ w < u`. -/
def IsSingular (x : Word) : Prop :=
  ∀ u v w : Word, x = u.reverse ++ v ++ w → v ≠ [] → u ≠ w → v ≠ v.reverse →
    (wordLt v v.reverse ↔ wordLt w u)

lemma IsSingular.reverse {x : Word} (hx : IsSingular x) : IsSingular x.reverse := by
  intro u v w hfac hv huw hvv
  have hx' : x = w.reverse ++ v.reverse ++ u := by
    have h := congrArg List.reverse hfac
    simpa [List.append_assoc] using h
  have h1 := hx w v.reverse u hx'
    (by intro h; apply hv; simpa using congrArg List.reverse h)
    huw.symm
    (by intro h; apply hvv; simpa using h.symm)
  simp only [List.reverse_reverse] at h1
  -- h1 : wordLt v.reverse v ↔ wordLt u w
  constructor
  · intro hlt
    rcases wordLt_trichotomy w u with hwu | rfl | huw_lt
    · exact hwu
    · exact absurd rfl huw
    · exfalso
      have hvr : wordLt v.reverse v := h1.mpr huw_lt
      exact wordLt_asymm hlt hvr
  · intro hwu
    rcases wordLt_trichotomy v v.reverse with hlt | heq | hgt
    · exact hlt
    · exact absurd heq hvv
    · exfalso
      have huw_lt : wordLt u w := h1.mp hgt
      exact wordLt_asymm hwu huw_lt

/-! ### 2. Slices and balancedness -/

/-- Factor of `x` starting at index `i` of length `L`. -/
def slice (x : Word) (i L : ℕ) : Word :=
  (x.drop i).take L

lemma slice_length {x : Word} {i L : ℕ} (h : i + L ≤ x.length) :
    (slice x i L).length = L := by
  simp only [slice, List.length_take, List.length_drop]
  omega

lemma slice_getElem {x : Word} {i L k : ℕ} (hk : k < L) (h : i + L ≤ x.length) :
    (slice x i L)[k]'(by rw [slice_length h]; exact hk) = x[i + k]'(by omega) := by
  simp [slice]

lemma slice_zero (x : Word) (L : ℕ) : slice x 0 L = x.take L := by
  simp [slice]

lemma slice_nil (x : Word) (i : ℕ) : slice x i 0 = [] := by
  simp [slice]

lemma slice_add (x : Word) (i L1 L2 : ℕ) :
    slice x i (L1 + L2) = slice x i L1 ++ slice x (i + L1) L2 := by
  simp only [slice, List.take_add, List.drop_drop]

lemma countA_slice_add (x : Word) (i L1 L2 : ℕ) :
    countA (slice x i (L1 + L2)) = countA (slice x i L1) + countA (slice x (i + L1) L2) := by
  rw [slice_add, countA_append]

private theorem countA_slice_split_first (x : Word) (i : ℕ) {length : ℕ} (h : 1 ≤ length) :
    countA (slice x i length) =
      countA (slice x i 1) + countA (slice x (i + 1) (length - 1)) := by
  simpa only [Nat.add_sub_of_le h] using countA_slice_add x i 1 (length - 1)

private theorem countA_slice_split_last (x : Word) (i : ℕ) {length : ℕ} (h : 1 ≤ length) :
    countA (slice x i length) =
      countA (slice x i (length - 1)) + countA (slice x (i + (length - 1)) 1) := by
  simpa only [Nat.sub_add_cancel h] using countA_slice_add x i (length - 1) 1

lemma slice_one {x : Word} {i : ℕ} (hi : i < x.length) :
    slice x i 1 = [x[i]] := by
  apply List.ext_getElem
  · rw [slice_length (by omega)]; simp
  · intro k h1 h2
    have hk : k = 0 := Nat.lt_one_iff.mp (by simpa only [List.length_singleton] using h2)
    subst hk
    rw [slice_getElem (by omega) (by omega)]
    simp

lemma countA_slice_one {x : Word} {i : ℕ} (hi : i < x.length) :
    countA (slice x i 1) = if x[i] = Letter.a then 1 else 0 := by
  rw [slice_one hi]
  cases x[i] <;> simp [countA]

lemma countA_slice_one_le (x : Word) (i : ℕ) : countA (slice x i 1) ≤ 1 := by
  have := countA_le_length (slice x i 1)
  have hlen : (slice x i 1).length ≤ 1 := by simp [slice]
  omega

lemma slice_reverse {x : Word} {i L : ℕ} (h : i + L ≤ x.length) :
    (slice x i L).reverse = slice x.reverse (x.length - (i + L)) L := by
  apply List.ext_getElem
  · rw [List.length_reverse, slice_length h, slice_length (by simp; omega)]
  · intro k h1 h2
    have hk : k < L := by rw [List.length_reverse, slice_length h] at h1; exact h1
    rw [List.getElem_reverse]
    have hlen : (slice x i L).length = L := slice_length h
    simp only [hlen]
    rw [slice_getElem (by omega) h]
    rw [slice_getElem hk (by simp; omega)]
    rw [List.getElem_reverse]
    congr 1
    omega

lemma word_decomp_slice {x : Word} {i L : ℕ} (h : i + L ≤ x.length) :
    x = x.take i ++ slice x i L ++ x.drop (i + L) := by
  apply List.ext_getElem
  · simp [slice_length h]; omega
  · intro k h1 h2
    by_cases hlt1 : k < i
    · rw [List.getElem_append_left (by simp [slice_length h]; omega)]
      rw [List.getElem_append_left (by simp; omega)]
      simp
    · by_cases hlt2 : k < i + L
      · rw [List.getElem_append_left (by simp [slice_length h]; omega)]
        rw [List.getElem_append_right (by simp; omega)]
        have hlen : (x.take i).length = i := by simp; omega
        simp only [hlen]
        rw [slice_getElem (by omega) h]
        congr 1; omega
      · rw [List.getElem_append_right (by simp [slice_length h]; omega)]
        have hlen : (x.take i ++ slice x i L).length = i + L := by simp [slice_length h]; omega
        simp only [hlen, List.getElem_drop]
        congr 1; omega

lemma word_decomp_two_disjoint {x : Word} {i j L : ℕ}
    (hij : i + L ≤ j) (hj : j + L ≤ x.length) :
    x = x.take i ++ slice x i L ++ slice x (i + L) (j - (i + L)) ++
      slice x j L ++ x.drop (j + L) := by
  have h1 : x = x.take i ++ slice x i L ++ x.drop (i + L) := word_decomp_slice (by omega)
  have h2 : x.drop (i + L) = slice x (i + L) (j - (i + L)) ++ slice x j L ++ x.drop (j + L) := by
    have ha := word_decomp_slice (x := x.drop (i + L)) (i := j - (i + L)) (L := L) (by simp; omega)
    have htake : (x.drop (i + L)).take (j - (i + L)) = slice x (i + L) (j - (i + L)) := rfl
    have hmid : slice (x.drop (i + L)) (j - (i + L)) L = slice x j L := by
      simp only [slice, List.drop_drop]
      congr 2; omega
    have hdrop : (x.drop (i + L)).drop (j - (i + L) + L) = x.drop (j + L) := by
      rw [List.drop_drop]; congr 1; omega
    rw [htake, hmid, hdrop] at ha
    exact ha
  conv_lhs => rw [h1, h2]
  simp [List.append_assoc]

/-- A binary word is balanced if any two factors of equal length differ in `countA` by at most 1. -/
def IsBalanced (x : Word) : Prop :=
  ∀ i j L : ℕ, i + L ≤ x.length → j + L ≤ x.length →
    countA (slice x i L) ≤ countA (slice x j L) + 1

lemma exists_first_diff {p1 p2 : Word} (hlen : p1.length = p2.length) (hne : p1 ≠ p2) :
    ∃ k, ∃ h1 : k < p1.length, ∃ h2 : k < p2.length,
      (∀ t (ht1 : t < k), p1[t]'(by omega) = p2[t]'(by omega)) ∧ p1[k]'h1 ≠ p2[k]'h2 := by
  classical
  have hex : ∃ k, ∃ h1 : k < p1.length, p1[k]'h1 ≠ p2[k]'(by omega) := by
    by_contra hall
    push Not at hall
    apply hne
    exact List.ext_getElem hlen (fun k h1 h2 => hall k h1)
  let k := Nat.find hex
  have hk := Nat.find_spec hex
  rcases hk with ⟨h1, hne_k⟩
  refine ⟨k, h1, by omega, ?_, hne_k⟩
  intro t ht
  by_contra hnt
  have hge := Nat.find_min' hex ⟨by omega, hnt⟩
  omega

/-! ### 3. Lemma 1: Singularity implies Balancedness -/

/-- Helper contradiction from disjoint `a p a` and `b p b` in a singular word. -/
lemma singular_no_disjoint_apa_bpb {x : Word} (hx : IsSingular x)
    {r1 p q r2 : Word}
    (hfac : x = r1 ++ [.a] ++ p ++ [.a] ++ q ++ [.b] ++ p ++ [.b] ++ r2) :
    False := by
  by_cases hp : wordLt p p.reverse
  · let u := Letter.a :: r1.reverse
    let v := p ++ [Letter.a] ++ q ++ [Letter.b] ++ p
    let w := Letter.b :: r2
    have hdecomp : x = u.reverse ++ v ++ w := by
      simp only [u, v, w, List.reverse_cons, List.reverse_reverse, hfac, List.append_assoc,
        List.cons_append, List.nil_append]
    have hv_ne : v ≠ [] := by simp [v]
    have huw : wordLt u w := by simp [u, w, wordLt]
    have hv_rev :
        v.reverse = p.reverse ++ ([Letter.b] ++ q.reverse ++ [Letter.a] ++ p.reverse) := by
      simp [v, List.append_assoc]
    have hv_eq : v = p ++ ([Letter.a] ++ q ++ [Letter.b] ++ p) := by
      simp [v, List.append_assoc]
    have hv_lt : wordLt v v.reverse := by
      rw [hv_rev, hv_eq]
      exact wordLt_of_eq_len_append (by simp) hp
    have hsing := hx u v w hdecomp hv_ne (wordLt_ne huw) (wordLt_ne hv_lt)
    exact wordLt_asymm huw (hsing.mp hv_lt)
  · let u := p.reverse ++ (Letter.a :: r1.reverse)
    let v := Letter.a :: (q ++ [Letter.b])
    let w := p ++ (Letter.b :: r2)
    have hdecomp : x = u.reverse ++ v ++ w := by
      simp only [u, v, w, List.reverse_append, List.reverse_cons, List.reverse_reverse, hfac,
        List.append_assoc, List.cons_append, List.nil_append]
    have hv_ne : v ≠ [] := by simp [v]
    have huw : wordLt u w := by
      rcases wordLt_trichotomy p p.reverse with hlt | heq | hgt
      · exact absurd hlt hp
      · change wordLt (p.reverse ++ (Letter.a :: r1.reverse)) (p ++ (Letter.b :: r2))
        rw [← heq, wordLt_append_left]
        simp [wordLt]
      · exact wordLt_of_eq_len_append (by simp) hgt
    have hv_rev : v.reverse = Letter.b :: (q.reverse ++ [Letter.a]) := by
      simp [v]
    have hv_lt : wordLt v v.reverse := by
      rw [hv_rev]
      simp [v, wordLt]
    have hsing := hx u v w hdecomp hv_ne (wordLt_ne huw) (wordLt_ne hv_lt)
    exact wordLt_asymm huw (hsing.mp hv_lt)

/-- In a shortest pair violating balance, the excess factor begins and ends in `a`,
while the other factor begins and ends in `b`. -/
private theorem minimal_unbalanced_endpoints {x : Word} {i j L : ℕ}
    (hi : i + L ≤ x.length) (hj : j + L ≤ x.length)
    (hdiff : countA (slice x j L) + 2 ≤ countA (slice x i L)) (hL2 : 2 ≤ L)
    (hL_min : ∀ L' < L, ∀ i' j', i' + L' ≤ x.length → j' + L' ≤ x.length →
      countA (slice x i' L') ≤ countA (slice x j' L') + 1) :
    x[i]'(by omega) = Letter.a ∧ x[j]'(by omega) = Letter.b ∧
      x[i + (L - 1)]'(by omega) = Letter.a ∧ x[j + (L - 1)]'(by omega) = Letter.b := by
  classical
  have hi_head : x[i]'(by omega) = Letter.a := by
    by_contra hne
    have h0 : countA (slice x i 1) = 0 := by rw [countA_slice_one (by omega)]; simp [hne]
    have h1j : countA (slice x j 1) ≤ 1 := countA_slice_one_le x j
    have hsp_i := countA_slice_split_first x i (show 1 ≤ L by omega)
    have hsp_j := countA_slice_split_first x j (show 1 ≤ L by omega)
    have hmin := hL_min (L - 1) (by omega) (i + 1) (j + 1) (by omega) (by omega)
    omega
  have hj_head : x[j]'(by omega) = Letter.b := by
    by_contra hne
    have hjb : x[j]'(by omega) = Letter.a := by
      cases h : x[j]'(by omega)
      · rfl
      · exact absurd h hne
    have h1 : countA (slice x j 1) = 1 := by rw [countA_slice_one (by omega)]; simp [hjb]
    have h1i : countA (slice x i 1) ≤ 1 := countA_slice_one_le x i
    have hsp_i := countA_slice_split_first x i (show 1 ≤ L by omega)
    have hsp_j := countA_slice_split_first x j (show 1 ≤ L by omega)
    have hmin := hL_min (L - 1) (by omega) (i + 1) (j + 1) (by omega) (by omega)
    omega
  have hi_last : x[i + (L - 1)]'(by omega) = Letter.a := by
    by_contra hne
    have h0 : countA (slice x (i + (L - 1)) 1) = 0 := by
      rw [countA_slice_one (by omega)]; simp [hne]
    have h1j : countA (slice x (j + (L - 1)) 1) ≤ 1 := countA_slice_one_le x (j + (L - 1))
    have hsp_i := countA_slice_split_last x i (show 1 ≤ L by omega)
    have hsp_j := countA_slice_split_last x j (show 1 ≤ L by omega)
    have hmin := hL_min (L - 1) (by omega) i j (by omega) (by omega)
    omega
  have hj_last : x[j + (L - 1)]'(by omega) = Letter.b := by
    by_contra hne
    have hjb : x[j + (L - 1)]'(by omega) = Letter.a := by
      cases h : x[j + (L - 1)]'(by omega)
      · rfl
      · exact absurd h hne
    have h1 : countA (slice x (j + (L - 1)) 1) = 1 := by
      rw [countA_slice_one (by omega)]; simp [hjb]
    have h1i : countA (slice x (i + (L - 1)) 1) ≤ 1 := countA_slice_one_le x (i + (L - 1))
    have hsp_i := countA_slice_split_last x i (show 1 ≤ L by omega)
    have hsp_j := countA_slice_split_last x j (show 1 ≤ L by omega)
    have hmin := hL_min (L - 1) (by omega) i j (by omega) (by omega)
    omega
  exact ⟨hi_head, hj_head, hi_last, hj_last⟩

/-- **Lemma 1:** Every binary singular word is balanced. -/
theorem isSingular_implies_isBalanced {x : Word} (hx : IsSingular x) : IsBalanced x := by
  classical
  by_contra hunbal
  unfold IsBalanced at hunbal
  push Not at hunbal
  have hex : ∃ L, ∃ i j, i + L ≤ x.length ∧ j + L ≤ x.length ∧
      countA (slice x j L) + 2 ≤ countA (slice x i L) := by
    rcases hunbal with ⟨i, j, L, hi, hj, hlt⟩
    exact ⟨L, i, j, hi, hj, by omega⟩
  have hL_spec := Nat.find_spec hex
  have hL_min_raw : ∀ L' < Nat.find hex, ∀ i' j', i' + L' ≤ x.length → j' + L' ≤ x.length →
      countA (slice x i' L') ≤ countA (slice x j' L') + 1 := by
    intro L' hlt i' j' hi' hj'
    by_contra hbad
    exact Nat.find_min hex hlt ⟨i', j', hi', hj', by omega⟩
  generalize Nat.find hex = L at hL_spec hL_min_raw
  have hL_min := hL_min_raw
  rcases hL_spec with ⟨i, j, hi, hj, hdiff⟩
  have hL2 : 2 ≤ L := by
    have := countA_le_length (slice x i L)
    rw [slice_length hi] at this
    omega
  obtain ⟨hi_head, hj_head, hi_last, hj_last⟩ :=
    minimal_unbalanced_endpoints hi hj hdiff hL2 hL_min
  set p1 := slice x (i + 1) (L - 2)
  set p2 := slice x (j + 1) (L - 2)
  have hp1_len : p1.length = L - 2 := slice_length (by omega)
  have hp2_len : p2.length = L - 2 := slice_length (by omega)
  have hp_eq : p1 = p2 := by
    by_contra hne
    rcases exists_first_diff (by omega : p1.length = p2.length) hne with ⟨k, hk1, hk2, hpre, hneq⟩
    have hk : k < L - 2 := by omega
    have hpre_eq : slice x (i + 1) k = slice x (j + 1) k := by
      apply List.ext_getElem
      · rw [slice_length (by omega), slice_length (by omega)]
      · intro t ht1 ht2
        have ht : t < k := by rw [slice_length (by omega)] at ht1; exact ht1
        have hpt := hpre t ht
        simp only [p1, p2] at hpt
        rw [slice_getElem (by omega) (by omega), slice_getElem (by omega) (by omega)] at hpt
        rw [slice_getElem ht (by omega), slice_getElem ht (by omega)]
        exact hpt
    have hxi_k : p1[k]'hk1 = x[i + 1 + k]'(by omega) := slice_getElem hk (by omega)
    have hxj_k : p2[k]'hk2 = x[j + 1 + k]'(by omega) := slice_getElem hk (by omega)
    rw [hxi_k, hxj_k] at hneq
    cases hck1 : x[i + 1 + k]'(by omega) <;> cases hck2 : x[j + 1 + k]'(by omega)
    · exact hneq (by rw [hck1, hck2])
    · have hci : countA (slice x i (k + 2)) =
          countA (slice x i 1) + countA (slice x (i + 1) k) + countA (slice x (i + 1 + k) 1) := by
        have h1 : countA (slice x i (1 + k)) = countA (slice x i 1) + countA (slice x (i + 1) k) :=
          countA_slice_add x i 1 k
        have h2 : countA (slice x i ((1 + k) + 1)) =
            countA (slice x i (1 + k)) + countA (slice x (i + (1 + k)) 1) :=
          countA_slice_add x i (1 + k) 1
        have heq1 : (1 + k) + 1 = k + 2 := by omega
        have heq2 : i + (1 + k) = i + 1 + k := by omega
        rw [heq1, heq2] at h2
        omega
      have hcj : countA (slice x j (k + 2)) =
          countA (slice x j 1) + countA (slice x (j + 1) k) + countA (slice x (j + 1 + k) 1) := by
        have h1 : countA (slice x j (1 + k)) = countA (slice x j 1) + countA (slice x (j + 1) k) :=
          countA_slice_add x j 1 k
        have h2 : countA (slice x j ((1 + k) + 1)) =
            countA (slice x j (1 + k)) + countA (slice x (j + (1 + k)) 1) :=
          countA_slice_add x j (1 + k) 1
        have heq1 : (1 + k) + 1 = k + 2 := by omega
        have heq2 : j + (1 + k) = j + 1 + k := by omega
        rw [heq1, heq2] at h2
        omega
      rw [countA_slice_one (by omega), countA_slice_one (by omega), hi_head, hck1] at hci
      rw [countA_slice_one (by omega), countA_slice_one (by omega), hj_head, hck2] at hcj
      rw [hpre_eq] at hci
      have hmin := hL_min (k + 2) (by omega) i j (by omega) (by omega)
      simp at hci hcj
      omega
    · have hci : countA (slice x i (k + 2)) =
          countA (slice x i 1) + countA (slice x (i + 1) k) + countA (slice x (i + 1 + k) 1) := by
        have h1 := countA_slice_add x i 1 k
        have h2 := countA_slice_add x i (1 + k) 1
        have heq1 : (1 + k) + 1 = k + 2 := by omega
        have heq2 : i + (1 + k) = i + 1 + k := by omega
        rw [heq1, heq2] at h2
        omega
      have hcj : countA (slice x j (k + 2)) =
          countA (slice x j 1) + countA (slice x (j + 1) k) + countA (slice x (j + 1 + k) 1) := by
        have h1 := countA_slice_add x j 1 k
        have h2 := countA_slice_add x j (1 + k) 1
        have heq1 : (1 + k) + 1 = k + 2 := by omega
        have heq2 : j + (1 + k) = j + 1 + k := by omega
        rw [heq1, heq2] at h2
        omega
      rw [countA_slice_one (by omega), countA_slice_one (by omega), hi_head, hck1] at hci
      rw [countA_slice_one (by omega), countA_slice_one (by omega), hj_head, hck2] at hcj
      rw [hpre_eq] at hci
      simp at hci hcj
      have htot_i : countA (slice x i L) =
          countA (slice x i (k + 2)) + countA (slice x (i + (k + 2)) (L - (k + 2))) := by
        have heq : (k + 2) + (L - (k + 2)) = L := by omega
        rw [← countA_slice_add, heq]
      have htot_j : countA (slice x j L) =
          countA (slice x j (k + 2)) + countA (slice x (j + (k + 2)) (L - (k + 2))) := by
        have heq : (k + 2) + (L - (k + 2)) = L := by omega
        rw [← countA_slice_add, heq]
      have hmin := hL_min (L - (k + 2)) (by omega) (i + (k + 2)) (j + (k + 2)) (by omega) (by omega)
      omega
    · exact hneq (by rw [hck1, hck2])
  have hdisj : i + L ≤ j ∨ j + L ≤ i := by
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hlt1, hlt2⟩
    by_cases hij : i ≤ j
    · have hij_lt : i < j := by
        by_contra heq
        have : i = j := by omega
        subst this
        omega
      have hsp_i : countA (slice x i L) =
          countA (slice x i (j - i)) + countA (slice x j (i + L - j)) := by
        have h := countA_slice_add x i (j - i) (i + L - j)
        have h1 : (j - i) + (i + L - j) = L := by omega
        have h2 : i + (j - i) = j := by omega
        rw [h1, h2] at h
        exact h
      have hsp_j : countA (slice x j L) =
          countA (slice x j (i + L - j)) + countA (slice x (i + L) (j - i)) := by
        have h := countA_slice_add x j (i + L - j) (j - i)
        have h1 : (i + L - j) + (j - i) = L := by omega
        have h2 : j + (i + L - j) = i + L := by omega
        rw [h1, h2] at h
        exact h
      have hmin := hL_min (j - i) (by omega) i (i + L) (by omega) (by omega)
      omega
    · have hji_lt : j < i := by omega
      have hsp_j : countA (slice x j L) =
          countA (slice x j (i - j)) + countA (slice x i (j + L - i)) := by
        have h := countA_slice_add x j (i - j) (j + L - i)
        have h1 : (i - j) + (j + L - i) = L := by omega
        have h2 : j + (i - j) = i := by omega
        rw [h1, h2] at h
        exact h
      have hsp_i : countA (slice x i L) =
          countA (slice x i (j + L - i)) + countA (slice x (j + L) (i - j)) := by
        have h := countA_slice_add x i (j + L - i) (i - j)
        have h1 : (j + L - i) + (i - j) = L := by omega
        have h2 : i + (j + L - i) = j + L := by omega
        rw [h1, h2] at h
        exact h
      have hmin := hL_min (i - j) (by omega) (j + L) j (by omega) (by omega)
      omega
  have hsi : slice x i L = [Letter.a] ++ p1 ++ [Letter.a] := by
    have h1 := slice_add x i 1 (L - 2)
    have h2 := slice_add x i (1 + (L - 2)) 1
    have heq1 : (1 + (L - 2)) + 1 = L := by omega
    have heq2 : i + (1 + (L - 2)) = i + (L - 1) := by omega
    rw [heq1, heq2, h1, slice_one (by omega), slice_one (by omega), hi_head, hi_last] at h2
    exact h2
  have hsj : slice x j L = [Letter.b] ++ p1 ++ [Letter.b] := by
    have h1 := slice_add x j 1 (L - 2)
    have h2 := slice_add x j (1 + (L - 2)) 1
    have heq1 : (1 + (L - 2)) + 1 = L := by omega
    have heq2 : j + (1 + (L - 2)) = j + (L - 1) := by omega
    rw [heq1, heq2, h1, slice_one (by omega), slice_one (by omega), hj_head, hj_last] at h2
    change slice x j L = [Letter.b] ++ p2 ++ [Letter.b] at h2
    rw [← hp_eq] at h2
    exact h2
  rcases hdisj with hij | hji
  · have hdec := word_decomp_two_disjoint hij hj
    rw [hsi, hsj] at hdec
    exact singular_no_disjoint_apa_bpb hx (by simpa [List.append_assoc] using hdec)
  · have hdec := word_decomp_two_disjoint hji hi
    rw [hsi, hsj] at hdec
    have hrev := congrArg List.reverse hdec
    have hrev' : x.reverse =
        (x.drop (i + L)).reverse ++ [Letter.a] ++ p1.reverse ++ [Letter.a] ++
        (slice x (j + L) (i - (j + L))).reverse ++ [Letter.b] ++ p1.reverse ++ [Letter.b] ++
        (x.take j).reverse := by
      simpa [List.append_assoc] using hrev
    exact singular_no_disjoint_apa_bpb hx.reverse hrev'

/-! ### 4. Lemma 2 (Property A): Prefix maximality in `x[0..s-2]` -/

/-- Helper contradiction from `x = (a p b) ++ q ++ (a p a) ++ r` with `r ≠ []` in a singular
word. -/
lemma singular_no_prefix_apb_apa {x : Word} (hx : IsSingular x)
    {p q r : Word} (hr : r ≠ [])
    (hfac : x = [.a] ++ p ++ [.b] ++ q ++ [.a] ++ p ++ [.a] ++ r) :
    False := by
  by_cases hp : wordLt p p.reverse
  · let u := p.reverse ++ [Letter.a]
    let v := Letter.b :: (q ++ [Letter.a])
    let w := p ++ (Letter.a :: r)
    have hdecomp : x = u.reverse ++ v ++ w := by
      simp only [u, v, w, List.reverse_append, List.reverse_singleton, List.reverse_reverse, hfac,
        List.append_assoc, List.cons_append, List.nil_append]
    have hv_ne : v ≠ [] := by simp [v]
    have hwu : wordLt w u := wordLt_of_eq_len_append (by simp) hp
    have hv_rev : v.reverse = Letter.a :: (q.reverse ++ [Letter.b]) := by
      simp [v]
    have hv_gt : wordLt v.reverse v := by
      rw [hv_rev]
      simp [v, wordLt]
    have hsing := hx u v w hdecomp hv_ne (wordLt_ne hwu).symm (wordLt_ne hv_gt).symm
    exact wordLt_asymm (hsing.mpr hwu) hv_gt
  · let u : Word := []
    let v := [Letter.a] ++ p ++ [Letter.b] ++ q ++ [Letter.a] ++ p ++ [Letter.a]
    let w := r
    have hdecomp : x = u.reverse ++ v ++ w := by
      simp only [u, v, w, hfac, List.reverse_nil, List.nil_append, List.append_assoc]
    have hv_ne : v ≠ [] := by simp [v]
    have hwu : wordLt w u := wordLt_nonempty_nil hr
    have hv_eq : v = Letter.a :: (p ++ ([Letter.b] ++ q ++ [Letter.a] ++ p ++ [Letter.a])) := by
      simp [v, List.append_assoc]
    have hv_rev : v.reverse =
        Letter.a :: (p.reverse ++
          ([Letter.a] ++ q.reverse ++ [Letter.b] ++ p.reverse ++ [Letter.a])) := by
      simp [v, List.append_assoc]
    have hv_gt : wordLt v.reverse v := by
      rw [hv_rev, hv_eq]
      simp only [wordLt, ↓reduceIte]
      rcases wordLt_trichotomy p p.reverse with hlt | heq | hgt
      · exact absurd hlt hp
      · rw [← heq, wordLt_append_left]
        simp [wordLt]
      · exact wordLt_of_eq_len_append (by simp) hgt
    have hsing := hx u v w hdecomp hv_ne (wordLt_ne hwu).symm (wordLt_ne hv_gt).symm
    exact wordLt_asymm (hsing.mpr hwu) hv_gt

/-- **Lemma 2 (Property A):** In a singular word starting with `a`, the prefix of length `L`
maximizes `countA` among all factors of length `L` contained in `x[0..s-2]`. -/
theorem isSingular_prefix_max_in_init {x : Word} (hx : IsSingular x)
    (hx_len : 2 ≤ x.length) (hx0 : x[0]'(by omega) = Letter.a) :
    ∀ L i, 1 ≤ L → i + L ≤ x.length - 1 →
      countA (slice x i L) ≤ countA (slice x 0 L) := by
  classical
  have hbal := isSingular_implies_isBalanced hx
  by_contra hnot
  push Not at hnot
  have hex : ∃ L, 1 ≤ L ∧ ∃ i, i + L ≤ x.length - 1 ∧
      countA (slice x 0 L) < countA (slice x i L) := by
    rcases hnot with ⟨L, i, hL, hiL, hlt⟩
    exact ⟨L, hL, i, hiL, hlt⟩
  have hL_spec := Nat.find_spec hex
  have hL_min_raw : ∀ L', 1 ≤ L' → L' < Nat.find hex → ∀ i', i' + L' ≤ x.length - 1 →
      countA (slice x i' L') ≤ countA (slice x 0 L') := by
    intro L' hL'1 hlt i' hi'
    by_contra hbad
    exact Nat.find_min hex hlt ⟨hL'1, i', hi', by omega⟩
  generalize Nat.find hex = L at hL_spec hL_min_raw
  have hL_min := hL_min_raw
  rcases hL_spec with ⟨hL1, i, hiL, hlt⟩
  have hbal_L := hbal i 0 L (by omega) (by omega)
  have hcount_eq : countA (slice x i L) = countA (slice x 0 L) + 1 := by omega
  have hi_pos : 1 ≤ i := by
    by_contra h0
    have : i = 0 := by omega
    subst this; omega
  have hL2 : 2 ≤ L := by
    by_contra hlt2
    have hL_eq : L = 1 := by omega
    subst hL_eq
    have h0 : countA (slice x 0 1) = 1 := by rw [countA_slice_one (by omega)]; simp [hx0]
    have h1 : countA (slice x i 1) ≤ 1 := countA_slice_one_le x i
    omega
  have hmin_pred := hL_min (L - 1) (by omega) (by omega) i (by omega)
  have hsp0 : countA (slice x 0 L) = countA (slice x 0 (L - 1)) + countA (slice x (L - 1) 1) := by
    have h := countA_slice_add x 0 (L - 1) 1
    have heq : (L - 1) + 1 = L := by omega
    rw [heq, Nat.zero_add] at h
    exact h
  have hspi : countA (slice x i L) =
    countA (slice x i (L - 1)) + countA (slice x (i + (L - 1)) 1) := by
    have h := countA_slice_add x i (L - 1) 1
    have heq : (L - 1) + 1 = L := by omega
    rw [heq] at h
    exact h
  have hlast0 : x[L - 1]'(by omega) = Letter.b := by
    by_contra hne
    have ha : x[L - 1]'(by omega) = Letter.a := by
      cases h : x[L - 1]'(by omega)
      · rfl
      · exact absurd h hne
    have h1 : countA (slice x (L - 1) 1) = 1 := by rw [countA_slice_one (by omega)]; simp [ha]
    have h2 : countA (slice x (i + (L - 1)) 1) ≤ 1 := countA_slice_one_le x _
    omega
  have hlasti : x[i + (L - 1)]'(by omega) = Letter.a := by
    by_contra hne
    have h0 : countA (slice x (i + (L - 1)) 1) = 0 := by
      rw [countA_slice_one (by omega)]; simp [hne]
    omega
  have hheadi : x[i]'(by omega) = Letter.a := by
    by_contra hne
    have h0 : countA (slice x i 1) = 0 := by rw [countA_slice_one (by omega)]; simp [hne]
    have h1 : countA (slice x 0 1) = 1 := by rw [countA_slice_one (by omega)]; simp [hx0]
    have hsp0' : countA (slice x 0 L) = countA (slice x 0 1) + countA (slice x 1 (L - 1)) := by
      have h := countA_slice_add x 0 1 (L - 1)
      have heq : 1 + (L - 1) = L := by omega
      rw [heq, Nat.zero_add] at h; exact h
    have hspi' : countA (slice x i L) =
      countA (slice x i 1) + countA (slice x (i + 1) (L - 1)) := by
      have h := countA_slice_add x i 1 (L - 1)
      have heq : 1 + (L - 1) = L := by omega
      rw [heq] at h; exact h
    have hb := hbal (i + 1) 1 (L - 1) (by omega) (by omega)
    omega
  set p1 := slice x 1 (L - 2)
  set p2 := slice x (i + 1) (L - 2)
  have hp1_len : p1.length = L - 2 := slice_length (by omega)
  have hp2_len : p2.length = L - 2 := slice_length (by omega)
  have hp_eq : p1 = p2 := by
    by_contra hne
    rcases exists_first_diff (by omega : p1.length = p2.length) hne with ⟨k, hk1, hk2, hpre, hneq⟩
    have hk : k < L - 2 := by omega
    have hpre_eq : slice x 1 k = slice x (i + 1) k := by
      apply List.ext_getElem
      · rw [slice_length (by omega), slice_length (by omega)]
      · intro t ht1 ht2
        have ht : t < k := by rw [slice_length (by omega)] at ht1; exact ht1
        have hpt := hpre t ht
        simp only [p1, p2] at hpt
        rw [slice_getElem (by omega) (by omega), slice_getElem (by omega) (by omega)] at hpt
        rw [slice_getElem ht (by omega), slice_getElem ht (by omega)]
        exact hpt
    have h1k : p1[k]'hk1 = x[1 + k]'(by omega) := slice_getElem hk (by omega)
    have h2k : p2[k]'hk2 = x[i + 1 + k]'(by omega) := slice_getElem hk (by omega)
    rw [h1k, h2k] at hneq
    have hc0 : countA (slice x 0 (k + 2)) =
        countA (slice x 0 1) + countA (slice x 1 k) + countA (slice x (1 + k) 1) := by
      have ha := countA_slice_add x 0 1 k
      have hb := countA_slice_add x 0 (1 + k) 1
      have heq1 : (1 + k) + 1 = k + 2 := by omega
      rw [Nat.zero_add] at ha
      rw [heq1, Nat.zero_add] at hb
      omega
    have hci : countA (slice x i (k + 2)) =
        countA (slice x i 1) + countA (slice x (i + 1) k) + countA (slice x (i + 1 + k) 1) := by
      have ha := countA_slice_add x i 1 k
      have hb := countA_slice_add x i (1 + k) 1
      have heq1 : (1 + k) + 1 = k + 2 := by omega
      have heq2 : i + (1 + k) = i + 1 + k := by omega
      rw [heq1, heq2] at hb
      omega
    rw [countA_slice_one (by omega), countA_slice_one (by omega), hx0] at hc0
    rw [countA_slice_one (by omega), countA_slice_one (by omega), hheadi] at hci
    rw [hpre_eq] at hc0
    cases hck1 : x[1 + k]'(by omega) <;> cases hck2 : x[i + 1 + k]'(by omega)
    · exact hneq (by rw [hck1, hck2])
    · simp [hck1] at hc0
      simp [hck2] at hci
      have htot0 : countA (slice x 0 L) =
          countA (slice x 0 (k + 2)) + countA (slice x (k + 2) (L - (k + 2))) := by
        have h := countA_slice_add x 0 (k + 2) (L - (k + 2))
        have heq : (k + 2) + (L - (k + 2)) = L := by omega
        rw [heq, Nat.zero_add] at h; exact h
      have htoti : countA (slice x i L) =
          countA (slice x i (k + 2)) + countA (slice x (i + (k + 2)) (L - (k + 2))) := by
        have h := countA_slice_add x i (k + 2) (L - (k + 2))
        have heq : (k + 2) + (L - (k + 2)) = L := by omega
        rw [heq] at h; exact h
      have hb := hbal (i + (k + 2)) (k + 2) (L - (k + 2)) (by omega) (by omega)
      omega
    · simp [hck1] at hc0
      simp [hck2] at hci
      have hmin := hL_min (k + 2) (by omega) (by omega) i (by omega)
      omega
    · exact hneq (by rw [hck1, hck2])
  have hdisj : L ≤ i := by
    by_contra hlt_i
    push Not at hlt_i
    have hsp0' : countA (slice x 0 L) =
        countA (slice x 0 i) + countA (slice x i (L - i)) := by
      have h := countA_slice_add x 0 i (L - i)
      have heq : i + (L - i) = L := by omega
      rw [heq, Nat.zero_add] at h; exact h
    have hspi' : countA (slice x i L) =
        countA (slice x i (L - i)) + countA (slice x L i) := by
      have h := countA_slice_add x i (L - i) i
      have heq1 : (L - i) + i = L := by omega
      have heq2 : i + (L - i) = L := by omega
      rw [heq1, heq2] at h; exact h
    have hmin := hL_min i (by omega) hlt_i L (by omega)
    omega
  have hs0 : slice x 0 L = [Letter.a] ++ p1 ++ [Letter.b] := by
    have h1 := slice_add x 0 1 (L - 2)
    have h2 := slice_add x 0 (1 + (L - 2)) 1
    have heq1 : (1 + (L - 2)) + 1 = L := by omega
    have heq2 : 0 + (1 + (L - 2)) = L - 1 := by omega
    rw [heq1, heq2, h1, Nat.zero_add, slice_one (by omega), slice_one (by omega), hx0, hlast0] at h2
    exact h2
  have hsi : slice x i L = [Letter.a] ++ p1 ++ [Letter.a] := by
    have h1 := slice_add x i 1 (L - 2)
    have h2 := slice_add x i (1 + (L - 2)) 1
    have heq1 : (1 + (L - 2)) + 1 = L := by omega
    have heq2 : i + (1 + (L - 2)) = i + (L - 1) := by omega
    rw [heq1, heq2, h1, slice_one (by omega), slice_one (by omega), hheadi, hlasti] at h2
    change slice x i L = [Letter.a] ++ p2 ++ [Letter.a] at h2
    rw [← hp_eq] at h2
    exact h2
  have hdec := word_decomp_two_disjoint (x := x) (i := 0) (j := i) (L := L) (by omega) (by omega)
  rw [List.take_zero, List.nil_append, hs0, hsi] at hdec
  have hr_ne : x.drop (i + L) ≠ [] := by
    intro hnil
    have := congrArg List.length hnil
    simp at this
    omega
  exact singular_no_prefix_apb_apa hx hr_ne (by simpa [List.append_assoc] using hdec)

/-! ### 5. Lemma 3 (Property B): Prefix ≤ Suffix under `¬ wordLt x x.reverse` -/

/-- **Lemma 3 (Property B):** If `x` is balanced, starts and ends with `a`, and satisfies
`¬ wordLt x x.reverse` (i.e. `x^R ≤ x`), then `countA (x.take L) ≤ countA (x.drop (s - L))`
for all `1 ≤ L ≤ s - 1`. -/
theorem isBalanced_prefix_le_suffix {x : Word} (hbal : IsBalanced x)
    (hx_len : 2 ≤ x.length)
    (hx0 : x[0]'(by omega) = Letter.a)
    (hxlast : x[x.length - 1]'(by omega) = Letter.a)
    (hrev : ¬ wordLt x x.reverse) :
    ∀ L, 1 ≤ L → L ≤ x.length - 1 →
      countA (slice x 0 L) ≤ countA (slice x (x.length - L) L) := by
  classical
  set s := x.length with hs_def
  by_contra hnot
  push Not at hnot
  have hex : ∃ L, 1 ≤ L ∧ L ≤ s - 1 ∧
      countA (slice x (s - L) L) < countA (slice x 0 L) := by
    rcases hnot with ⟨L, hL1, hLs, hlt⟩
    exact ⟨L, hL1, hLs, hlt⟩
  have hL_spec := Nat.find_spec hex
  have hL_min_raw : ∀ L', 1 ≤ L' → L' < Nat.find hex →
      countA (slice x 0 L') ≤ countA (slice x (s - L') L') := by
    intro L' hL'1 hlt
    by_contra hbad
    exact Nat.find_min hex hlt ⟨hL'1, by omega, by omega⟩
  generalize Nat.find hex = L at hL_spec hL_min_raw
  have hL_min := hL_min_raw
  rcases hL_spec with ⟨hL1, hLs, hlt⟩
  have hbal_L := hbal 0 (s - L) L (by omega) (by omega)
  have hcount_eq : countA (slice x 0 L) = countA (slice x (s - L) L) + 1 := by omega
  have hL2 : 2 ≤ L := by
    by_contra hlt2
    have hL_eq : L = 1 := by omega
    subst hL_eq
    have h0 : countA (slice x 0 1) = 1 := by rw [countA_slice_one (by omega)]; simp [hx0]
    have hlast_s : x[s - 1]'(by omega) = Letter.a := hxlast
    have h1 : countA (slice x (s - 1) 1) = 1 := by rw [countA_slice_one (by omega)]; simp [hlast_s]
    omega
  have hS_rev : ∀ K ≤ s, slice x.reverse 0 K = (slice x (s - K) K).reverse := by
    intro K hK
    have h := slice_reverse (x := x) (i := s - K) (L := K) (by omega)
    have hsub : s - (s - K + K) = 0 := by omega
    rw [← hs_def, hsub] at h
    exact h.symm
  have hcount_rev : ∀ K ≤ s, countA (slice x.reverse 0 K) = countA (slice x (s - K) K) := by
    intro K hK
    rw [hS_rev K hK, countA_reverse]
  have hmin_pred := hL_min (L - 1) (by omega) (by omega)
  have hsp0 : countA (slice x 0 L) = countA (slice x 0 (L - 1)) + countA (slice x (L - 1) 1) := by
    have h := countA_slice_add x 0 (L - 1) 1
    have heq : (L - 1) + 1 = L := by omega
    rw [heq, Nat.zero_add] at h; exact h
  have hspR : countA (slice x.reverse 0 L) =
      countA (slice x.reverse 0 (L - 1)) + countA (slice x.reverse (L - 1) 1) := by
    have h := countA_slice_add x.reverse 0 (L - 1) 1
    have heq : (L - 1) + 1 = L := by omega
    rw [heq, Nat.zero_add] at h; exact h
  rw [hcount_rev L (by omega), hcount_rev (L - 1) (by omega)] at hspR
  have hlast0 : x[L - 1]'(by omega) = Letter.a := by
    by_contra hne
    have h0 : countA (slice x (L - 1) 1) = 0 := by rw [countA_slice_one (by omega)]; simp [hne]
    omega
  have hlastR : x.reverse[L - 1]'(by simp; omega) = Letter.b := by
    by_contra hne
    have ha : x.reverse[L - 1]'(by simp; omega) = Letter.a := by
      cases h : x.reverse[L - 1]'(by simp; omega)
      · rfl
      · exact absurd h hne
    have h1 : countA (slice x.reverse (L - 1) 1) = 1 := by
      rw [countA_slice_one (by simp; omega)]; simp [ha]
    have h2 : countA (slice x (L - 1) 1) ≤ 1 := countA_slice_one_le x _
    omega
  have hxR0 : x.reverse[0]'(by simp; omega) = Letter.a := by
    rw [List.getElem_reverse]
    simpa [← hs_def] using hxlast
  set p1 := slice x 1 (L - 2)
  set p2 := slice x.reverse 1 (L - 2)
  have hp1_len : p1.length = L - 2 := slice_length (by omega)
  have hp2_len : p2.length = L - 2 := slice_length (by simp; omega)
  have hp_eq : p1 = p2 := by
    by_contra hne
    rcases exists_first_diff (by omega : p1.length = p2.length) hne with ⟨k, hk1, hk2, hpre, hneq⟩
    have hk : k < L - 2 := by omega
    have hpre_eq : slice x 1 k = slice x.reverse 1 k := by
      apply List.ext_getElem
      · rw [slice_length (by omega), slice_length (by simp; omega)]
      · intro t ht1 ht2
        have ht : t < k := by rw [slice_length (by omega)] at ht1; exact ht1
        have hpt := hpre t ht
        simp only [p1, p2] at hpt
        rw [slice_getElem (by omega) (by omega), slice_getElem (by omega) (by simp; omega)] at hpt
        rw [slice_getElem ht (by omega), slice_getElem ht (by simp; omega)]
        exact hpt
    have h1k : p1[k]'hk1 = x[1 + k]'(by omega) := slice_getElem hk (by omega)
    have h2k : p2[k]'hk2 = x.reverse[1 + k]'(by simp; omega) := slice_getElem hk (by simp; omega)
    rw [h1k, h2k] at hneq
    have hc0 : countA (slice x 0 (k + 2)) =
        countA (slice x 0 1) + countA (slice x 1 k) + countA (slice x (1 + k) 1) := by
      have ha := countA_slice_add x 0 1 k
      have hb := countA_slice_add x 0 (1 + k) 1
      have heq1 : (1 + k) + 1 = k + 2 := by omega
      rw [Nat.zero_add] at ha
      rw [heq1, Nat.zero_add] at hb
      omega
    have hcR : countA (slice x.reverse 0 (k + 2)) =
        countA (slice x.reverse 0 1) + countA (slice x.reverse 1 k) +
        countA (slice x.reverse (1 + k) 1) := by
      have ha := countA_slice_add x.reverse 0 1 k
      have hb := countA_slice_add x.reverse 0 (1 + k) 1
      have heq1 : (1 + k) + 1 = k + 2 := by omega
      rw [Nat.zero_add] at ha
      rw [heq1, Nat.zero_add] at hb
      omega
    rw [countA_slice_one (by omega), countA_slice_one (by omega), hx0] at hc0
    rw [countA_slice_one (by simp; omega), countA_slice_one (by simp; omega), hxR0] at hcR
    rw [hpre_eq] at hc0
    rw [hcount_rev (k + 2) (by omega)] at hcR
    cases hck1 : x[1 + k]'(by omega) <;> cases hck2 : x.reverse[1 + k]'(by simp; omega)
    · exact hneq (by rw [hck1, hck2])
    · simp [hck1] at hc0
      simp [hck2] at hcR
      have hmin := hL_min (k + 2) (by omega) (by omega)
      omega
    · simp [hck1] at hc0
      simp [hck2] at hcR
      have htot0 : countA (slice x 0 L) =
          countA (slice x 0 (k + 2)) + countA (slice x (k + 2) (L - (k + 2))) := by
        have h := countA_slice_add x 0 (k + 2) (L - (k + 2))
        have heq : (k + 2) + (L - (k + 2)) = L := by omega
        rw [heq, Nat.zero_add] at h; exact h
      have htotR : countA (slice x.reverse 0 L) =
          countA (slice x.reverse 0 (k + 2)) + countA (slice x.reverse (k + 2) (L - (k + 2))) := by
        have h := countA_slice_add x.reverse 0 (k + 2) (L - (k + 2))
        have heq : (k + 2) + (L - (k + 2)) = L := by omega
        rw [heq, Nat.zero_add] at h; exact h
      rw [hcount_rev L (by omega), hcount_rev (k + 2) (by omega)] at htotR
      have hrev_suf : slice x.reverse (k + 2) (L - (k + 2)) =
          (slice x (s - L) (L - (k + 2))).reverse := by
        have h := slice_reverse (x := x) (i := s - L) (L := L - (k + 2)) (by omega)
        have hsub : s - (s - L + (L - (k + 2))) = k + 2 := by omega
        rw [← hs_def, hsub] at h
        exact h.symm
      rw [hrev_suf, countA_reverse] at htotR
      have hb := hbal (k + 2) (s - L) (L - (k + 2)) (by omega) (by omega)
      omega
    · exact hneq (by rw [hck1, hck2])
  have hs0 : slice x 0 L = [Letter.a] ++ p1 ++ [Letter.a] := by
    have h1 := slice_add x 0 1 (L - 2)
    have h2 := slice_add x 0 (1 + (L - 2)) 1
    have heq1 : (1 + (L - 2)) + 1 = L := by omega
    have heq2 : 0 + (1 + (L - 2)) = L - 1 := by omega
    rw [heq1, heq2, h1, Nat.zero_add, slice_one (by omega), slice_one (by omega), hx0, hlast0] at h2
    exact h2
  have hsR : slice x.reverse 0 L = [Letter.a] ++ p1 ++ [Letter.b] := by
    have h1 := slice_add x.reverse 0 1 (L - 2)
    have h2 := slice_add x.reverse 0 (1 + (L - 2)) 1
    have heq1 : (1 + (L - 2)) + 1 = L := by omega
    have heq2 : 0 + (1 + (L - 2)) = L - 1 := by omega
    rw [heq1, heq2, h1, Nat.zero_add, slice_one (by simp; omega), slice_one (by simp; omega),
      hxR0, hlastR] at h2
    change slice x.reverse 0 L = [Letter.a] ++ p2 ++ [Letter.b] at h2
    rw [← hp_eq] at h2
    exact h2
  have hx_lt_rev : wordLt x x.reverse := by
    have hx_split : x = slice x 0 L ++ x.drop L := by
      rw [slice_zero, List.take_append_drop]
    have hxR_split : x.reverse = slice x.reverse 0 L ++ x.reverse.drop L := by
      rw [slice_zero, List.take_append_drop]
    conv_rhs => rw [hxR_split]
    conv_lhs => rw [hx_split]
    apply wordLt_of_eq_len_append
    · rw [slice_length (by omega), slice_length (by simp; omega)]
    · rw [hs0, hsR, List.append_assoc, List.append_assoc, wordLt_append_left, wordLt_append_left]
      simp [wordLt]
  exact hrev hx_lt_rev

/-! ### 6. Cyclic averaging on `W = x[0..s-2] ++ [b]` and full classification -/

/-- Indicator `1` if `W[j] = a`, `0` otherwise, where `W` replaces the last letter of `x` by `b`. -/
def indW (x : Word) (j : ℕ) : ℕ :=
  if h : j < x.length - 1 then (if x[j] = Letter.a then 1 else 0) else 0

lemma sum_indW_slice {x : Word} {i L : ℕ} (h : i + L ≤ x.length - 1) :
    ∑ k ∈ Finset.range L, indW x (i + k) = countA (slice x i L) := by
  induction L generalizing i with
  | zero => simp [slice, countA]
  | succ L ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    have hsp := countA_slice_add x i L 1
    rw [hsp, countA_slice_one (by omega)]
    unfold indW
    simp [show i + L < x.length - 1 by omega]

lemma sum_indW_range {x : Word} (hx_len : 1 ≤ x.length)
    (hxlast : x[x.length - 1]'(by omega) = Letter.a) :
    ∑ j ∈ Finset.range x.length, indW x j = countA x - 1 := by
  have hs : x.length = (x.length - 1) + 1 := by omega
  conv_lhs => rw [hs, Finset.sum_range_succ]
  have hlast : indW x (x.length - 1) = 0 := by unfold indW; simp
  rw [hlast, add_zero, show ∑ j ∈ Finset.range (x.length - 1), indW x j =
      ∑ k ∈ Finset.range (x.length - 1), indW x (0 + k) by simp]
  rw [sum_indW_slice (by omega)]
  have htot : countA x = countA (slice x 0 (x.length - 1)) + countA (slice x (x.length - 1) 1) := by
    have h := countA_slice_add x 0 (x.length - 1) 1
    have heq : (x.length - 1) + 1 = x.length := by omega
    have hfull : slice x 0 x.length = x := by simp [slice]
    rw [heq, Nat.zero_add, hfull] at h
    exact h
  rw [countA_slice_one (by omega)] at htot
  simp only [hxlast, ↓reduceIte] at htot
  omega

/-- Cyclic shift sum of `indW` over `Finset.range s` equals `∑ j ∈ range s, indW x j`. -/
lemma sum_indW_cyclic_shift {x : Word} (k : ℕ) (hs : 0 < x.length) :
    ∑ i ∈ Finset.range x.length, indW x ((i + k) % x.length) =
      ∑ j ∈ Finset.range x.length, indW x j := by
  set s := x.length
  refine Finset.sum_bij (fun i _ => (i + k) % s) ?_ ?_ ?_ ?_
  · intro i _; exact Finset.mem_range.mpr (Nat.mod_lt _ hs)
  · intro i1 hi1 i2 hi2 heq
    have h1 : i1 < s := Finset.mem_range.mp hi1
    have h2 : i2 < s := Finset.mem_range.mp hi2
    have hmod : (i1 + k) % s = (i2 + k) % s := heq
    have hinv : ∀ i < s, ((i + k) % s + (s - k % s)) % s = i := by
      intro i hi
      rw [Nat.mod_add_mod]
      have h1 : i + k + (s - k % s) = i + (k / s + 1) * s := by
        have hdm := Nat.div_add_mod k s
        have hmlt : k % s < s := Nat.mod_lt k hs
        zify [show k % s ≤ s by omega] at hdm ⊢
        nlinarith
      rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
    rw [← hinv i1 h1, ← hinv i2 h2, hmod]
  · intro j hj
    have hjs : j < s := Finset.mem_range.mp hj
    let i := (j + (s - k % s)) % s
    refine ⟨i, Finset.mem_range.mpr (Nat.mod_lt _ hs), ?_⟩
    change ((j + (s - k % s)) % s + k) % s = j
    rw [Nat.mod_add_mod]
    have h1 : j + (s - k % s) + k = j + (k / s + 1) * s := by
      have hdm := Nat.div_add_mod k s
      have hmlt : k % s < s := Nat.mod_lt k hs
      zify [show k % s ≤ s by omega] at hdm ⊢
      nlinarith
    rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hjs]
  · intro _ _; rfl

/-- Exact prefix `a`-count formula for a singular word with `x^R ≤ x`. -/
theorem singular_prefix_countA {x : Word} (hx : IsSingular x)
    (hx_len : 2 ≤ x.length)
    (hx0 : x[0]'(by omega) = Letter.a)
    (hxlast : x[x.length - 1]'(by omega) = Letter.a)
    (hrev : ¬ wordLt x x.reverse) :
    ∀ L, 1 ≤ L → L ≤ x.length - 1 →
      countA (slice x 0 L) = (L * (countA x - 1) + x.length - 1) / x.length := by
  set s := x.length with hs_def
  set m := countA x - 1
  have hs_pos : 0 < s := by omega
  have hbal := isSingular_implies_isBalanced hx
  have hA := isSingular_prefix_max_in_init hx hx_len hx0
  have hB := isBalanced_prefix_le_suffix hbal hx_len hx0 hxlast hrev
  intro L hL1 hLs
  set c := countA (slice x 0 L)
  let f : ℕ → ℕ := fun i => ∑ k ∈ Finset.range L, indW x ((i + k) % s)
  have hsum_f : ∑ i ∈ Finset.range s, f i = L * m := by
    simp only [f]
    rw [Finset.sum_comm]
    have hinner : ∀ k ∈ Finset.range L,
        ∑ i ∈ Finset.range s, indW x ((i + k) % s) = m := by
      intro k _
      rw [sum_indW_cyclic_shift k hs_pos, sum_indW_range (by omega) hxlast]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hf0 : f 0 = c := by
    simp only [f]
    have hcong : ∀ k ∈ Finset.range L, indW x ((0 + k) % s) = indW x (0 + k) := by
      intro k hk
      have hk' : k < L := Finset.mem_range.mp hk
      rw [Nat.mod_eq_of_lt (by omega)]
    rw [Finset.sum_congr rfl hcong, sum_indW_slice (by omega)]
  have hf_bounds : ∀ i < s, c - 1 ≤ f i ∧ f i ≤ c := by
    intro i his
    by_cases h1 : i + L ≤ s - 1
    · have hfi : f i = countA (slice x i L) := by
        simp only [f]
        have hcong : ∀ k ∈ Finset.range L, indW x ((i + k) % s) = indW x (i + k) := by
          intro k hk
          have hk' : k < L := Finset.mem_range.mp hk
          rw [Nat.mod_eq_of_lt (by omega)]
        rw [Finset.sum_congr rfl hcong, sum_indW_slice h1]
      rw [hfi]
      have hub := hA L i hL1 h1
      have hlb := hbal 0 i L (by omega) (by omega)
      omega
    · by_cases h2 : i + L = s
      · have hfi : f i = countA (slice x (s - L) L) - 1 := by
          simp only [f]
          have hL_eq : L = (L - 1) + 1 := by omega
          conv_lhs => rw [hL_eq, Finset.sum_range_succ]
          have hlast : indW x ((i + (L - 1)) % s) = 0 := by
            have hidx : (i + (L - 1)) % s = s - 1 := by
              rw [Nat.mod_eq_of_lt (by omega)]; omega
            rw [hidx]; unfold indW; simp [← hs_def]
          rw [hlast, add_zero]
          have hcong : ∀ k ∈ Finset.range (L - 1), indW x ((i + k) % s) = indW x (i + k) := by
            intro k hk
            have hk' : k < L - 1 := Finset.mem_range.mp hk
            rw [Nat.mod_eq_of_lt (by omega)]
          rw [Finset.sum_congr rfl hcong, sum_indW_slice (by omega)]
          have hsp := countA_slice_add x (s - L) (L - 1) 1
          have heq1 : (L - 1) + 1 = L := by omega
          have heq2 : s - L = i := by omega
          have heq3 : i + (L - 1) = s - 1 := by omega
          have hxlast_s : x[s - 1]'(by omega) = Letter.a := hxlast
          rw [heq1, heq2, heq3, countA_slice_one (by omega)] at hsp
          simp only [hxlast_s, ↓reduceIte] at hsp
          rw [heq2]
          omega
        rw [hfi]
        have hle : c ≤ countA (slice x (s - L) L) := hB L hL1 hLs
        have hbal' := hbal (s - L) 0 L (by omega) (by omega)
        omega
      · have hwrap : s < i + L := by omega
        have hfi : f i + countA (slice x (i + L - s) (s - L)) = m := by
          have hsplit_f : f i =
              (∑ k ∈ Finset.range (s - i), indW x (i + k)) +
              (∑ k ∈ Finset.range (i + L - s), indW x k) := by
            simp only [f]
            have hL_sum : L = (s - i) + (i + L - s) := by omega
            conv_lhs => rw [hL_sum, Finset.sum_range_add]
            congr 1
            · apply Finset.sum_congr rfl
              intro k hk
              have hk' : k < s - i := Finset.mem_range.mp hk
              rw [Nat.mod_eq_of_lt (by omega)]
            · apply Finset.sum_congr rfl
              intro k hk
              have hk' : k < i + L - s := Finset.mem_range.mp hk
              have hmod : (i + (s - i + k)) % s = k := by
                have hadd : i + (s - i + k) = k + 1 * s := by omega
                rw [hadd, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
              rw [hmod]
          have htot : ∑ j ∈ Finset.range s, indW x j =
              (∑ k ∈ Finset.range (i + L - s), indW x k) +
              (∑ k ∈ Finset.range (s - L), indW x (i + L - s + k)) +
              (∑ k ∈ Finset.range (s - i), indW x (i + k)) := by
            have hs1 : s = (i + L - s) + (s - L) + (s - i) := by omega
            conv_lhs => rw [hs1, Finset.sum_range_add, Finset.sum_range_add]
            congr 1
            have heq : (i + L - s) + (s - L) = i := by omega
            rw [heq]
          rw [sum_indW_range (by omega) hxlast] at htot
          rw [sum_indW_slice (by omega)] at htot
          omega
        have hcomp : c + countA (slice x L (s - L)) = countA x := by
          have h := countA_slice_add x 0 L (s - L)
          have heq : L + (s - L) = s := by omega
          have hfull : slice x 0 s = x := by simp [slice, hs_def]
          rw [heq, Nat.zero_add, hfull] at h
          exact h.symm
        have hcount_pos : 1 ≤ countA x := by
          have h1 : countA (slice x 0 1) = 1 := by rw [countA_slice_one (by omega)]; simp [hx0]
          have htot := countA_slice_add x 0 1 (s - 1)
          have heq : 1 + (s - 1) = s := by omega
          have hfull : slice x 0 s = x := by simp [slice, hs_def]
          rw [heq, hfull] at htot
          omega
        have hg_le_P : countA (slice x (i + L - s) (s - L)) ≤ countA (slice x 0 (s - L)) :=
          hA (s - L) (i + L - s) (by omega) (by omega)
        have hP_le_S : countA (slice x 0 (s - L)) ≤ countA (slice x (s - (s - L)) (s - L)) :=
          hB (s - L) (by omega) (by omega)
        have hs_sub : s - (s - L) = L := by omega
        rw [hs_sub] at hP_le_S
        have hbal_g := hbal L (i + L - s) (s - L) (by omega) (by omega)
        omega
  have hsum_ub : L * m ≤ s * c := by
    rw [← hsum_f]
    calc ∑ i ∈ Finset.range s, f i
        ≤ ∑ _i ∈ Finset.range s, c :=
          Finset.sum_le_sum (fun i hi => (hf_bounds i (Finset.mem_range.mp hi)).2)
      _ = s * c := by simp
  have hsum_lb : s * c ≤ L * m + (s - 1) := by
    have hsplit : ∑ i ∈ Finset.range s, f i = f 0 + ∑ i ∈ (Finset.range s).erase 0, f i := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_range.mpr hs_pos)]
    have herase : (s - 1) * (c - 1) ≤ ∑ i ∈ (Finset.range s).erase 0, f i := by
      calc (s - 1) * (c - 1)
          = ∑ _i ∈ (Finset.range s).erase 0, (c - 1) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_range.mpr hs_pos),
              Finset.card_range, smul_eq_mul]
        _ ≤ ∑ i ∈ (Finset.range s).erase 0, f i :=
            Finset.sum_le_sum
              (fun i hi => (hf_bounds i (Finset.mem_range.mp (Finset.mem_of_mem_erase hi))).1)
    have hc_pos : 1 ≤ c := by
      have h1 : countA (slice x 0 1) = 1 := by rw [countA_slice_one (by omega)]; simp [hx0]
      have hsp := countA_slice_add x 0 1 (L - 1)
      have heq : 1 + (L - 1) = L := by omega
      rw [heq] at hsp
      change 1 ≤ countA (slice x 0 L)
      omega
    have hmul : c + (s - 1) * (c - 1) + (s - 1) = s * c := by
      zify [show 1 ≤ s by omega, show 1 ≤ c by omega]
      ring
    omega
  have hge : c ≤ (L * m + s - 1) / s := by
    rw [Nat.le_div_iff_mul_le hs_pos]
    have hcomm : c * s = s * c := Nat.mul_comm c s
    omega
  have hlt : (L * m + s - 1) / s < c + 1 := by
    rw [Nat.div_lt_iff_lt_mul hs_pos]
    have hmul : (c + 1) * s = s * c + s := by ring
    omega
  omega

/-- For a singular word `x` starting and ending with `a` and satisfying `¬ wordLt x x.reverse`,
its occupied set is exactly `AStar x.length (countA x)`. -/
theorem singular_eq_AStar_of_ge_rev {x : Word} (hx : IsSingular x)
    (hr : 2 ≤ countA x)
    (hx0 : x[0]'(by have := countA_le_length x; omega) = Letter.a)
    (hxlast : x[x.length - 1]'(by have := countA_le_length x; omega) = Letter.a)
    (hrev : ¬ wordLt x x.reverse) :
    setOfWord x = AStar x.length (countA x) := by
  have hx_len : 2 ≤ x.length := by have := countA_le_length x; omega
  have hrs : countA x ≤ x.length := countA_le_length x
  set s := x.length with hs_def
  set r := countA x
  set m := r - 1
  have hpre := singular_prefix_countA hx hx_len hx0 hxlast hrev
  ext j
  rw [mem_setOfWord_iff]
  by_cases hj_ge : s ≤ j
  · constructor
    · rintro ⟨h, _⟩; omega
    · intro hjA
      have := Finset.mem_range.mp ((AStar_admissible hr hrs).1 hjA)
      omega
  · push Not at hj_ge
    by_cases hj_last : j = s - 1
    · subst hj_last
      constructor
      · intro _; exact mem_AStar_last
      · intro _; exact ⟨by omega, hxlast⟩
    · have hj_lt : j < s - 1 := by omega
      rw [mem_AStar_iff_lt hj_lt, exists_floor_eq_iff_ceil_jump (by omega) (by omega) (by omega)]
      have hjump : countA (slice x 0 (j + 1)) =
          countA (slice x 0 j) + (if x[j]'hj_ge = Letter.a then 1 else 0) := by
        have h := countA_slice_add x 0 j 1
        rw [Nat.zero_add, countA_slice_one hj_ge] at h
        exact h
      have hpre_j1 : countA (slice x 0 (j + 1)) = ((j + 1) * m + s - 1) / s :=
        hpre (j + 1) (by omega) (by omega)
      have hpre_j : countA (slice x 0 j) = (j * m + s - 1) / s := by
        by_cases hj0 : j = 0
        · subst hj0
          simp only [slice_nil, countA_nil, zero_mul, zero_add]
          exact (Nat.div_eq_of_lt (by omega)).symm
        · exact hpre j (by omega) (by omega)
      rw [hpre_j1, hpre_j] at hjump
      change (∃ h : j < s, x[j]'h = Letter.a) ↔ (j * m + s - 1) / s < ((j + 1) * m + s - 1) / s
      constructor
      · rintro ⟨_, hxj⟩
        simp only [hxj, ↓reduceIte] at hjump
        omega
      · intro hlt
        refine ⟨hj_ge, ?_⟩
        by_contra hne
        simp only [hne, ↓reduceIte] at hjump
        omega

/-- **Autonomous classification of binary singular words:**
Every binary singular word `x` with `countA x ≥ 2` starting and ending with `a` satisfies
`setOfWord x = AStar x.length (countA x) ∨ setOfWord x = R x.length (AStar x.length (countA x))`. -/
theorem singular_classification {x : Word} (hx : IsSingular x)
    (hr : 2 ≤ countA x)
    (hx0 : x[0]'(by have := countA_le_length x; omega) = Letter.a)
    (hxlast : x[x.length - 1]'(by have := countA_le_length x; omega) = Letter.a) :
    setOfWord x = AStar x.length (countA x) ∨
      setOfWord x = R x.length (AStar x.length (countA x)) := by
  by_cases hrev : wordLt x x.reverse
  · right
    have hrev_not : ¬ wordLt x.reverse x.reverse.reverse := by
      rw [List.reverse_reverse]
      exact wordLt_asymm hrev
    have hxR0 : x.reverse[0]'(by have := countA_le_length x; simp; omega) = Letter.a := by
      rw [List.getElem_reverse]; simpa using hxlast
    have hxRlast : x.reverse[x.reverse.length - 1]'(by have := countA_le_length x; simp; omega) =
        Letter.a := by
      rw [List.getElem_reverse]
      have hidx : x.length - 1 - (x.reverse.length - 1) = 0 := by simp
      simp only [hidx]
      exact hx0
    have hcl := singular_eq_AStar_of_ge_rev hx.reverse (by rw [countA_reverse]; exact hr)
      hxR0 hxRlast hrev_not
    rw [List.length_reverse, countA_reverse, setOfWord_reverse] at hcl
    have hR := congrArg (R x.length) hcl
    rw [R_involutive (setOfWord_subset_range x)] at hR
    exact hR
  · left
    exact singular_eq_AStar_of_ge_rev hx hr hx0 hxlast hrev

end SturmianEnergy
