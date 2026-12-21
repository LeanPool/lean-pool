/-
Copyright (c) 2026 Christian Rolando. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Rolando
-/
/- Modified for Lean Pool. The upstream source is MIT-licensed.
The original MIT copyright and permission notice is reproduced in LeanPool/SturmianEnergy.lean.
-/
module

public import LeanPool.SturmianEnergy.Singular
public import Mathlib.Data.Finset.Powerset

/-!
# Sturmian energy — Theorems T1 and T2: Classification of minimizers and uniqueness

Completely unconditional formalization of T1 and T2 in this module:
- `theorem_T1`: For all `2 ≤ r ≤ s`, real `p ≥ 2`, and admissible `A`,
  `(∀ B, Admissible s r B → H p A ≤ H p B) ↔ (A = AStar s r ∨ A = R s (AStar s r))`.
- `theorem_T2`: Under the same hypotheses, there exists a unique admissible minimizer
  if and only if `Nat.gcd s (r - 1) = 1`; otherwise `AStar s r` and `R s (AStar s r)`
  are distinct and are the exact two minimizers.
-/

@[expose] public section

namespace SturmianEnergy

/-! ### 1. Boundary property: minimizers contain `0` and `s - 1` -/

/-- Splitting `H p A` by extracting the minimum element `m` of `A`. -/
lemma H_insert_min {p : ℝ} {A : Finset ℕ} {m : ℕ} (hm : ∀ j ∈ A, m < j) :
    H p (insert m A) = (∑ j ∈ A, (1 : ℝ) / p ^ (j - m)) + H p A := by
  have hm_not : m ∉ A := fun h => lt_irrefl m (hm m h)
  unfold H
  rw [Finset.sum_insert hm_not]
  congr 1
  · have hfilt : (insert m A).filter (m < ·) = A := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hj, hlt⟩
        · exact absurd hlt (lt_irrefl _)
        · exact hj
      · intro hj
        exact ⟨Or.inr hj, hm j hj⟩
    rw [hfilt]
  · apply Finset.sum_congr rfl
    intro i hi
    have hmi : m < i := hm i hi
    have hfilt : (insert m A).filter (i < ·) = A.filter (i < ·) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hj, hlt⟩
        · omega
        · exact ⟨hj, hlt⟩
      · rintro ⟨hj, hlt⟩
        exact ⟨Or.inr hj, hlt⟩
    rw [hfilt]

/-- Any minimizer of `H p` for `1 < p` and `2 ≤ r ≤ s` contains `0`. -/
lemma minimizer_mem_zero {s r : ℕ} {p : ℝ} {A : Finset ℕ}
    (hr : 2 ≤ r) (hrs : r ≤ s) (hp : 1 < p)
    (hA : Admissible s r A) (hmin : ∀ B, Admissible s r B → H p A ≤ H p B) :
    0 ∈ A := by
  by_contra h0
  have hAne : A.Nonempty := Finset.card_pos.mp (by rw [hA.2]; omega)
  let m := A.min' hAne
  have hm_mem : m ∈ A := Finset.min'_mem A hAne
  have hm_pos : 0 < m := by
    by_contra hle
    have : m = 0 := by omega
    rw [← this] at h0
    exact h0 hm_mem
  let A' := A.erase m
  have hA'_lt_m : ∀ j ∈ A', m < j := by
    intro j hj
    have hjA : j ∈ A := Finset.mem_of_mem_erase hj
    have hjne : j ≠ m := Finset.ne_of_mem_erase hj
    have hle : m ≤ j := Finset.min'_le A j hjA
    omega
  have hA'_lt_0 : ∀ j ∈ A', 0 < j := fun j hj => lt_trans hm_pos (hA'_lt_m j hj)
  have hA_eq : A = insert m A' := (Finset.insert_erase hm_mem).symm
  let B := insert 0 A'
  have hB_adm : Admissible s r B := by
    constructor
    · intro x hx
      simp only [B, Finset.mem_insert] at hx
      rcases hx with rfl | hx'
      · exact Finset.mem_range.mpr (by omega)
      · exact hA.1 (Finset.mem_of_mem_erase hx')
    · have h0_not : 0 ∉ A' := fun h => h0 (Finset.mem_of_mem_erase h)
      rw [Finset.card_insert_of_notMem h0_not, Finset.card_erase_of_mem hm_mem, hA.2]
      omega
  have hHA : H p A = (∑ j ∈ A', (1 : ℝ) / p ^ (j - m)) + H p A' := by
    conv_lhs => rw [hA_eq]
    exact H_insert_min hA'_lt_m
  have hHB : H p B = (∑ j ∈ A', (1 : ℝ) / p ^ (j - 0)) + H p A' :=
    H_insert_min hA'_lt_0
  have hA'ne : A'.Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem hm_mem, hA.2]
    omega
  have hstrict : ∑ j ∈ A', (1 : ℝ) / p ^ (j - 0) < ∑ j ∈ A', (1 : ℝ) / p ^ (j - m) := by
    apply Finset.sum_lt_sum_of_nonempty hA'ne
    intro j hj
    have hmj : m < j := hA'_lt_m j hj
    have hexp : j - m < j - 0 := by omega
    have hpow : p ^ (j - m) < p ^ (j - 0) := pow_lt_pow_right₀ hp hexp
    have hpos : 0 < p ^ (j - m) := pow_pos (by linarith) _
    exact one_div_lt_one_div_of_lt hpos hpow
  have hle := hmin B hB_adm
  linarith

/-- Any minimizer of `H p` for `1 < p` and `2 ≤ r ≤ s` contains `s - 1`. -/
lemma minimizer_mem_last {s r : ℕ} {p : ℝ} {A : Finset ℕ}
    (hr : 2 ≤ r) (hrs : r ≤ s) (hp : 1 < p)
    (hA : Admissible s r A) (hmin : ∀ B, Admissible s r B → H p A ≤ H p B) :
    s - 1 ∈ A := by
  have hRA_min : ∀ B, Admissible s r B → H p (R s A) ≤ H p B := by
    intro B hB
    rw [H_R p hA.1]
    exact hmin B hB
  have h0R : 0 ∈ R s A := minimizer_mem_zero hr hrs hp (R_admissible hA) hRA_min
  have h := ((mem_R_iff hA.1).mp h0R).2
  simpa using h

/-! ### 2. Strict monotonicity of `Fz` for `0 < z ≤ 1 / 2` -/

lemma Fz_nonneg {z : ℝ} (hz : 0 ≤ z) (w : Word) : 0 ≤ Fz z w := by
  induction w with
  | nil => simp [Fz]
  | cons c w ih =>
    simp only [Fz]
    have hc : 0 ≤ indA c := by cases c <;> simp [indA]
    nlinarith

/-- Strict upper bound `Fz z w < 2` for every finite binary word when `0 ≤ z ≤ 1 / 2`. -/
lemma Fz_lt_two {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 2) (w : Word) : Fz z w < 2 := by
  induction w with
  | nil => simp [Fz]
  | cons c w ih =>
    simp only [Fz]
    have hc : indA c ≤ 1 := by cases c <;> simp [indA]
    have hnn : 0 ≤ Fz z w := Fz_nonneg hz0 w
    nlinarith

/-- Predicate stating that a word is either empty or ends with `Letter.a`. -/
def EndsWithAOrEmpty (w : Word) : Prop :=
  ∀ h : w ≠ [], w.getLast h = Letter.a

lemma EndsWithAOrEmpty.tail {c : Letter} {w : Word} (h : EndsWithAOrEmpty (c :: w)) :
    EndsWithAOrEmpty w := by
  intro hw
  have hlast := h (List.cons_ne_nil c w)
  rwa [List.getLast_cons hw] at hlast

lemma Fz_pos_of_last_a {z : ℝ} (hz : 0 < z) {w : Word}
    (hne : w ≠ []) (hlast : w.getLast hne = Letter.a) : 0 < Fz z w := by
  induction w with
  | nil => exact absurd rfl hne
  | cons c w ih =>
    simp only [Fz]
    cases w with
    | nil =>
      simp only [List.getLast_singleton] at hlast
      subst hlast
      simp [indA, Fz]
    | cons d w' =>
      have hlast' : (d :: w').getLast (List.cons_ne_nil d w') = Letter.a := by
        simpa [List.getLast_cons] using hlast
      have hpos := ih (List.cons_ne_nil d w') hlast'
      have hc : 0 ≤ indA c := by cases c <;> simp [indA]
      nlinarith

/-- For equal-length words and `0 < z ≤ 1 / 2`, `wordLt v1 v2` implies `Fz z v2 < Fz z v1`. -/
lemma Fz_lt_of_wordLt_eq_len {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1 / 2)
    {v1 v2 : Word} (hlen : v1.length = v2.length) (h : wordLt v1 v2) :
    Fz z v2 < Fz z v1 := by
  induction v1 generalizing v2 with
  | nil =>
    cases v2 with
    | nil => exact False.elim h
    | cons _ _ => simp at hlen
  | cons c1 v1 ih =>
    cases v2 with
    | nil => simp at hlen
    | cons c2 v2 =>
      simp only [wordLt] at h
      simp only [Fz]
      by_cases hc : c1 = c2
      · subst hc
        simp only [↓reduceIte] at h
        have hlt := ih (by simpa using hlen) h
        nlinarith
      · simp only [hc, ↓reduceIte] at h
        subst h
        have hc2 : c2 = Letter.b := by cases c2 <;> simp_all
        subst hc2
        simp only [indA, zero_add]
        have h1 : 0 ≤ Fz z v1 := Fz_nonneg (le_of_lt hz0) v1
        have h2 : Fz z v2 < 2 := Fz_lt_two (le_of_lt hz0) hz1 v2
        nlinarith

/-- For words ending in `a` (or empty) and `0 < z ≤ 1 / 2`, `wordLt u w` implies `Fz z w < Fz
z u`. -/
lemma Fz_lt_of_wordLt_endsWithA {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1 / 2)
    {u w : Word} (hu : EndsWithAOrEmpty u) (hw : EndsWithAOrEmpty w) (h : wordLt u w) :
    Fz z w < Fz z u := by
  induction u generalizing w with
  | nil =>
    cases w with
    | nil => exact False.elim h
    | cons _ _ => exact False.elim h
  | cons c1 u ih =>
    cases w with
    | nil =>
      simp only [Fz]
      exact Fz_pos_of_last_a hz0 (List.cons_ne_nil c1 u) (hu (List.cons_ne_nil c1 u))
    | cons c2 w =>
      simp only [wordLt] at h
      simp only [Fz]
      by_cases hc : c1 = c2
      · subst hc
        simp only [↓reduceIte] at h
        have hlt := ih hu.tail hw.tail h
        nlinarith
      · simp only [hc, ↓reduceIte] at h
        subst h
        have hc2 : c2 = Letter.b := by cases c2 <;> simp_all
        subst hc2
        simp only [indA, zero_add]
        have h1 : 0 ≤ Fz z u := Fz_nonneg (le_of_lt hz0) u
        have h2 : Fz z w < 2 := Fz_lt_two (le_of_lt hz0) hz1 w
        nlinarith

/-! ### 3. From minimizers to singular words -/

/-- Every minimizer of `H p` for `p ≥ 2` and `2 ≤ r ≤ s` gives a singular word. -/
theorem minimizer_isSingular {s r : ℕ} {p : ℝ} {A : Finset ℕ}
    (hr : 2 ≤ r) (hrs : r ≤ s) (hp : 2 ≤ p)
    (hA : Admissible s r A) (hmin : ∀ B, Admissible s r B → H p A ≤ H p B) :
    IsSingular (wordOfSet s A) := by
  have hp1 : 1 < p := by linarith
  have h0A : 0 ∈ A := minimizer_mem_zero hr hrs hp1 hA hmin
  have hlastA : s - 1 ∈ A := minimizer_mem_last hr hrs hp1 hA hmin
  set x := wordOfSet s A
  have hx_len : x.length = s := wordOfSet_length s A
  have hx0 : x[0]'(by omega) = Letter.a := by
    simp [x, wordOfSet_getElem s A 0 (by omega), h0A]
  have hxlast : x[s - 1]'(by omega) = Letter.a := by
    simp [x, wordOfSet_getElem s A (s - 1) (by omega), hlastA]
  set z := (1 : ℝ) / p
  have hz0 : 0 < z := one_div_pos.mpr (by linarith)
  have hz1 : z ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp
  intro u v w hfac hv_ne huw hvv
  -- Show `u` and `w` satisfy `EndsWithAOrEmpty`
  have hu_end : EndsWithAOrEmpty u := by
    intro hu_ne
    have hrev_ne : u.reverse ≠ [] := by simpa using hu_ne
    have h0_eq : (u.reverse)[0]'(List.length_pos_of_ne_nil hrev_ne) = Letter.a := by
      have h1 : x[0]'(by omega) = (u.reverse ++ v ++ w)[0]'(by rw [← hfac]; omega) := by
        congr 1
      rw [hx0, List.getElem_append_left (by
        simp only [List.length_append, List.length_reverse, add_pos_iff]
        exact Or.inl (List.length_pos_of_ne_nil hu_ne)),
        List.getElem_append_left (List.length_pos_of_ne_nil hrev_ne)] at h1
      exact h1.symm
    rw [List.getLast_eq_getElem]
    rw [List.getElem_reverse] at h0_eq
    simpa using h0_eq
  have hw_end : EndsWithAOrEmpty w := by
    intro hw_ne
    have hlen_w : 0 < w.length := List.length_pos_of_ne_nil hw_ne
    have hlen_fac : (u.reverse ++ v).length + w.length = s := by
      have := congrArg List.length hfac
      rw [hx_len, List.length_append] at this
      omega
    have hlast_eq : x[s - 1]'(by omega) = (u.reverse ++ v ++ w)[s - 1]'(by rw [← hfac]; omega) := by
      congr 1
    rw [hxlast, List.getElem_append_right (by omega)] at hlast_eq
    rw [List.getLast_eq_getElem]
    have hidx : s - 1 - (u.reverse ++ v).length = w.length - 1 := by omega
    simp only [hidx] at hlast_eq
    exact hlast_eq.symm
  -- Apply minimality to `x' = u.reverse ++ v.reverse ++ w`
  let x' := u.reverse ++ v.reverse ++ w
  let B := setOfWord x'
  have hB_adm : Admissible s r B := by
    have hadm := setOfWord_admissible x'
    have hlen' : x'.length = s := by
      rw [show x' = u.reverse ++ v.reverse ++ w from rfl, length_reverse_middle, ← hfac, hx_len]
    have hcnt' : countA x' = r := by
      rw [show x' = u.reverse ++ v.reverse ++ w from rfl, countA_reverse_middle, ← hfac,
        countA_wordOfSet hA.1, hA.2]
    rwa [hlen', hcnt'] at hadm
  have hle : H p A ≤ H p B := hmin B hB_adm
  rw [← Ez_wordOfSet p hA.1, ← Ez_eq_H_setOfWord p x'] at hle
  have hdiff : Ez z x - Ez z x' ≤ 0 := by linarith
  rw [hfac, show x' = u.reverse ++ v.reverse ++ w from rfl, reflection_identity] at hdiff
  have hprod : (Fz z u - Fz z w) * (Fz z v - Fz z v.reverse) ≤ 0 := by
    have : 0 ≤ -(z * ((Fz z u - Fz z w) * (Fz z v - Fz z v.reverse))) := by linarith
    nlinarith
  -- Deduce `wordLt v v.reverse ↔ wordLt w u` from strict monotonicity of `Fz`
  constructor
  · intro hv_lt
    have hFv : 0 < Fz z v - Fz z v.reverse := by
      have := Fz_lt_of_wordLt_eq_len hz0 hz1 (by simp) hv_lt
      linarith
    rcases wordLt_trichotomy w u with hwu | rfl | huw_lt
    · exact hwu
    · exact absurd rfl huw
    · exfalso
      have hFu : 0 < Fz z u - Fz z w := by
        have := Fz_lt_of_wordLt_endsWithA hz0 hz1 hu_end hw_end huw_lt
        linarith
      nlinarith
  · intro hwu
    have hFu : Fz z u - Fz z w < 0 := by
      have := Fz_lt_of_wordLt_endsWithA hz0 hz1 hw_end hu_end hwu
      linarith
    rcases wordLt_trichotomy v v.reverse with hv_lt | heq | hv_gt
    · exact hv_lt
    · exact absurd heq hvv
    · exfalso
      have hFv : Fz z v - Fz z v.reverse < 0 := by
        have := Fz_lt_of_wordLt_eq_len hz0 hz1 (by simp) hv_gt
        linarith
      nlinarith

/-! ### 4. Main Theorems T1 and T2 -/

/-- Forward direction of T1: every minimizer of `H p` (for `p ≥ 2`, `2 ≤ r ≤ s`)
equals either `AStar s r` or `R s (AStar s r)`. -/
theorem minimizer_eq_AStar_or_R {s r : ℕ} {p : ℝ} {A : Finset ℕ}
    (hr : 2 ≤ r) (hrs : r ≤ s) (hp : 2 ≤ p)
    (hA : Admissible s r A) (hmin : ∀ B, Admissible s r B → H p A ≤ H p B) :
    A = AStar s r ∨ A = R s (AStar s r) := by
  have hp1 : 1 < p := by linarith
  have hsing := minimizer_isSingular hr hrs hp hA hmin
  have h0A : 0 ∈ A := minimizer_mem_zero hr hrs hp1 hA hmin
  have hlastA : s - 1 ∈ A := minimizer_mem_last hr hrs hp1 hA hmin
  set x := wordOfSet s A
  have hx_len : x.length = s := wordOfSet_length s A
  have hx_cnt : countA x = r := by rw [countA_wordOfSet hA.1, hA.2]
  have hx0 : x[0]'(by have := countA_le_length x; omega) = Letter.a := by
    simp [x, wordOfSet_getElem s A 0 (by omega), h0A]
  have hxlast : x[x.length - 1]'(by have := countA_le_length x; omega) = Letter.a := by
    simp only [hx_len]
    simp [x, wordOfSet_getElem s A (s - 1) (by omega), hlastA]
  have hcl := singular_classification hsing (by omega) hx0 hxlast
  rw [setOfWord_wordOfSet hA.1, hx_len, hx_cnt] at hcl
  exact hcl

/-- **Theorem T1 (Complete classification of minimizers for `p ≥ 2`).**
For all `2 ≤ r ≤ s`, real `p ≥ 2`, and admissible `A`:
`A` minimizes `H p` among all admissible sets if and only if
`A = AStar s r` or `A = R s (AStar s r)`. -/
theorem theorem_T1 {s r : ℕ} {p : ℝ} {A : Finset ℕ}
    (hr : 2 ≤ r) (hrs : r ≤ s) (hp : 2 ≤ p) (hA : Admissible s r A) :
    (∀ B, Admissible s r B → H p A ≤ H p B) ↔ (A = AStar s r ∨ A = R s (AStar s r)) := by
  constructor
  · exact minimizer_eq_AStar_or_R hr hrs hp hA
  · intro hchoice
    -- Finite non-empty family of admissible sets attains a global minimum `A0`.
    let S := (Finset.range s).powersetCard r
    have hmem_S : ∀ B, B ∈ S ↔ Admissible s r B := by
      intro B
      simp [S, Admissible, Finset.mem_powersetCard]
    have hSne : S.Nonempty := ⟨AStar s r, (hmem_S _).mpr (AStar_admissible hr hrs)⟩
    rcases Finset.exists_min_image S (H p) hSne with ⟨A0, hA0S, hA0min⟩
    have hA0_adm : Admissible s r A0 := (hmem_S A0).mp hA0S
    have hA0_min : ∀ B, Admissible s r B → H p A0 ≤ H p B :=
      fun B hB => hA0min B ((hmem_S B).mpr hB)
    have hA0_cl := minimizer_eq_AStar_or_R hr hrs hp hA0_adm hA0_min
    have hHR : H p (R s (AStar s r)) = H p (AStar s r) :=
      H_R p (AStar_admissible hr hrs).1
    have hHA_eq_HA0 : H p A = H p A0 := by
      rcases hchoice with rfl | rfl <;> rcases hA0_cl with rfl | rfl
      · rfl
      · exact hHR.symm
      · exact hHR
      · rfl
    intro B hB
    rw [hHA_eq_HA0]
    exact hA0_min B hB

/-- **Theorem T2 (Uniqueness criterion).**
Under `2 ≤ r ≤ s` and `p ≥ 2`, there exists a unique admissible minimizer of `H p`
if and only if `Nat.gcd s (r - 1) = 1`. -/
theorem theorem_T2 {s r : ℕ} {p : ℝ} (hr : 2 ≤ r) (hrs : r ≤ s) (hp : 2 ≤ p) :
    (∃! A, Admissible s r A ∧ ∀ B, Admissible s r B → H p A ≤ H p B) ↔
      Nat.gcd s (r - 1) = 1 := by
  have hAs_adm : Admissible s r (AStar s r) := AStar_admissible hr hrs
  have hR_adm : Admissible s r (R s (AStar s r)) := R_admissible hAs_adm
  have hAs_min : ∀ B, Admissible s r B → H p (AStar s r) ≤ H p B :=
    (theorem_T1 hr hrs hp hAs_adm).mpr (Or.inl rfl)
  have hR_min : ∀ B, Admissible s r B → H p (R s (AStar s r)) ≤ H p B :=
    (theorem_T1 hr hrs hp hR_adm).mpr (Or.inr rfl)
  rw [← AStar_eq_R_iff hr hrs]
  constructor
  · rintro ⟨A, ⟨_, _⟩, huniq⟩
    have h1 : AStar s r = A := huniq (AStar s r) ⟨hAs_adm, hAs_min⟩
    have h2 : R s (AStar s r) = A := huniq (R s (AStar s r)) ⟨hR_adm, hR_min⟩
    exact h1.trans h2.symm
  · intro heq
    refine ⟨AStar s r, ⟨hAs_adm, hAs_min⟩, ?_⟩
    rintro A ⟨hA_adm, hA_min⟩
    rcases (theorem_T1 hr hrs hp hA_adm).mp hA_min with rfl | rfl
    · rfl
    · exact heq.symm

/-- Companion to T2: when `Nat.gcd s (r - 1) ≠ 1`, `AStar s r` and `R s (AStar s r)` are distinct
and give the exact two admissible minimizers of `H p`. -/
theorem theorem_T2_two_minimizers {s r : ℕ} {p : ℝ} (hr : 2 ≤ r) (hrs : r ≤ s) (hp : 2 ≤ p)
    (hgcd : Nat.gcd s (r - 1) ≠ 1) :
    AStar s r ≠ R s (AStar s r) ∧
      ∀ A, (Admissible s r A ∧ ∀ B, Admissible s r B → H p A ≤ H p B) ↔
        (A = AStar s r ∨ A = R s (AStar s r)) := by
  refine ⟨fun h => hgcd ((AStar_eq_R_iff hr hrs).mp h), fun A => ?_⟩
  constructor
  · rintro ⟨hA_adm, hA_min⟩
    exact (theorem_T1 hr hrs hp hA_adm).mp hA_min
  · rintro (rfl | rfl)
    · have hAs_adm := AStar_admissible hr hrs
      exact ⟨hAs_adm, (theorem_T1 hr hrs hp hAs_adm).mpr (Or.inl rfl)⟩
    · have hR_adm := R_admissible (AStar_admissible hr hrs)
      exact ⟨hR_adm, (theorem_T1 hr hrs hp hR_adm).mpr (Or.inr rfl)⟩

end SturmianEnergy
