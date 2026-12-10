/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Int.Basic
public import Mathlib.Tactic.Ring
/-!
# Finite crooked traversals

The recursive traversal goes up almost to the top, returns almost to the
bottom, then goes up to the top. Every sufficiently long vertical passage
contains a pair of visits in the opposite order.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

namespace TopologyByExample.PseudoArcChains

/-- An upward passage makes a downward return to within one unit of its ends. -/
def UpTurn (w : ℕ → ℤ) (i j : ℕ) : Prop :=
  ∃ k l, i ≤ k ∧ k ≤ l ∧ l ≤ j ∧ w j - 1 ≤ w k ∧ w l ≤ w i + 1

/-- A downward passage makes an upward return to within one unit of its ends. -/
def DownTurn (w : ℕ → ℤ) (i j : ℕ) : Prop :=
  ∃ k l, i ≤ k ∧ k ≤ l ∧ l ≤ j ∧ w k ≤ w j + 1 ∧ w i - 1 ≤ w l

/-- Every passage of height greater than two contains an opposite return. -/
def CrookedOn (w : ℕ → ℤ) (a b : ℕ) : Prop :=
  ∀ i j, a ≤ i → i ≤ j → j ≤ b →
    (w i + 2 < w j → UpTurn w i j) ∧ (w j + 2 < w i → DownTurn w i j)

/-- Restriction to an interval preserves crookedness. -/
theorem CrookedOn.mono {w : ℕ → ℤ} {a b c d : ℕ} (h : CrookedOn w a b)
    (hac : a ≤ c) (hdb : d ≤ b) : CrookedOn w c d := by
  intro i j hci hij hjd
  exact h i j (hac.trans hci) hij (hjd.trans hdb)

/-- Crookedness depends only on values on the specified interval. -/
theorem CrookedOn.congr {u v : ℕ → ℤ} {a b : ℕ} (h : CrookedOn u a b)
    (he : ∀ i, a ≤ i → i ≤ b → u i = v i) : CrookedOn v a b := by
  intro i j hai hij hjb
  have hi := he i hai (hij.trans hjb)
  have hj := he j (hai.trans hij) hjb
  constructor
  · intro hgap
    obtain ⟨k, l, hik, hkl, hlj, hk, hl⟩ := (h i j hai hij hjb).1 (by omega)
    have hk' := he k (hai.trans hik) (hkl.trans (hlj.trans hjb))
    have hl' := he l (hai.trans (hik.trans hkl)) (hlj.trans hjb)
    exact ⟨k, l, hik, hkl, hlj, by omega, by omega⟩
  · intro hgap
    obtain ⟨k, l, hik, hkl, hlj, hk, hl⟩ := (h i j hai hij hjb).2 (by omega)
    have hk' := he k (hai.trans hik) (hkl.trans (hlj.trans hjb))
    have hl' := he l (hai.trans (hik.trans hkl)) (hlj.trans hjb)
    exact ⟨k, l, hik, hkl, hlj, by omega, by omega⟩

/-- A vertical translation preserves crookedness. -/
theorem CrookedOn.translate {w : ℕ → ℤ} {a b : ℕ} (h : CrookedOn w a b) (n : ℤ) :
    CrookedOn (fun i ↦ n + w i) a b := by
  intro i j hai hij hjb
  dsimp only [UpTurn, DownTurn]
  constructor
  · intro hgap
    obtain ⟨k, l, hik, hkl, hlj, hk, hl⟩ := (h i j hai hij hjb).1 (by omega)
    exact ⟨k, l, hik, hkl, hlj, by omega, by omega⟩
  · intro hgap
    obtain ⟨k, l, hik, hkl, hlj, hk, hl⟩ := (h i j hai hij hjb).2 (by omega)
    exact ⟨k, l, hik, hkl, hlj, by omega, by omega⟩

/-- A vertical reflection exchanges upward and downward turns. -/
theorem CrookedOn.reflect {w : ℕ → ℤ} {a b : ℕ} (h : CrookedOn w a b) (n : ℤ) :
    CrookedOn (fun i ↦ n - w i) a b := by
  intro i j hai hij hjb
  dsimp only [UpTurn, DownTurn]
  constructor
  · intro hgap
    obtain ⟨k, l, hik, hkl, hlj, hk, hl⟩ := (h i j hai hij hjb).2 (by omega)
    exact ⟨k, l, hik, hkl, hlj, by omega, by omega⟩
  · intro hgap
    obtain ⟨k, l, hik, hkl, hlj, hk, hl⟩ := (h i j hai hij hjb).1 (by omega)
    exact ⟨k, l, hik, hkl, hlj, by omega, by omega⟩

/-- Translate the parameter interval of a crooked walk. -/
theorem CrookedOn.shift {w : ℕ → ℤ} {b : ℕ} (h : CrookedOn w 0 b) (a : ℕ) :
    CrookedOn (fun i ↦ w (i - a)) a (a + b) := by
  intro i j hai hij hjb
  have hi' : i - a ≤ j - a := by omega
  have hj' : j - a ≤ b := by omega
  constructor
  · intro hgap
    obtain ⟨k, l, hik, hkl, hlj, hk, hl⟩ :=
      (h (i - a) (j - a) (Nat.zero_le _) hi' hj').1 hgap
    refine ⟨a + k, a + l, by omega, by omega, by omega, ?_, ?_⟩
    · simpa using hk
    · simpa using hl
  · intro hgap
    obtain ⟨k, l, hik, hkl, hlj, hk, hl⟩ :=
      (h (i - a) (j - a) (Nat.zero_le _) hi' hj').2 hgap
    refine ⟨a + k, a + l, by omega, by omega, by omega, ?_, ?_⟩
    · simpa using hk
    · simpa using hl

/-- The witnesses of an upward turn occur strictly between the endpoints. -/
theorem UpTurn.strict {w : ℕ → ℤ} {i j : ℕ} (h : UpTurn w i j)
    (hgap : w i + 2 < w j) :
    ∃ k l, i < k ∧ k < l ∧ l < j ∧ w j - 1 ≤ w k ∧ w l ≤ w i + 1 := by
  obtain ⟨k, l, hik, hkl, hlj, hk, hl⟩ := h
  refine ⟨k, l, ?_, ?_, ?_, hk, hl⟩
  · by_contra! h
    have : k = i := by omega
    subst k
    omega
  · by_contra! h
    have : l = k := by omega
    subst l
    omega
  · by_contra! h
    have : j = l := by omega
    subst j
    omega

/-- Three overlapping height ranges support the recursive crooked traversal. -/
theorem crookedOn_three_pieces (w : ℕ → ℤ) {a b c : ℕ} {n : ℤ}
    (hab : a ≤ b) (_hbc : b ≤ c)
    (hleft : ∀ i ≤ a, 0 ≤ w i ∧ w i ≤ n - 1)
    (hmiddle : ∀ i, a ≤ i → i ≤ b → 1 ≤ w i ∧ w i ≤ n - 1)
    (hright : ∀ i, b ≤ i → i ≤ c → 1 ≤ w i ∧ w i ≤ n)
    (ha : w a = n - 1) (hb : w b = 1)
    (h₁ : CrookedOn w 0 a) (h₂ : CrookedOn w a b) (h₃ : CrookedOn w b c) :
    CrookedOn w 0 c := by
  intro i j _ hij hjc
  by_cases hia : i ≤ a
  · by_cases hja : j ≤ a
    · exact h₁ i j (Nat.zero_le i) hij hja
    · by_cases hjb : j ≤ b
      · have haj : a ≤ j := by omega
        have hi := hleft i hia
        have hj := hmiddle j haj hjb
        constructor
        · intro hgap
          obtain ⟨k, l, hik, hkl, hla, hk, hl⟩ :=
            (h₁ i a (Nat.zero_le i) hia le_rfl).1 (by omega)
          exact ⟨k, l, hik, hkl, by omega, by omega, hl⟩
        · intro hgap
          obtain ⟨k, l, hak, hkl, hlj, hk, hl⟩ :=
            (h₂ a j le_rfl haj hjb).2 (by omega)
          exact ⟨k, l, by omega, hkl, hlj, hk, by omega⟩
      · have hbj : b ≤ j := by omega
        have hi := hleft i hia
        have hj := hright j hbj hjc
        constructor
        · intro _
          exact ⟨a, b, hia, hab, hbj, by omega, by omega⟩
        · intro hgap
          obtain ⟨k, l, hak, hkl, hlb, hk, hl⟩ :=
            (h₂ a b le_rfl hab le_rfl).2 (by omega)
          exact ⟨k, l, by omega, hkl, by omega, by omega, by omega⟩
  · by_cases hib : i ≤ b
    · have hai : a ≤ i := by omega
      by_cases hjb : j ≤ b
      · exact h₂ i j hai hij hjb
      · have hbj : b ≤ j := by omega
        have hi := hmiddle i hai hib
        have hj := hright j hbj hjc
        constructor
        · intro hgap
          obtain ⟨k, l, hbk, hkl, hlj, hk, hl⟩ :=
            (h₃ b j le_rfl hbj hjc).1 (by omega)
          exact ⟨k, l, by omega, hkl, hlj, hk, by omega⟩
        · intro hgap
          obtain ⟨k, l, hik, hkl, hlb, hk, hl⟩ :=
            (h₂ i b hai hib le_rfl).2 (by omega)
          exact ⟨k, l, hik, hkl, by omega, by omega, hl⟩
    · exact h₃ i j (by omega) hij hjc

/-- A finite integer walk, allowed to pause but never to jump over an integer. -/
structure LatticeWalk where
  /-- The number of steps. -/
  length : ℕ
  /-- Values beyond the final step are immaterial. -/
  value : ℕ → ℤ
  /-- Consecutive values differ by at most one. -/
  step : ∀ i < length, |value (i + 1) - value i| ≤ 1

/-- Join walks whose endpoints agree. -/
def LatticeWalk.append (u v : LatticeWalk) (h : u.value u.length = v.value 0) : LatticeWalk where
  length := u.length + v.length
  value i := if i ≤ u.length then u.value i else v.value (i - u.length)
  step i hi := by
    by_cases hlt : i < u.length
    · simpa only [ite_eq_left (show i + 1 ≤ u.length by omega), ite_eq_left hlt.le]
        using u.step i hlt
    · by_cases heq : i = u.length
      · subst i
        simpa [h] using v.step 0 (by omega)
      · have hgt : ¬i ≤ u.length := by omega
        have hgt' : ¬i + 1 ≤ u.length := by omega
        rw [ite_eq_right hgt', ite_eq_right hgt,
          show i + 1 - u.length = (i - u.length) + 1 by omega]
        exact v.step (i - u.length) (by omega)

/-- The initial part of an appended walk is unchanged. -/
theorem LatticeWalk.append_at_left (u v : LatticeWalk) (h : u.value u.length = v.value 0)
    (i : ℕ) (hi : i ≤ u.length) : (u.append v h).value i = u.value i := by
  simp [append, hi]

/-- The final part of an appended walk is a translate of the second walk's indices. -/
theorem LatticeWalk.append_at_right (u v : LatticeWalk) (h : u.value u.length = v.value 0)
    (i : ℕ) (hi : u.length ≤ i) : (u.append v h).value i = v.value (i - u.length) := by
  by_cases heq : i = u.length
  · subst i
    simp [append, h]
  · simp [append, show ¬i ≤ u.length by omega]

/-- Reflect the heights of a walk about half of `n`. -/
def LatticeWalk.reflect (u : LatticeWalk) (n : ℤ) : LatticeWalk where
  length := u.length
  value i := n - u.value i
  step i hi := by
    convert u.step i hi using 1
    rw [show n - u.value (i + 1) - (n - u.value i) = -(u.value (i + 1) - u.value i) by ring,
      abs_neg]

/-- Translate the heights of a walk. -/
def LatticeWalk.translate (u : LatticeWalk) (n : ℤ) : LatticeWalk where
  length := u.length
  value i := n + u.value i
  step i hi := by simpa only [add_sub_add_left_eq_sub] using u.step i hi

/-- Unit steps cannot skip an integer level between two upward endpoint values. -/
theorem LatticeWalk.intermediate_up (w : LatticeWalk) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ w.length) {z : ℤ} (hi : w.value i ≤ z) (hz : z ≤ w.value j) :
    ∃ k, i ≤ k ∧ k ≤ j ∧ w.value k = z := by
  induction j, hij using Nat.le_induction with
  | base => exact ⟨i, le_rfl, le_rfl, by omega⟩
  | succ j hij ih =>
    by_cases hzj : z ≤ w.value j
    · obtain ⟨k, hik, hkj, hk⟩ := ih (by omega) hzj
      exact ⟨k, hik, by omega, hk⟩
    · have hs := (abs_le.mp (w.step j (by omega))).2
      exact ⟨j + 1, by omega, le_rfl, by omega⟩

/-- Unit steps cannot skip an integer level between two downward endpoint values. -/
theorem LatticeWalk.intermediate_down (w : LatticeWalk) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ w.length) {z : ℤ} (hi : z ≤ w.value i) (hz : w.value j ≤ z) :
    ∃ k, i ≤ k ∧ k ≤ j ∧ w.value k = z := by
  obtain ⟨k, hik, hkj, hk⟩ := (w.reflect 0).intermediate_up hij hj
    (z := -z) (by dsimp [reflect]; omega) (by dsimp [reflect]; omega)
  exact ⟨k, hik, hkj, by dsimp [reflect] at hk; omega⟩

/-- Crooked upward passages visit the two required integer levels in reversed order. -/
theorem LatticeWalk.exact_up_turn (w : LatticeWalk) {i j : ℕ} (hj : j ≤ w.length)
    (hturn : UpTurn w.value i j) (hgap : w.value i + 2 < w.value j) :
    ∃ k l, i < k ∧ k < l ∧ l < j ∧ w.value k = w.value j - 1 ∧
      w.value l = w.value i + 1 := by
  obtain ⟨k, l, hik, hkl, hlj, hk, hl⟩ := hturn
  obtain ⟨a, hia, hak, ha⟩ := w.intermediate_up hik (by omega) (by omega) hk
  obtain ⟨b, hkb, hbl, hb⟩ := w.intermediate_down hkl (by omega) (by omega) hl
  refine ⟨a, b, ?_, ?_, ?_, ha, hb⟩
  · by_contra! h
    have : a = i := by omega
    subst a
    omega
  · by_contra! h
    have : a = b := by omega
    subst a
    omega
  · by_contra! h
    have : b = j := by omega
    subst b
    omega

/-- A crooked unit-step traversal from zero to a specified nonnegative height. -/
structure CrookedWalk (n : ℕ) extends LatticeWalk where
  /-- The first value is zero. -/
  start : value 0 = 0
  /-- The last value is the specified height. -/
  finish : value length = n
  /-- All values remain between the endpoints. -/
  bounds : ∀ i ≤ length, 0 ≤ value i ∧ value i ≤ n
  /-- Every long passage has a reversed pair of near-endpoint visits. -/
  crooked : CrookedOn value 0 length

/-- Traversals of height at most two are crooked without any return condition. -/
def CrookedWalk.small (n : ℕ) (hn : n ≤ 2) : CrookedWalk n where
  length := n
  value i := i
  step i _ := by simp
  start := by simp
  finish := rfl
  bounds i hi := by exact_mod_cast And.intro (Nat.zero_le i) hi
  crooked := by
    intro i j _ hij hjn
    constructor <;> intro hgap <;> dsimp only at hgap <;> omega

/-- The recursive three-piece construction increases the traversed height by one. -/
def CrookedWalk.next (n : ℕ) (u : CrookedWalk (n + 2)) (v : CrookedWalk (n + 1)) :
    CrookedWalk (n + 3) := by
  let m := v.toLatticeWalk.reflect (n + 2)
  let t := u.toLatticeWalk.translate 1
  have h₁ : u.value u.length = m.value 0 := by
    simp [m, LatticeWalk.reflect, u.finish, v.start]
  let q := u.toLatticeWalk.append m h₁
  have hq : q.length = u.length + v.length := rfl
  have h₂ : q.value q.length = t.value 0 := by
    rw [LatticeWalk.append_at_right _ _ h₁ _ (by omega)]
    simp [q, m, t, LatticeWalk.append, LatticeWalk.reflect, LatticeWalk.translate,
      v.finish, u.start]
  let w := q.append t h₂
  have hw : w.length = u.length + v.length + u.length := rfl
  have wa (i : ℕ) (hi : i ≤ u.length) : w.value i = u.value i := by
    rw [LatticeWalk.append_at_left _ _ h₂ _ (by omega),
      LatticeWalk.append_at_left _ _ h₁ _ hi]
  have wb (i : ℕ) (ha : u.length ≤ i) (hb : i ≤ u.length + v.length) :
      w.value i = (n + 2 : ℤ) - v.value (i - u.length) := by
    rw [LatticeWalk.append_at_left _ _ h₂ _ (by exact hb),
      LatticeWalk.append_at_right _ _ h₁ _ ha]
    rfl
  have wc (i : ℕ) (hi : u.length + v.length ≤ i) :
      w.value i = 1 + u.value (i - (u.length + v.length)) := by
    rw [LatticeWalk.append_at_right _ _ h₂ _ hi]
    rfl
  have hleft (i : ℕ) (hi : i ≤ u.length) :
      0 ≤ w.value i ∧ w.value i ≤ (n + 3 : ℤ) - 1 := by
    rw [wa i hi]
    have h := u.bounds i hi
    push_cast at h
    omega
  have hmiddle (i : ℕ) (ha : u.length ≤ i) (hb : i ≤ u.length + v.length) :
      1 ≤ w.value i ∧ w.value i ≤ (n + 3 : ℤ) - 1 := by
    rw [wb i ha hb]
    have h := v.bounds (i - u.length) (by omega)
    push_cast at h
    omega
  have hright (i : ℕ) (ha : u.length + v.length ≤ i) (hb : i ≤ w.length) :
      1 ≤ w.value i ∧ w.value i ≤ (n + 3 : ℤ) := by
    rw [wc i ha]
    have h := u.bounds (i - (u.length + v.length)) (by omega)
    push_cast at h
    omega
  refine
    { w with
      start := ?_
      finish := ?_
      bounds := ?_
      crooked := ?_ }
  · rw [wa 0 (Nat.zero_le _), u.start]
  · rw [wc w.length (by omega)]
    have hl : w.length - (u.length + v.length) = u.length := by omega
    rw [hl, u.finish]
    push_cast
    omega
  · intro i hi
    by_cases hia : i ≤ u.length
    · have h := hleft i hia
      push_cast
      omega
    · by_cases hib : i ≤ u.length + v.length
      · have h := hmiddle i (by omega) hib
        push_cast
        omega
      · have h := hright i (by omega) hi
        push_cast
        omega
  · apply crookedOn_three_pieces w.value
      (a := u.length) (b := u.length + v.length) (n := (n + 3 : ℤ))
      (by omega) (by omega) hleft hmiddle hright
    · rw [wa u.length le_rfl, u.finish]
      push_cast
      omega
    · rw [wb (u.length + v.length) (by omega) le_rfl]
      simp [v.finish]
    · exact u.crooked.congr fun i _ hi ↦ (wa i hi).symm
    · exact ((v.crooked.reflect (n + 2)).shift u.length).congr
        fun i hi hj ↦ (wb i hi hj).symm
    · have h := ((u.crooked.translate 1).shift (u.length + v.length)).congr
        (v := w.value) fun i hi _ ↦ (wc i hi).symm
      exact h

/-- A finite crooked integer traversal exists for every height. -/
def crookedWalk : (n : ℕ) → CrookedWalk n
  | 0 => CrookedWalk.small 0 (by omega)
  | 1 => CrookedWalk.small 1 (by omega)
  | 2 => CrookedWalk.small 2 (by omega)
  | n + 3 => CrookedWalk.next n (crookedWalk (n + 2)) (crookedWalk (n + 1))

/-- Every passage has reversed visits within two integer levels of its endpoints. -/
theorem CrookedWalk.return_levels {n : ℕ} (w : CrookedWalk n) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ w.length) :
    ∃ k l, i ≤ k ∧ k ≤ l ∧ l ≤ j ∧
      |w.value k - w.value j| ≤ 2 ∧ |w.value l - w.value i| ≤ 2 := by
  by_cases hup : w.value i + 2 < w.value j
  · obtain ⟨k, l, hik, hkl, hlj, hk, hl⟩ := w.toLatticeWalk.exact_up_turn hj
      ((w.crooked i j (Nat.zero_le _) hij hj).1 hup) hup
    exact ⟨k, l, hik.le, hkl.le, hlj.le, abs_le.mpr ⟨by omega, by omega⟩,
      abs_le.mpr ⟨by omega, by omega⟩⟩
  · by_cases hdown : w.value j + 2 < w.value i
    · have hc := w.crooked.reflect 0
      obtain ⟨k, l, hik, hkl, hlj, hk, hl⟩ := (w.toLatticeWalk.reflect 0).exact_up_turn hj
        ((hc i j (Nat.zero_le _) hij hj).1 (by dsimp; omega))
        (by dsimp [LatticeWalk.reflect]; omega)
      dsimp [LatticeWalk.reflect] at hk hl
      exact ⟨k, l, hik.le, hkl.le, hlj.le, abs_le.mpr ⟨by omega, by omega⟩,
        abs_le.mpr ⟨by omega, by omega⟩⟩
    · exact ⟨i, j, le_rfl, hij, le_rfl, abs_le.mpr ⟨by omega, by omega⟩,
        abs_le.mpr ⟨by omega, by omega⟩⟩

end TopologyByExample.PseudoArcChains
