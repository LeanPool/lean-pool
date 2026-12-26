/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.DBonacciShifts.MultinacciSpec

/-!
# Cut positions in finite substitution blocks

Uniform addresses and common prefixes for arbitrary d ≥ 2.
-/

@[expose] public section

namespace Multinacci

variable {d : ℕ}

/-- Concatenate the blocks from depth k − 1 down to depth zero. -/
def stem (d : ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => block d k 0 ++ stem d k

theorem stem_length (k : ℕ) : (stem d k).length = cut d k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [stem, cut, ih, weight, Nat.add_comm]

theorem block_pos (d k x : ℕ) : 0 < (block d k x).length := by
  induction k generalizing x with
  | zero => simp [block]
  | succ k ih =>
    have := ih 0
    rw [block, subst]
    split <;> simp <;> omega

theorem cut_mono {k l : ℕ} (h : k ≤ l) : cut d k ≤ cut d l := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [cut]; omega

theorem cut_ge (d k : ℕ) : k ≤ cut d k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have h : 0 < weight d k := block_pos d k 0
    rw [cut]
    omega

theorem cut_pow (d k : ℕ) : cut d k < 2 ^ k := by
  have bound (j x : ℕ) : (block d j x).length ≤ 2 ^ j := by
    induction j generalizing x with
    | zero => simp [block]
    | succ j ih =>
      have := ih 0
      have := ih (x + 1)
      rw [block, subst]
      split <;> simp [Nat.pow_succ] <;> omega
  induction k with
  | zero => simp [cut]
  | succ k ih =>
    have := bound k 0
    rw [cut, weight, Nat.pow_succ]
    omega

theorem spell_at (k x i : ℕ) (hi : i < (block d k x).length) :
    ∃ w, List.length w = k ∧ legal d x w = true ∧ value d w = i := by
  induction k generalizing i x with
  | zero =>
    have hi0 : i = 0 := by simpa [block] using hi
    exact ⟨[], rfl, rfl, by simp [value, hi0]⟩
  | succ k ih =>
    by_cases lt : i < weight d k
    · obtain ⟨w, len, h, v⟩ := ih 0 i lt
      exact ⟨false :: w, congrArg Nat.succ len, h, by simp [value, v]⟩
    unfold weight at lt
    rw [block, subst] at hi
    split at hi
    next h =>
      simp at hi
      obtain ⟨w, len, leg, v⟩ := ih (x + 1) (i - weight d k) (by unfold weight; omega)
      refine ⟨true :: w, congrArg Nat.succ len, by simp [legal, h, leg], ?_⟩
      simp [value, len, v, weight]
      omega
    next => simp at hi; omega

theorem spell (k i : ℕ) (hi : i < weight d k) :
    ∃ w, List.length w = k ∧ legal d 0 w = true ∧ value d w = i :=
  spell_at k 0 i hi

theorem in_block (w : List Bool) (x : ℕ) (h : legal d x w = true) :
    value d w < (block d w.length x).length := by
  induction w generalizing x with
  | nil => simp [block, value]
  | cons bit w ih =>
    rw [List.length_cons, block, subst]
    cases bit with
    | false =>
      have := ih 0 h
      split <;> simp [value] <;> omega
    | true =>
      rw [legal] at h
      split
      next b =>
        rw [ite_eq_left b] at h
        simpa [value, weight] using ih (x + 1) h
      next b => simp [b] at h

/-- Advance to the next letter, wrapping around at d. -/
def rotate (d x : ℕ) := if x + 1 < d then x + 1 else 0

/-- Apply the cyclic letter update k times. -/
def turn (d : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => turn d k (rotate d x)

theorem rot_lt (x : ℕ) (h : x < d) : rotate d x < d := by
  unfold rotate
  split <;> omega

theorem turn_inj (k x y : ℕ) (hx : x < d) (hy : y < d)
    (h : turn d k x = turn d k y) : x = y := by
  induction k generalizing x y with
  | zero => exact h
  | succ k ih =>
    have e := ih _ _ (rot_lt x hx) (rot_lt y hy) h
    unfold rotate at e
    split_ifs at e <;> omega

/-- A two-letter word beginning with x and its chosen successor. -/
def pair (x : ℕ) : List ℕ := [x, if x = 0 then 1 else 0]

theorem next_pair (hd : 2 ≤ d) (x : ℕ) :
    0 :: pair (rotate d x) <+: (pair x).flatMap (subst d) := by
  by_cases h : x + 1 < d
  · simp [pair, rotate, h, subst]
    split_ifs <;> simp
  have hn : x ≠ 0 := by omega
  have h1 : 1 < d := hd
  simp [pair, rotate, h, subst, hn, h1]

theorem expand_prefix (d k : ℕ) {s t : List ℕ} (p : s <+: t) :
    s.flatMap (block d k) <+: t.flatMap (block d k) := by
  obtain ⟨z, rfl⟩ := p
  exact ⟨z.flatMap (block d k), by simp⟩

theorem put {s t : List ℕ} (w : List ℕ) (h : s <+: t) :
    w ++ s <+: w ++ t := by
  obtain ⟨z, rfl⟩ := h
  exact ⟨z, by simp⟩

theorem first_diff (hd : 2 ≤ d) (k x : ℕ) :
    stem d k ++ [turn d k x] <+: (pair x).flatMap (block d k) := by
  induction k generalizing x with
  | zero => simp [stem, turn, pair, block]
  | succ k ih =>
    rw [stem, turn, List.append_assoc]
    refine (put _ (ih (rotate d x))).trans ?_
    simpa only [List.flatMap_cons, List.flatMap_assoc, block] using
      expand_prefix d k (next_pair hd x)

theorem expand_depth (k j x : ℕ) :
    (block d j x).flatMap (block d k) = block d (k + j) x := by
  induction j generalizing x with
  | zero => simp [block]
  | succ j ih =>
    rw [← Nat.add_assoc, block, List.flatMap_assoc]
    conv => rhs; rw [block]
    simp only [ih]

/-- A word of i ones followed by a zero. -/
def access (i : ℕ) : List Bool := List.replicate i true ++ [false]

/-- The prefix obtained by repeatedly appending a zero and applying the substitution. -/
def before (d : ℕ) : ℕ → List ℕ
  | 0 => []
  | i + 1 => (before d i ++ [0]).flatMap (subst d)

theorem lifted (w : List ℕ) :
    w.flatMap (subst d) = w.flatMap (block d 1) := by
  have eq : subst d = block d 1 := by
    funext x
    rw [block]
    simp [subst, block]
  rw [eq]

theorem before_succ (i : ℕ) :
    before d (i + 1) = block d (i + 1) 0 ++ before d i := by
  induction i with
  | zero =>
    change ([0] : List ℕ).flatMap (subst d) = block d 1 0 ++ []
    rw [lifted]
    simp
  | succ i ih =>
    change (before d (i + 1) ++ [0]).flatMap (subst d) = _
    rw [ih, List.append_assoc, List.flatMap_append]
    rw [lifted (block d (i + 1) 0), expand_depth, Nat.add_comm 1]
    rw [← ih]; rfl

theorem access_prefix (hd : 2 ≤ d) (i : ℕ) (hi : i < d) :
    before d i ++ 0 :: pair (rotate d i) <+: block d (2 + i) 0 := by
  induction i with
  | zero =>
    have h1 : 1 < d := hd
    simp [before, block, subst, pair, rotate, h1]
    split <;> simp
  | succ i ih =>
    have pf := expand_prefix d 1 (ih (by omega))
    rw [expand_depth, Nat.add_comm 1, ← lifted, List.flatMap_append,
      List.flatMap_cons] at pf
    rw [← Nat.add_assoc, before, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.append_assoc]
    refine (put _ (put _ ?_)).trans pf
    have nxt := next_pair hd (rotate d i)
    have h : rotate d i = i + 1 := ite_eq_left hi
    rw [h] at nxt ⊢
    exact nxt

theorem access_value (i : ℕ) (u : List Bool) :
    value d (access i ++ u) =
      ((before d i).flatMap (block d u.length)).length + value d u := by
  induction i with
  | zero => simp [access, before, value]
  | succ i ih =>
    have step : access (i + 1) = true :: access i := by simp [access, List.replicate_succ]
    rw [step, List.cons_append, value, ite_eq_left rfl, ih, before_succ,
        List.flatMap_append, expand_depth, List.length_append]
    simp only [access, List.length_append, List.length_replicate, List.length_singleton, weight]
    rw [Nat.add_comm (i + 1) u.length, Nat.add_assoc]

theorem legal_prefix (i x : ℕ) (hx : x < d) (u : List Bool) :
    legal d x (List.replicate i true ++ false :: u) =
      if x + i < d then legal d 0 u else false := by
  induction i generalizing x with
  | zero => simp [legal, hx]
  | succ i ih =>
    rw [List.replicate_succ, List.cons_append, legal]
    split
    next lt => rw [ih _ lt]; split_ifs <;> first | rfl | omega
    next ge => rw [ite_eq_right (by omega)]

theorem access_legal (i : ℕ) (hi : i < d) (u : List Bool) :
    legal d 0 (access i ++ u) = legal d 0 u := by
  rw [access, List.append_assoc, List.singleton_append, legal_prefix i 0 (by omega),
      Nat.zero_add, ite_eq_left hi]

theorem grow (hd : 2 ≤ d) (k : ℕ) : k + 1 ≤ (block d k 0).length := by
  induction k with
  | zero => simp [block]
  | succ k ih =>
    have := block_pos d k 1
    simp [block, subst, show 1 < d from hd]
    omega

theorem prefix_depth (hd : 2 ≤ d) {k l : ℕ} (h : k ≤ l) :
    block d k 0 <+: block d l 0 := by
  induction h with
  | refl => exact ⟨[], List.append_nil _⟩
  | step h ih => apply ih.trans; simp [block, subst, show 1 < d from hd]

theorem stable (hd : 2 ≤ d) {i k : ℕ} (hi : i < (block d k 0).length) :
    letterAt d i = (block d k 0)[i]? := by
  unfold letterAt
  rcases le_total k (i + 1) with h | h
  · obtain ⟨z, e⟩ := prefix_depth hd h
    rw [← e, List.getElem?_append_left hi]
  obtain ⟨z, e⟩ := prefix_depth hd h
  rw [← e, List.getElem?_append_left (show i < (block d (i + 1) 0).length from by
    have := grow hd (i + 1); omega)]

theorem address (hd : 2 ≤ d) (k x : ℕ) (hx : x < d) :
    (before d x).flatMap (block d k) ++ (stem d (k + 1) ++ [turn d (k + 1) x])
      <+: block d (k + (2 + x)) 0 := by
  rw [← expand_depth, stem, turn, List.append_assoc]
  refine (put _ (put (block d k 0) (first_diff hd k _))).trans ?_
  simpa only [List.flatMap_append, List.flatMap_cons] using
    expand_prefix d k (access_prefix hd x hx)

theorem read_at (hd : 2 ≤ d) (k i x : ℕ) (hx : x < d) (h : i ≤ cut d (k + 1)) :
    letterAt d (((before d x).flatMap (block d k)).length + i) =
      (stem d (k + 1) ++ [turn d (k + 1) x])[i]? := by
  have p := address hd k x hx
  have lt : i < (stem d (k + 1) ++ [turn d (k + 1) x]).length := by simp [stem_length]; omega
  have bd := p.length_le
  rw [List.length_append] at bd
  rw [stable hd (k := k + (2 + x)) (by omega)]
  obtain ⟨z, e⟩ := p
  rw [← e, List.getElem?_append_left (by rw [List.length_append]; omega),
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

theorem last_split (hd : 2 ≤ d) (s k : ℕ) (lo : cut d k < s) (hi : s ≤ cut d (k + 1)) :
    ∃ u : List Bool, u.length = k ∧
      Function.Injective (fun x : Fin d => shiftedBy d s (access x.val ++ u)) ∧
      ∀ v : List Bool, u.length < v.length → ∀ x y : Fin d,
        shiftedBy d s (access x.val ++ v) = shiftedBy d s (access y.val ++ v) := by
  obtain ⟨u, rfl, leg, hu⟩ := spell k (cut d (k + 1) - s) (d := d) (by rw [cut] at hi ⊢; omega)
  refine ⟨u, rfl, ?_, ?_⟩
  · have eq (x : Fin d) : shiftedBy d s (access x.val ++ u) =
        some (turn d (u.length + 1) x.val) := by
      rw [shiftedBy, access_legal _ x.isLt, ite_eq_left leg, access_value, Nat.add_assoc, hu,
        Nat.sub_add_cancel hi, read_at hd _ _ _ x.isLt le_rfl,
        List.getElem?_append_right (by rw [stem_length]), stem_length, Nat.sub_self]
      rfl
    intro x y h
    simp only [eq, Option.some.injEq] at h
    exact Fin.ext (turn_inj _ _ _ x.isLt y.isLt h)
  intro v hv x y
  simp only [shiftedBy, access_legal _ x.isLt, access_legal _ y.isLt]
  by_cases valid : legal d 0 v = true
  · have dv : value d v < weight d v.length := in_block v 0 valid
    have slack : cut d (u.length + 1) ≤ cut d v.length := cut_mono hv
    have bound : value d v + s < cut d (v.length + 1) := by rw [cut]; omega
    rw [ite_eq_left valid, ite_eq_left valid, access_value, access_value,
      Nat.add_assoc, Nat.add_assoc,
      read_at hd _ _ _ x.isLt bound.le, read_at hd _ _ _ y.isLt bound.le,
      List.getElem?_append_left (by rw [stem_length]; exact bound),
      List.getElem?_append_left (by rw [stem_length]; exact bound)]
  rw [ite_eq_right valid, ite_eq_right valid]

end Multinacci
