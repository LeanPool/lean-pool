/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.DBonacciShifts.CanonicalPoint

/-!
# Observing the phase and completing the machine

The phase of a legal prefix is observable with one common legal suffix, even when the
automaton has arbitrary behavior on forbidden words.
-/

@[expose] public section

namespace Multinacci.CanonicalPoint

variable {d s : ℕ}

/-- Length of the final run of ones, starting with an incoming run of length a. -/
def lastOnes (a : ℕ) : List Bool → ℕ
  | [] => a
  | false :: p => lastOnes 0 p
  | true :: p => lastOnes (a + 1) p

theorem last_lt {a : ℕ} (ha : a < d) (p : List Bool) (h : legal d a p = true) :
    lastOnes a p < d := by
  induction p generalizing a with
  | nil => exact ha
  | cons b p ih =>
    cases b with
    | false => exact ih (by omega : 0 < d) h
    | true =>
      have e : a + 1 < d := by by_contra ne; simp [legal, ne] at h
      exact ih e (by simpa [legal, e] using h)

theorem last_append (a : ℕ) (p w : List Bool) :
    lastOnes a (p ++ w) = lastOnes (lastOnes a p) w := by
  induction p generalizing a with
  | nil => rfl
  | cons b p ih => cases b <;> simp [lastOnes, ih]

theorem legal_append (a : ℕ) (p w : List Bool) :
    legal d a (p ++ w) = (legal d a p && legal d (lastOnes a p) w) := by
  induction p generalizing a with
  | nil => simp [legal, lastOnes]
  | cons b p ih =>
    cases b
    · exact ih 0
    by_cases lt : a + 1 < d <;> simp [legal, lastOnes, lt, ih]

theorem adjacent (hd : 2 ≤ d) (a b : ℕ) (h : a = 0 ∨ b = 0) :
    0 :: pair (rotate d a) <+: [a, b].flatMap (subst d) := by
  by_cases ha : a + 1 < d
  · by_cases hb : b + 1 < d <;> simp [rotate, pair, subst, ha, hb]
  have z : b = 0 := by omega
  subst b
  simp [rotate, pair, subst, ha, show 1 < d from hd]

theorem marker (hd : 2 ≤ d) (a b k : ℕ) (h : a = 0 ∨ b = 0) :
    stem d k ++ [turn d k a] <+: [a, b].flatMap (block d k) := by
  cases k with
  | zero => simp [stem, turn, block]
  | succ k =>
    rw [stem, turn, List.append_assoc]
    refine (put _ (first_diff hd k (rotate d a))).trans ?_
    simpa only [List.flatMap_cons, List.flatMap_assoc, List.flatMap_append,
      List.flatMap_nil, block] using
      expand_prefix d k (adjacent hd a b h)

/-- Descending by a prefix p shifts the address of the next block by
value(p u) minus value(u). Retain a second letter for possible overflow. -/
theorem locate (hd : 2 ≤ d) (p u : List Bool) (a b : ℕ) (h : a = 0 ∨ b = 0)
    (valid : legal d a p = true) :
    ∃ z : List ℕ, z.length + value d u = value d (p ++ u) ∧
      z ++ (stem d u.length ++ [turn d u.length (lastOnes a p)]) <+:
        [a, b].flatMap (block d (p ++ u).length) := by
  induction p generalizing a b with
  | nil => exact ⟨[], by simp, marker hd a b _ h⟩
  | cons bit w ih =>
    have step := expand_prefix d (w ++ u).length (adjacent hd a b h)
    rw [List.cons_append, List.length_cons]
    have refineBlock :
        (0 :: pair (rotate d a)).flatMap (block d (w ++ u).length) <+:
          [a, b].flatMap (block d ((w ++ u).length + 1)) := by
      simpa only [List.flatMap_cons, List.flatMap_assoc, List.flatMap_append,
        List.flatMap_nil, block] using step
    cases bit with
    | false =>
      obtain ⟨z, l, r⟩ := ih 0 (rotate d a) (Or.inl rfl) valid
      refine ⟨z, by simpa [value] using l, r.trans ?_⟩
      refine List.IsPrefix.trans ?_ refineBlock
      apply expand_prefix
      simp [pair]
    | true =>
      have ha : a + 1 < d := by by_contra ne; simp [legal, ne] at valid
      obtain ⟨z, l, r⟩ := ih (a + 1) 0 (Or.inr rfl) (by simpa [legal, ha] using valid)
      refine ⟨block d (w ++ u).length 0 ++ z, ?_, ?_⟩
      · rw [List.length_append, Nat.add_assoc, l]
        simp [value, weight]
      · rw [List.append_assoc]
        refine (put _ r).trans ?_
        simpa [pair, rotate, ha] using refineBlock

theorem at_probe (hd : 2 ≤ d) (p u : List Bool) (hp : legal d 0 p = true)
    (hit : value d u + s = cut d u.length) :
    letterAt d (value d (p ++ u) + s) = some (turn d u.length (lastOnes 0 p)) := by
  obtain ⟨z, l, r⟩ := locate hd p u 0 1 (Or.inl rfl) hp
  have t : [0, 1] = block d 1 0 := by simp [block, subst, show 1 < d from hd]
  rw [t, expand_depth] at r
  have bd := r.length_le
  simp only [List.length_append, stem_length, List.length_singleton] at bd
  rw [← l, Nat.add_assoc, hit, stable hd (k := (p ++ u).length + 1)
    (by rw [List.length_append]; omega)]
  obtain ⟨v, e⟩ := r
  rw [← e, List.getElem?_append_left (by simp [stem_length]),
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_right (by rw [stem_length]), stem_length, Nat.sub_self]
  rfl

/-- The suffix is legal for every incoming run length. -/
def safeProbe (d : ℕ) (w : List Bool) := ∀ a, legal d a w = true

theorem probe_exists (d s : ℕ) :
    ∃ u : List Bool, safeProbe d u ∧ value d u + s = cut d u.length := by
  cases Nat.eq_zero_or_pos s with
  | inl hz =>
    subst s
    exact ⟨[], fun _ => rfl, rfl⟩
  | inr pos =>
    obtain ⟨j, lo, hi⟩ := bracket d pos
    obtain ⟨w, rfl, hw, hv⟩ := spell j (cut d (j + 1) - s) (d := d) (by rw [cut] at hi ⊢; omega)
    refine ⟨false :: w, fun _ => hw, ?_⟩
    simp only [value, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, List.length_cons]
    omega

theorem unshifted (hd : 2 ≤ d) (p : List Bool) (hp : legal d 0 p = true) :
    shiftedBy d 0 p = some (lastOnes 0 p) := by
  have z := at_probe hd p [] hp (s := 0) rfl
  simpa [shiftedBy, hp, turn] using z

theorem positive_access (hd : 2 ≤ d) (s : ℕ) :
    ∃ r : List Bool, ∀ w, legal d 0 w = true →
      legal d 0 (true :: (r ++ w)) = true ∧
      shiftedBy d s (true :: (r ++ w)) = shiftedBy d s w := by
  cases Nat.eq_zero_or_pos s with
  | inl hz =>
    subst s
    refine ⟨[false], fun w hw => ?_⟩
    have hv : legal d 0 (true :: ([false] ++ w)) = true := by
      simp [legal, show 1 < d from hd, hw]
    exact ⟨hv, (unshifted hd _ hv).trans (unshifted hd _ hw).symm⟩
  | inr pos =>
    obtain ⟨_, ⟨r, rfl⟩, hh⟩ := reset hd pos
    exact ⟨r, fun w hw => ⟨(hh w).2.trans hw, (hh w).1⟩⟩

variable {n : ℕ} (m : Machine n)

/-- For every shift, the canonical machine can be entered at a state
from which even legal padded words and the empty word are answered. -/
theorem reenter (hd : 2 ≤ d) (s : ℕ)
    (ok : ∀ v, legal d 0 (true :: v) = true →
      observe m (true :: v) = shiftedBy d s (true :: v)) :
    ∃ q : Fin n, ∀ w, legal d 0 w = true →
      response m (some q) w = shiftedBy d s w := by
  obtain ⟨r, h⟩ := positive_access hd s
  have e (w : List Bool) (hw : legal d 0 w = true) :
      response m (reach m (true :: r)) w = shiftedBy d s w := by
    have a : observe m ((true :: r) ++ w) = shiftedBy d s w :=
      (ok _ (h w hw).1).trans (h w hw).2
    rw [observe, run_join] at a
    exact a
  cases hx : reach m (true :: r) with
  | none =>
    have a := e [] rfl
    rw [hx] at a
    exact (defined hd (0 + s) a.symm).elim
  | some q =>
    refine ⟨q, fun w hw => ?_⟩
    rw [← hx]
    exact e w hw

/-- Start at q and remove transitions on one identified by the chosen suffix. -/
def restrictOne (d : ℕ) (q : Fin n) (u : List Bool) : Machine n where
  start := q
  step r bit :=
    if bit = true ∧ response m (some r) u = some (turn d u.length (d - 1)) then none
    else m.step r bit
  output := m.output

/-- Even states reached on different lengths must have a unique phase:
a single probe is legal from each such phase. -/
theorem phase_reply (hd : 2 ≤ d) {q : Fin n}
    (ok : ∀ w, legal d 0 w = true → response m (some q) w = shiftedBy d s w)
    {u : List Bool} (good : safeProbe d u) (hit : value d u + s = cut d u.length)
    (p : List Bool) (hp : legal d 0 p = true) :
    response m (run m (some q) p) u = some (turn d u.length (lastOnes 0 p)) := by
  have hv : legal d 0 (p ++ u) = true := by rw [legal_append, hp, good]; rfl
  have ht := ok (p ++ u) hv
  rw [response, run_join, shiftedBy, ite_eq_left hv, at_probe hd p u hp hit] at ht
  exact ht

theorem restrict_run (hd : 2 ≤ d) {q : Fin n}
    (ok : ∀ w, legal d 0 w = true → response m (some q) w = shiftedBy d s w)
    {u : List Bool} (good : safeProbe d u) (hit : value d u + s = cut d u.length)
    (p : List Bool) :
    run (restrictOne m d q u) (some q) p =
      if legal d 0 p then run m (some q) p else none := by
  induction p using List.reverseRecOn with
  | nil => rfl
  | append_singleton p bit ih =>
    rw [run_join, run_join m, ih, legal_append]
    by_cases h : legal d 0 p = true
    · have hx := last_lt (by omega : 0 < d) p h
      have e := phase_reply m hd ok good hit p h
      cases hr : run m (some q) p with
      | none =>
        rw [hr, response, dead] at e
        simp at e
      | some r =>
        rw [hr] at e
        cases bit with
        | false => simp [h, run, legal, restrictOne]
        | true =>
          have he : response m (some r) u = some (turn d u.length (d - 1)) ↔
              lastOnes 0 p = d - 1 := by
            rw [e, Option.some.injEq]
            exact ⟨turn_inj u.length _ _ hx (by omega), fun h => by rw [h]⟩
          by_cases last : lastOnes 0 p = d - 1
          · simp [h, legal, run, restrictOne, he, last, show ¬d - 1 + 1 < d by omega]
          · have valid : lastOnes 0 p + 1 < d := by omega
            simp [h, legal, run, restrictOne, he, last, valid]
    · simp [h, run]

/-- Correctness on positive canonical inputs suffices, at the same state
budget, for correctness with padding and exact rejection. -/
theorem complete (d s : ℕ) (hd : 2 ≤ d) (n : ℕ) (a : Machine n)
    (ok : ∀ v, legal d 0 (true :: v) = true →
      observe a (true :: v) = shiftedBy d s (true :: v)) :
    ∃ b : Machine n, b.output = a.output ∧
      (∀ r, b.step r false = a.step r false) ∧
      (∀ r, b.step r true = a.step r true ∨ b.step r true = none) ∧
      ∀ w, observe b w = shiftedBy d s w := by
  obtain ⟨q, hq⟩ := reenter a hd s ok
  obtain ⟨u, hu, hit⟩ := probe_exists d s
  refine ⟨restrictOne a d q u, rfl, ?_, ?_, fun w => ?_⟩
  · intro r
    simp [restrictOne]
  · intro r
    simp only [restrictOne]
    split <;> simp
  change (run (restrictOne a d q u) (some q) w).map a.output = shiftedBy d s w
  rw [restrict_run a hd hq hu hit]
  by_cases hw : legal d 0 w = true
  · rw [ite_eq_left hw]
    exact hq _ hw
  · simp [hw, shiftedBy]

theorem same_budget (d s : ℕ) (hd : 2 ≤ d) (n : ℕ) :
    (∃ a : Machine n, ∀ v, legal d 0 (true :: v) = true →
        observe a (true :: v) = shiftedBy d s (true :: v)) ↔
    (∃ b : Machine n, ∀ w, observe b w = shiftedBy d s w) := by
  constructor
  · rintro ⟨a, ok⟩
    obtain ⟨b, _, _, _, h⟩ := complete d s hd n a ok
    exact ⟨b, h⟩
  · rintro ⟨b, ok⟩
    exact ⟨b, fun v _ => ok (true :: v)⟩

theorem full_bound (d s k : ℕ) (hd : 2 ≤ d) (hs : cut d k < s)
    (n : ℕ) (a : Machine n)
    (ok : ∀ v, legal d 0 (true :: v) = true →
      observe a (true :: v) = shiftedBy d s (true :: v)) :
    d + (d - 1) * (k + 1) ≤ n := by
  obtain ⟨b, _, _, _, h⟩ := complete d s hd n a ok
  exact lower d s k hd hs n b h

theorem inclusive (d s k : ℕ) (hd : 2 ≤ d) (hs : cut d k ≤ s)
    (n : ℕ) (a : Machine n)
    (ok : ∀ v, legal d 0 (true :: v) = true →
      observe a (true :: v) = shiftedBy d s (true :: v)) :
    d + (d - 1) * k ≤ n := by
  cases k with
  | zero =>
    obtain ⟨b, _, _, _, h⟩ := complete d s hd n a ok
    have := phases b hd h 0
    have := at_zero b
    omega
  | succ i =>
    have h : 0 < weight d i := block_pos d i 0
    rw [cut] at hs
    exact full_bound d s i hd (by omega) n a ok

end Multinacci.CanonicalPoint
