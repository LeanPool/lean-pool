/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.FactorialInput

/-!
# Two cycles for the factorial construction

The first nonzero digit chooses an entry point on a cycle of length t or t + 1. Subsequent
digits count down, so a common suffix tests the two phases.
-/

@[expose] public section

namespace FactorBound.Witness

/-- The index of one permutation block. -/
abbrev Code (t : ℕ) := Fin t.factorial

/-- One map on t positions for each block. -/
abbrev Family (t : ℕ) := Code t → Fin t → Fin t

/-- A start state and two disjoint cycles. -/
abbrev State (t : ℕ) := Option (ZMod t ⊕ ZMod (t + 1))

/-- The radix reserves a digit for each entry of each block. -/
def base (t : ℕ) := 1 + t + t * t.factorial

variable {t : ℕ}

/-- The first digit assigned to the given block. -/
def blockStart (c : Code t) := 1 + t + t * c.val

lemma large (ht : 2 ≤ t) : 2 ≤ base t := by unfold base; omega

lemma first_lt (i : Fin t) : 1 + i.val < base t := by unfold base; omega

lemma last_lt (c : Code t) (i : Fin t) : blockStart c + i.val < base t := by
  have hh := Nat.mul_le_mul_left t c.isLt
  rw [Nat.mul_succ] at hh
  unfold blockStart base
  omega

lemma start_lt (ht : 2 ≤ t) (c : Code t) : blockStart c < base t := by
  have h := last_lt c ⟨0, by omega⟩
  exact h

/-- The initial state's one-digit transitions enumerate all the blocks. -/
def source (ht : 2 ≤ t) (P : Family t) (d : Fin (base t)) : State t :=
  if d.val = 0 then none
  else if d.val ≤ t then some (.inl ((d.val - 1 : ℕ) : ZMod t))
  else
    let u := d.val - (1 + t)
    if h : u / t < t.factorial then
      some (.inr ((P ⟨u / t, h⟩ ⟨u % t, Nat.mod_lt _ (by omega)⟩).val : ZMod (t + 1)))
    else none

lemma source_first (ht : 2 ≤ t) (P : Family t) (i : Fin t) :
    source ht P ⟨1 + i.val, first_lt i⟩ = some (.inl (i.val : ZMod t)) := by
  simp [source, show 1 + i.val ≤ t by omega]

lemma source_last (ht : 2 ≤ t) (P : Family t) (c : Code t) (i : Fin t) :
    source ht P ⟨blockStart c + i.val, last_lt c i⟩ =
      some (.inr ((P c i).val : ZMod (t + 1))) := by
  have a : blockStart c + i.val ≠ 0 := by unfold blockStart; omega
  have b : ¬ blockStart c + i.val ≤ t := by unfold blockStart; omega
  have e : blockStart c + i.val - (1 + t) = t * c.val + i.val := by unfold blockStart; omega
  simp only [source, a, b, ite_false, e]
  have d : (t * c.val + i.val) / t = c.val := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt i.isLt, Nat.add_zero]
  have f : (t * c.val + i.val) % t = i.val := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
  have x : (t * c.val + i.val) / t < t.factorial := d.symm ▸ c.isLt
  rw [dite_eq_left x]
  have hc : (⟨(t * c.val + i.val) / t, x⟩ : Code t) = c := Fin.ext d
  have hi : (⟨(t * c.val + i.val) % t, Nat.mod_lt _ (by omega)⟩ : Fin t) = i := Fin.ext f
  rw [hc, hi]

/-- The cycle coordinate counts down toward zero. -/
def step (ht : 2 ≤ t) (P : Family t) : State t → Fin (base t) → State t
  | none, d => source ht P d
  | some (.inl i), _ => some (.inl (i - 1))
  | some (.inr j), _ => some (.inr (j - 1))

/-- Test whether the cycle reaches zero after the specified countdown. -/
def mark : State t → ℕ → Bool
  | none, _ => false
  | some (.inl i), r => decide (i = (r : ZMod t))
  | some (.inr j), r => decide (j = (r : ZMod (t + 1)))

variable (ht : 2 ≤ t) (P : Family t)

lemma on_zero : step ht P none ⟨0, by have := large ht; omega⟩ = none := rfl

lemma countdown (s : State t) (hs : s ≠ none) (d : Fin (base t)) :
    step ht P s d ≠ none ∧ ∀ r, mark (step ht P s d) r = mark s (r + 1) := by
  rcases s with _ | (i | j)
  · contradiction
  · simp [step, mark, sub_eq_iff_eq_add]
  · simp [step, mark, sub_eq_iff_eq_add]

/-- The generator state reached at an input position. -/
abbrev atNumber := locate (large ht) none (step ht P)

/-- The output sequence of the two-cycle generator. -/
def seq (n : ℕ) := mark (atNumber ht P n) 0

lemma generated :
    ∃ (q : Fin (2 * t + 2)) (δ : Fin (2 * t + 2) → Fin (base t) → Fin (2 * t + 2))
      (τ : Fin (2 * t + 2) → Bool), Generates (seq ht P) q δ τ := by
  have : NeZero t := ⟨by omega⟩
  have sz : Fintype.card (State t) = 2 * t + 2 := by
    simp only [State, Fintype.card_option, Fintype.card_sum, ZMod.card]
    omega
  exact realize (large ht) none (step ht P) (on_zero ht P)
    (fun s => mark s 0) (Fintype.equivFinOfCardEq sz)

lemma first_step (d : Fin (base t)) :
    atNumber ht P d.val = source ht P d := by
  have e := locate_next (large ht) none (step ht P) (on_zero ht P) 0 d
  rw [Nat.zero_mul, Nat.zero_add, locate_zero] at e
  exact e

/-- All suffixes of a fixed length behave identically once on either cycle. -/
lemma block (d : Fin (base t)) (hd : source ht P d ≠ none) (r u : ℕ) (hu : u < base t ^ r) :
    seq ht P (d.val * base t ^ r + u) = mark (source ht P d) r := by
  have aux (a b : ℕ) (hb : b < base t ^ a) :
      atNumber ht P (d.val * base t ^ a + b) ≠ none ∧
      ∀ z, mark (atNumber ht P (d.val * base t ^ a + b)) z = mark (source ht P d) (z + a) := by
    induction a generalizing b with
    | zero =>
      have eb : b = 0 := by simpa using hb
      simp only [eb, pow_zero, Nat.mul_one, Nat.add_zero, first_step]
      exact ⟨hd, fun _ => trivial⟩
    | succ a ih =>
      have pos : 0 < base t := by have := large ht; omega
      rw [pow_succ] at hb
      obtain ⟨hs, he⟩ := ih (b / base t) ((Nat.div_lt_iff_lt_mul pos).2 hb)
      let f : Fin (base t) := ⟨b % base t, Nat.mod_lt _ pos⟩
      have es : atNumber ht P (d.val * base t ^ (a + 1) + b) =
          step ht P (atNumber ht P (d.val * base t ^ a + b / base t)) f := by
        have en := locate_next (large ht) none (step ht P) (on_zero ht P)
          (d.val * base t ^ a + b / base t) f
        dsimp only [f] at en
        rw [Nat.add_mul, Nat.mul_assoc, ← pow_succ, Nat.add_assoc, Nat.div_add_mod'] at en
        exact en
      rw [es]
      obtain ⟨hs', he'⟩ := countdown ht P _ hs f
      refine ⟨hs', fun z => ?_⟩
      rw [he', he, show z + 1 + a = z + (a + 1) by omega]
  simpa only [seq, Nat.zero_add] using (aux r u hu).2 0

end FactorBound.Witness
