/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.PeriodTest
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# A selector chain in an arbitrary radix

The chain needs one fewer selector than the number of cycles. Its routing offsets compensate
for the different depths of the leaves.
-/

@[expose] public section

namespace FactorBound.Unanimity
open Witness

variable {t k : ℕ} (p : Fin (t + 1) → ℕ) (hk : 2 ≤ k)

/-- A start state, selectors and phase positions on the cycles. -/
abbrev State := Option (Fin t ⊕ Σ i : Fin (t + 1), ZMod (p i))

/-- The state at a given phase of the indicated cycle. -/
abbrev wheel (i : Fin (t + 1)) (z : ZMod (p i)) : State p := some (.inr ⟨i, z⟩)

/-- Route through a selector or enter the final cycle directly. -/
def route (j : ℕ) : State p :=
  if h : j < t then some (.inl ⟨j, h⟩) else wheel p (Fin.last t) (-↑j)

/-- A nonzero digit advances the selector chain. A zero selects its current cycle. -/
def step : State p → Fin k → State p
  | none, d => if d.val = 0 then none else route p 0
  | some (.inl j), d =>
    if d.val = 0 then wheel p j.castSucc (-↑(j.val + 1)) else route p (j.val + 1)
  | some (.inr ⟨i, z⟩), _ => wheel p i (z - 1)

/-- Read true exactly at phase zero on a cycle. -/
def light : State p → Bool
  | some (.inr ⟨_, z⟩) => decide (z = 0)
  | _ => false

/-- The state at an address in the chosen radix. -/
abbrev node := locate hk none (step p)

/-- The binary output sequence of the selector construction. -/
def seq (x : ℕ) := light p (node p hk x)

lemma generate (hp : ∀ i, 2 ≤ p i) :
    let m := (∑ i, p i) + (t + 1)
    ∃ (q : Fin m) (δ : Fin m → Fin k → Fin m) (τ : Fin m → Bool),
      Generates (seq p hk) q δ τ := by
  have : ∀ i, NeZero (p i) := fun i => ⟨by have := hp i; omega⟩
  have card : Fintype.card (State p) = (∑ i, p i) + (t + 1) := by
    simp only [State, Fintype.card_option, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_sigma, ZMod.card]
    omega
  exact realize hk none (step p) rfl (light p) (Fintype.equivFinOfCardEq card)

lemma next (x : ℕ) (d : Fin k) : node p hk (x * k + d.val) = step p (node p hk x) d :=
  locate_next hk none (step p) rfl x d

lemma at_one : node p hk 1 = route p 0 := by
  have h := next p hk 0 ⟨1, by omega⟩
  simp only [Nat.zero_mul, Nat.zero_add] at h
  unfold node at h
  rw [locate_zero] at h
  exact h

/-- Extending the address `x` by any string of exactly `r` digits gives output `b`. -/
def solid (x r : ℕ) (b : Bool) := ∀ u < k ^ r, seq p hk (x * k ^ r + u) = b

lemma refine_solid (x r : ℕ) (b : Bool) :
    solid p hk x (r + 1) b ↔ ∀ d : Fin k, solid p hk (x * k + d.val) r b := by
  have h (d : Fin k) (u : ℕ) :
      (x * k + d.val) * k ^ r + u = x * k ^ (r + 1) + (d.val * k ^ r + u) := by
    rw [Nat.add_mul, Nat.add_assoc, Nat.mul_assoc, pow_succ']
  constructor
  · intro H d u hu
    rw [h]
    apply H
    have := Nat.mul_le_mul_right (k ^ r) d.isLt
    rw [Nat.succ_mul] at this
    rw [pow_succ']
    omega
  · intro H u hu
    have pos : 0 < k ^ r := Nat.pow_pos (by omega)
    have d : u / k ^ r < k := (Nat.div_lt_iff_lt_mul pos).mpr (by rwa [← pow_succ'])
    have v := H ⟨_, d⟩ _ (Nat.mod_lt u pos)
    rw [h, Nat.mul_comm (u / k ^ r), Nat.div_add_mod] at v
    exact v

lemma wheel_solid (i : Fin (t + 1)) (x j r : ℕ)
    (he : node p hk x = wheel p i (-↑j)) (b : Bool) :
    solid p hk x r b ↔ decide (p i ∣ j + r) = b := by
  induction r generalizing x j with
  | zero =>
    simp [solid, seq, he, light, ZMod.natCast_eq_zero_iff]
  | succ r ih =>
    rw [refine_solid]
    have go (d : Fin k) :
        node p hk (x * k + d.val) = wheel p i (-↑(j + 1)) := by
      rw [next, he]
      change wheel p i (-↑j - 1) = _
      rw [Nat.cast_succ, neg_add, sub_eq_add_neg]
    simp_rw [fun d => ih _ _ (go d), Nat.add_right_comm j 1 r, Nat.add_assoc]
    exact ⟨fun h => h ⟨0, by omega⟩, fun h _ => h⟩

lemma route_solid (x j r : ℕ) (he : node p hk x = route p j)
    (hj : j ≤ t) (hr : t ≤ j + r) (b : Bool) :
    solid p hk x r b ↔ ∀ i : Fin (t + 1), j ≤ i.val → decide (p i ∣ j + r) = b := by
  induction r generalizing x j with
  | zero =>
    have h : j = t := by omega
    subst j
    rw [route, dite_eq_right (Nat.lt_irrefl t)] at he
    rw [wheel_solid p hk _ _ _ _ he]
    exact ⟨fun e i hi => by rwa [show i = Fin.last t by apply Fin.ext; simp; omega],
      fun h => h (Fin.last t) le_rfl⟩
  | succ r ih =>
    by_cases e : j < t
    · let a : Fin t := ⟨j, e⟩
      rw [route, dite_eq_left e] at he
      let z : Fin k := ⟨0, by omega⟩
      let o : Fin k := ⟨1, by omega⟩
      have L (d : Fin k) (hd : d.val = 0) :
          solid p hk (x * k + d.val) r b ↔ decide (p a.castSucc ∣ j + (r + 1)) = b := by
        have l : node p hk (x * k + d.val) = wheel p a.castSucc (-↑(j + 1)) := by
          rw [next, he]; simp only [step, hd, ite_true]; rfl
        rw [wheel_solid p hk _ _ _ _ l, show j + 1 + r = j + (r + 1) by omega]
      have R (d : Fin k) (hd : d.val ≠ 0) :
          solid p hk (x * k + d.val) r b ↔
          ∀ i : Fin (t + 1), j + 1 ≤ i.val → decide (p i ∣ j + (r + 1)) = b := by
        have h : node p hk (x * k + d.val) = route p (j + 1) := by
          rw [next, he]; simp only [step, hd, ite_false]
        rw [ih _ _ h e (by omega), show j + 1 + r = j + (r + 1) by omega]
      rw [refine_solid]
      constructor
      · intro all i hi
        by_cases u : j = i.val
        · rw [show i = a.castSucc from Fin.ext u.symm]
          exact (L z rfl).mp (all z)
        · exact (R o (by change 1 ≠ (0 : ℕ); decide)).mp (all o) i (by omega)
      · intro all d
        by_cases hd : d.val = 0
        · exact (L d hd).mpr (all _ le_rfl)
        · exact (R d hd).mpr fun i hi => all i (by omega)
    · have h : j = t := by omega
      subst j
      rw [route, dite_eq_right e] at he
      rw [wheel_solid p hk _ _ _ _ he]
      exact ⟨fun e i hi => by rwa [show i = Fin.last t by apply Fin.ext; simp; omega],
        fun h => h (Fin.last t) le_rfl⟩

end FactorBound.Unanimity
