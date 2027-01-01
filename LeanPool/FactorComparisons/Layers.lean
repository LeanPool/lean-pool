/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.Coordinates

/-!
# Counting histories over all suffix widths

Count histories from all suffix lengths by moving down from one fully visible level.
-/

@[expose] public section

namespace MarkerWindows

variable {p k Q : ℕ} {b v : ℕ → ℕ}

/-- The two inputs agree on all visible coordinates at one level. -/
def compatible (p : ℕ) (b v : ℕ → ℕ) (Q x y : ℕ) : Prop :=
  hit (v Q) (coord p Q (b Q) x) (coord p Q (b Q) y)

/-- Agreement at every subsequent power of the radix. -/
def history (p k : ℕ) (b v : ℕ → ℕ) (Q x y : ℕ) : Prop :=
  ∀ r : ℕ, compatible p b v (Q*k^r) x y

/-- A terminal modulus and the successive numbers of newly visible classes. -/
def total (p k : ℕ) (v : ℕ → ℕ) : ℕ → ℕ → ℕ
  | Q, 0 => modn p Q
  | Q, n + 1 => min (v Q) (modn p Q - modn p (Q * k)) + total p k v (Q * k) n

theorem respects (hp : 0 < p) {x y : ℕ}
    (h : x ≡ y [MOD modn p Q]) : history p k b v Q x y := by
  intro r
  left
  exact (coord_eq hp _ _ _ _).mpr (h.of_dvd (stride p (dvd_mul_right _ _)))

theorem pinned (hp : 0 < p) {x y : ℕ} (h : history p k b v Q x y)
    (lt : coord p Q (b Q) x < v Q) : x ≡ y [MOD modn p Q] := by
  have a := h 0
  rw [pow_zero, Nat.mul_one] at a
  apply (coord_eq hp Q (b Q) x y).mp
  exact a.resolve_right (fun e => Nat.not_le.mpr lt e.1)

theorem top_count (hp : 0 < p) (big : modn p Q ≤ v Q) :
    Counts (history p k b v Q) (modn p Q) := by
  refine ⟨coord p Q (b Q), below hp _ _, realize hp _ _, ?_⟩
  intro x y
  rw [coord_eq hp]
  exact ⟨fun h => respects hp h, fun h => pinned hp h
    (Nat.lt_of_lt_of_le (below hp _ _ _) big)⟩

theorem split_history (p k Q x y : ℕ) (b v : ℕ → ℕ) :
    history p k b v Q x y ↔ compatible p b v Q x y ∧ history p k b v (Q * k) x y := by
  constructor
  · intro h
    refine ⟨by simpa using h 0, ?_⟩
    intro r
    simpa only [pow_succ', Nat.mul_assoc] using h (r+1)
  · rintro ⟨h, f⟩ (_|r)
    · simpa
    simpa only [pow_succ', Nat.mul_assoc] using f r

theorem history_count (hp : 0 < p) (hk : 2 ≤ k)
    (nest : ∀ (q a : ℕ), 0 < q → coord p q (b q) a < v q →
      coord p (q * k) (b (q * k)) a < v (q * k))
    (W : ℕ) (hq : 0 < Q) (big : modn p (Q * k ^ W) ≤ v (Q * k ^ W)) :
    Counts (history p k b v Q) (total p k v Q W) := by
  induction W generalizing Q with
  | zero =>
    rw [pow_zero, Nat.mul_one] at big
    exact top_count hp big
  | succ W ih =>
    rw [pow_succ', ← Nat.mul_assoc] at big
    have low := ih (Nat.mul_pos hq (show 0 < k by omega)) big
    have e := stride p (dvd_mul_right Q k)
    have f := step (mp hp (Q*k)) e (below hp Q (b Q)) (realize hp Q (b Q))
      (v:=v Q) (E:=history p k b v (Q*k))
      (fun x y z => respects hp ((compatibility hp _ x y e).mp z))
      (fun x y z h => (compatibility hp _ x y e).mpr (pinned hp h (nest Q x hq z))) low
    have eq : history p k b v Q =
        fun x y => compatible p b v Q x y ∧ history p k b v (Q*k) x y :=
      funext fun x => funext fun y => propext (split_history _ _ _ _ _ _ _)
    rw [eq, total]
    exact f

end MarkerWindows
