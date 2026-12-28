/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.Positive
public import LeanPool.FactorComparisons.Suffix
public import LeanPool.FactorComparisons.Realize
public import LeanPool.FactorComparisons.Live

/-!
# Suffix languages for a power of the radix

Finite width residuals for padded synchronous inputs.
-/

@[expose] public section

namespace MarkerExact
open FactorBound FactorBound.PowerTests

/-- Equality after appending the offsets x, y and z at scale Q. -/
def ans (p Q : ℕ) (q : Query) (x y z : ℕ) : Prop :=
  ∀ i < Q*q.len+z, mark p (Q*q.pos false+x+i) = mark p (Q*q.pos true+y+i)

/-- Agreement for every triple of offsets at the chosen scale. -/
def agree (p Q : ℕ) (q q' : Query) : Prop :=
  ∀ x < Q, ∀ y < Q, ∀ z < Q, ans p Q q x y z ↔ ans p Q q' x y z

/-- The language of suffixes giving factor equality from this query. -/
def residual (k s : ℕ) (q : Query) (v : List (Col k)) :=
  equalAt (mark (k^s)) (v.foldl extend q)

variable {k s : ℕ}

lemma pad_all (hk : 2 ≤ k) (r x y z : ℕ) (hx : x < k ^ r) (hy : y < k ^ r)
    (hz : z < k ^ r) :
    ∃ v : List (Col k), ∀ q : Query,
      (v.foldl extend q).pos false = k ^ r * q.pos false + x ∧
      (v.foldl extend q).pos true = k ^ r * q.pos true + y ∧
      (v.foldl extend q).len = k ^ r * q.len + z := by
  induction r generalizing x y z with
  | zero =>
    simp only [pow_zero] at hx hy hz
    refine ⟨[], fun q => ?_⟩
    simp [show x = 0 by omega, show y = 0 by omega, show z = 0 by omega]
  | succ r ih =>
    have small {a : ℕ} (ha : a < k^(r+1)) : a/k < k^r :=
      (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rwa [← pow_succ])
    obtain ⟨v, h⟩ := ih _ _ _ (small hx) (small hy) (small hz)
    let d (t : ℕ) : Fin k := ⟨t%k, Nat.mod_lt t (by omega)⟩
    refine ⟨v ++ [(fun u => if u then d y else d x, d z)], fun q => ?_⟩
    have eq (a b : ℕ) : (k^r*a+b/k)*k+b%k = k^(r+1)*a+b := by
      rw [Nat.add_mul, Nat.add_assoc, Nat.mul_comm (b/k), Nat.div_add_mod, pow_succ,
        Nat.mul_right_comm]
    obtain ⟨ha, hb, hn⟩ := h q
    simp [List.foldl_append, extend, d, ha, hb, hn, eq]

lemma read_all (w : List (Col k)) :
    ∃ x < k ^ w.length, ∃ y < k ^ w.length, ∃ z < k ^ w.length, ∀ q : Query,
      (w.foldl extend q).pos false = k ^ w.length * q.pos false + x ∧
      (w.foldl extend q).pos true = k ^ w.length * q.pos true + y ∧
      (w.foldl extend q).len = k ^ w.length * q.len + z := by
  induction w with
  | nil => exact ⟨0, by simp, 0, by simp, 0, by simp, by simp⟩
  | cons d w ih =>
    obtain ⟨x, hx, y, hy, z, hz, h⟩ := ih
    have small (v : Fin k) (x : ℕ) (hx : x < k^w.length) :
        k^w.length * v.val + x < k^(d::w).length := by
      have le := Nat.mul_le_mul_left (k^w.length) v.isLt
      rw [Nat.mul_succ] at le
      rw [List.length_cons, pow_succ]
      omega
    refine ⟨_, small (d.1 false) _ hx, _, small (d.1 true) _ hy, _, small d.2 _ hz, ?_⟩
    intro q
    obtain ⟨a, b, c⟩ := h (extend q d)
    rw [List.foldl_cons, a, b, c]
    simp only [List.length_cons, pow_succ, extend, Nat.mul_add, Nat.mul_assoc,
      Nat.add_assoc, Nat.mul_comm _ k, Nat.mul_left_comm, true_and]

theorem residual_iff (hk : 2 ≤ k) (q q' : Query) :
    residual k s q = residual k s q' ↔ ∀ r : ℕ, agree (k ^ s) (k ^ r) q q' := by
  constructor
  · intro e r x hx y hy z hz
    obtain ⟨w, h⟩ := pad_all hk r x y z hx hy hz
    have m := congrFun e w
    simpa only [residual, equalAt, (h q).1, (h q).2.1, (h q).2.2,
      (h q').1, (h q').2.1, (h q').2.2, ans] using Iff.of_eq m
  · intro e
    funext w
    obtain ⟨x, hx, y, hy, z, hz, h⟩ := read_all w
    apply propext
    simpa only [residual, equalAt, (h q).1, (h q).2.1, (h q).2.2,
      (h q').1, (h q').2.1, (h q').2.2, ans] using e w.length x hx y hy z hz

end MarkerExact
