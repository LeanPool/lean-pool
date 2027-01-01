/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.EC.Sign
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.API
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.API.Consequences

/-! # The Galois sign bit of a root -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Collision

open EC EC.Job.Radicand

lemma two_unit (p : Nat.Primes) (h : 2 < p.val) : ‖(2 : Cp p)‖ = 1 := by
  simpa using (cp_norm_nat_unit (p := p) (x := 2)).mpr (Nat.not_dvd_of_pos_of_lt (by decide) h)

namespace Sign

variable {E : Env} (J : Job E)

open scoped Classical in
/-- Boolean that the Galois element `σ` moves the root of `J`. -/
def bit (σ : J.Gal) : Bool := decide (σ (root J) ≠ root J)

open scoped Classical in
lemma action (σ : J.Gal) :
    σ (root J) = if bit J σ then -root J else root J := by
  simp only [bit, decide_eq_true_eq, ne_eq, ite_not]
  split
  · assumption
  · exact (root_cases J σ).resolve_left ‹_›

open scoped Classical in
lemma unique (σ : J.Gal) (b : Bool) :
    bit J σ = b ↔ σ (root J) = if b then -root J else root J := by
  rw [action]
  have hn : root J ≠ -root J := by
      rw [Ne, eq_neg_iff_add_eq_zero, ← two_mul]
      exact mul_ne_zero
        (by norm_num) (root_ne J)
  cases b <;> cases bit J σ <;> simp [hn, hn.symm]

open scoped Classical in
lemma mul (σ τ) : bit J (σ * τ) = xor (bit J σ) (bit J τ) := by
  rw [unique, AlgEquiv.mul_apply, action J τ, apply_ite σ, map_neg, action J σ]
  cases bit J σ <;> cases bit J τ <;> simp

open scoped Classical in
lemma one : bit J 1 = false := by simp [bit]

open scoped Classical in
lemma pow (σ : J.Gal) (n : ℕ) : bit J (σ ^ n) = (bit J σ && n%2 == 1) := by
  induction n with
  | zero => simp [one]
  | succ n ih =>
    rw [pow_succ, mul, ih]
    cases bit J σ
    · simp
    · rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [Nat.add_mod n 1 2,h]

open scoped Classical in
lemma inertia (v : FinEmb J.K E.ell) (σ : J.Gal) (h : IsInertia v σ) :
    bit J σ = false := by
  have h0 := root_unit J E.ell_rad v
  have hlt := h _ h0.le
  rw [action] at hlt
  cases hb : bit J σ
  · rfl
  rw [hb, ite_eq_left rfl, map_neg, show -v (root J) - v (root J) = -(2*v (root J)) by ring,
      norm_neg, norm_mul, h0,
    two_unit _ (by have := E.ell_large; omega), mul_one] at hlt
  exact (lt_irrefl _ hlt).elim

open scoped Classical in
lemma frob {p : Nat.Primes} (hp : p ∉ E.bad) (v : FinEmb J.K p) :
    bit J (frobeniusAt v) = E.flip p :=
  (unique ..).mpr (frob_root J hp (PlaceAPI.frobeniusAt_spec v))

end Sign
end OAI.NumberTheory.RankCircuits.Collision
