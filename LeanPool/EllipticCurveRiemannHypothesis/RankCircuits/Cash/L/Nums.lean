/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Cash.L.Law
import LeanPool.EllipticCurveModularity.RankCircuits.Cash.Field

/-! Numerical lemmas for log bounds and rational multiplicative dependencies. -/

@[expose] public section
namespace OAI.NumberTheory.RankCircuits.Cash.L

open Proof

attribute [local instance] Setup.f Setup.o

universe u

variable {K : Type u} [Setup K]
local instance : IsStrictOrderedRing K := Setup.h

variable [Law K]
open Law (log)

theorem assemble (x y t l m n : K)
    (a : Link x l) (b : Link y m)
    (px : Holds .gt x) (py : Holds .gt y)
    (h : MulOK x y t) (g : AddOK l m n) :
    Link t n := by
  unfold MulOK at h
  unfold Link at *
  subst t
  rw [Law.prod x y (ne_of_gt px) (ne_of_gt py), a, b, g]

theorem ratio (x y t l m n : K)
    (a : Link x l) (b : Link y m)
    (pt : Holds .gt t) (py : Holds .gt y)
    (h : MulOK t y x) (g : Diff l m n) :
    Link t n := by
  unfold MulOK at h
  unfold Link at *
  subst x
  rw [diffEq g, ← a, Law.prod t y (ne_of_gt pt) (ne_of_gt py), b, add_sub_cancel_right]

/-- The element of `K` given by `leaf` with parameters `n`, `0`, `0` at `eps`. -/
noncomputable def cn (n : Nat) : K := leaf ⟨n,0,0⟩ eps
/-- The element of `K` given by `leaf` with parameters `p`, `0`, `d` at `eps`. -/
noncomputable def boundQ (p d : Nat) : K := leaf ⟨p,0,d⟩ eps

theorem log2Upper (m d : K) (h : Link (cn 2) m)
    (g : Diff (boundQ 69314719 99999999) m d) :
    Holds .gt d := by
  unfold Link at h
  rw [diffEq g, ← h, cn, ← normNat]
  apply sub_pos.mpr
  simp only [boundQ, leaf, val, eps, Nat.cast_ofNat]
  cash [Law.two (K := K)]

theorem log2Lower (m d : K) (h : Link (cn 2) m)
    (g : Diff m (boundQ 34657359 49999999) d) :
    Holds .gt d := by
  unfold Link at h
  rw [diffEq g, ← h, cn, ← normNat]
  apply sub_pos.mpr
  simp only [boundQ, leaf, val, eps, Nat.cast_ofNat]
  cash [Law.two (K := K)]

/-- The power `x^n`, computed by splitting the exponent `n` into blocks of `64` and `4096`. -/
def pow3 (x n : Nat) : Nat :=
  ((x^(n/4096))^64 * x^(n/64%64))^64 * x^(n%64)

theorem pow3_eq (x n : Nat) : pow3 x n = x^n := by
  unfold pow3
  rw [← pow_mul, ← pow_add, ← pow_mul, ← pow_add]
  congr 1
  omega

theorem log_pow (x : K) (hx : 0 < x) (n : Nat) :
    log (x^n) = n * log x := by
  induction n with
  | zero => rw [pow_zero, Law.one, Nat.cast_zero, zero_mul]
  | succ n ih =>
    rw [pow_succ, Law.prod _ _ (pow_pos hx n).ne' hx.ne', ih, Nat.cast_succ, add_mul, one_mul]

theorem numCmp (x y a b : Nat) (l m s t d : K)
    (hx : Link (cn x) l) (hy : Link (cn y) m)
    (px : Holds .gt (cn x : K)) (py : Holds .gt (cn y : K))
    (hs : MulOK (cn a) l s) (ht : MulOK (cn b) m t)
    (e : Diff t s d)
    (k : Nat.ble (pow3 x a + 1) (pow3 y b)) :
    Holds .gt d := by
  have f (n : Nat) : (cn n : K) = n := (normNat n).symm
  simp only [Link, f, MulOK, Holds] at *
  rw [diffEq e, ← hs, ← ht, ← hx, ← hy, ← log_pow _ px, ← log_pow _ py]
  apply sub_pos.mpr
  apply Law.strict _ _ (pow_pos px _)
  rw [pow3_eq, pow3_eq] at k
  have z : ((x^a : Nat) : K) < ((y^b : Nat) : K) := Nat.cast_lt.mpr (Nat.le_of_ble_eq_true k)
  simpa using z

end OAI.NumberTheory.RankCircuits.Cash.L
