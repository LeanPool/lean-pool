/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.RTrop
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.ResidueLaw

/-! # Matching rules for foam -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Foam

open Growth NSA

variable {G : Scale}

open scoped Classical in
/-- Hyperreal presents residue. -/
def Matches (x : G.R) (a : ℝˢ) : Prop := x.val =ₐ[G.v] a

namespace Matches

open scoped Classical in
theorem of_val (G : Scale) (x : G.R) : Matches x x.val := by unfold Matches; trop
open scoped Classical in
theorem of_res (G : Scale) (a : ℝˢ) (h : G.Mod a) : Matches (G.res a) a := by
  unfold Matches
  rtrop only [h]

variable {x y s : G.R} {a b t : ℝˢ}

open scoped Classical in
theorem mod (h : Matches x a) : G.Mod a := by unfold Matches at h; rtrop only [h]

open scoped Classical in
theorem eq (h : Matches x a) : G.res a = x := by apply Scale.res_eq; unfold Matches at h; trop

open scoped Classical in
theorem iff_le (h : Matches x a) (k : Matches y b) : x ≤ y ↔ a ≤ₐ[G.v] b := by
  rw [← h.eq, ← k.eq]
  exact Scale.res_le_iff h.mod k.mod

open scoped Classical in
theorem iff_eq (h : Matches x a) (k : Matches y b) : x = y ↔ a =ₐ[G.v] b := by
  rw [← h.eq, ← k.eq]
  exact Scale.res_eq_iff h.mod k.mod

open scoped Classical in
theorem iff_ale (h : Matches x a) (k : Matches y b) (m : Matches s t) :
    x ≤ₐ[s] y ↔ a ≤ₐ[t] b := by
  unfold Matches at *
  rtrop

open scoped Classical in
theorem iff_aeq (h : Matches x a) (k : Matches y b) (m : Matches s t) :
    x =ₐ[s] y ↔ a =ₐ[t] b := by
  unfold Matches at *
  rtrop

open scoped Classical in
theorem iff_grow (h : Matches x a) (k : Matches y b) (m : Matches s t)
    (side : ¬ G.Tiny b) :
    x ≼ₐ[s] y ↔ a ≼ₐ[t] b := by
  unfold Matches at *
  rtrop

open scoped Classical in
theorem iff_much (h : Matches x a) (k : Matches y b) (m : Matches s t)
    (side : ¬ G.Tiny b) :
    x ≺ₐ[s] y ↔ a ≺ₐ[t] b := by
  unfold Matches at *
  rtrop

open scoped Classical in
theorem add (h : Matches x a) (k : Matches y b) :
    Matches (x+y) (a+b) := by
  unfold Matches at *
  rtrop

open scoped Classical in
theorem sub (h : Matches x a) (k : Matches y b) :
    Matches (x-y) (a-b) := by
  unfold Matches at *
  rtrop

open scoped Classical in
theorem mul (h : Matches x a) (k : Matches y b) :
    Matches (x*y) (a*b) := by
  rw [← h.eq, ← k.eq, ← Scale.res_mul h.mod k.mod]
  exact of_res _ _ (by trop only [h.mod, k.mod])

open scoped Classical in
theorem max (h : Matches x a) (k : Matches y b) :
    Matches (max x y) (max a b) := by
  unfold Matches at *
  rtrop

open scoped Classical in
theorem min (h : Matches x a) (k : Matches y b) :
    Matches (min x y) (min a b) := by
  unfold Matches at *
  rtrop

open scoped Classical in
theorem neg (h : Matches x a) :
    Matches (-x) (-a) := by
  unfold Matches at *
  rtrop

open scoped Classical in
theorem abs (h : Matches x a) :
    Matches (|x|) (|a|) := by
  unfold Matches at *
  rtrop

open scoped Classical in
theorem inv (h : Matches x a) (side : G.Mod a⁻¹) :
    Matches (x⁻¹) (a⁻¹) := by
  by_cases t : G.Tiny a
  · have e : a = 0 := by trop
    rw [← h.eq, e, Scale.res_zero, inv_zero, inv_zero, ←Scale.R.val_zero (G := G)]
    exact of_val _ _
  rw [← h.eq, ← Scale.res_inv h.mod t]
  exact of_res _ _ side

open scoped Classical in
theorem div (h : Matches x a) (k : Matches y b) (side : G.Mod b⁻¹) :
    Matches (x/y) (a/b) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact h.mul (k.inv side)

open scoped Classical in
theorem pow (h : Matches x a) (n : ℕ) : Matches (x^n) (a^n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, ←Scale.R.val_one (G := G)]
    exact of_val _ _
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul h

open scoped Classical in
theorem sqrt (h : Matches x a) : Matches x.sqrt (hsqrt a) := by
  have m := h.mod
  rw [← h.eq, ← Scale.res_sqrt m]
  exact of_res _ _ (by trop)

open scoped Classical in
theorem zero (G : Scale) : Matches (0 : G.R) (0) := by
  rw [← Scale.R.val_zero (G := G)]
  exact of_val _ _

open scoped Classical in
theorem one (G : Scale) : Matches (1 : G.R) (1) := by
  rw [← Scale.R.val_one (G := G)]
  exact of_val _ _

open scoped Classical in
theorem ofNat (G : Scale) (n : ℕ) [n.AtLeastTwo] : Matches (ofNat(n) : G.R) (ofNat(n)) := by
  rw [← Scale.R.val_ofNat (G := G)]
  exact of_val _ _

open scoped Classical in
theorem natCast (G : Scale) (n : ℕ) : Matches (n : G.R) n := by
  rw [← Scale.R.val_natCast (G := G)]
  exact of_val _ _

open scoped Classical in
theorem intCast (G : Scale) (n : ℤ) : Matches (n : G.R) n := by
  rw [← Scale.R.val_intCast (G := G)]
  exact of_val _ _

open scoped Classical in
theorem ratCast (G : Scale) (n : ℚ) : Matches (n : G.R) n := by
  rw [← Scale.R.val_ratCast (G := G)]
  exact of_val _ _

open scoped Classical in
theorem ofReal (G : Scale) (n : ℝ) : Matches (G.ofReal n) (std n) := by
  rw [← Scale.val_ofReal (G := G)]
  exact of_val _ _

end Matches

end OAI.NumberTheory.RankCircuits.Foam
