/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import LeanPool.EffectiveBGT.WalkLaw

/-! Second and fourth moments, with a small drift in squared distance. -/

@[expose] public noncomputable section
namespace BGT.Walks
open Finset
open scoped Pointwise

variable {G : Type} [Group G] [DecidableEq G] {P : Law G}
variable {N : ℕ} {A : ℝ}

/-- The length of an orbit displacement on a finite window. Only one-step
bounds are used for the radial estimates. -/
structure Radial (P : Law G) (N : ℕ) (A : ℝ) (q : G → ℝ) : Prop where
  nn : ∀ x, 0 ≤ q x
  zero : q 1 = 0
  sym : ∀ x ∈ P.dom ^ N, q x⁻¹ = q x
  short : ∀ s ∈ P.dom, q s ≤ A
  energy : P.avg (fun s => q s ^ 2) = 1
  step : ∀ x ∈ P.dom ^ N, ∀ s ∈ P.dom,
    |q (x * s) ^ 2 - q x ^ 2 - q s ^ 2| ≤ 2 * q x * q s
  increment : ∀ x ∈ P.dom ^ N,
    P.avg (fun s => q (x * s) ^ 2) ∈ Set.Icc (q x ^ 2 + 1 / 2) (q x ^ 2 + 2)

namespace Radial
variable {q : G → ℝ} (h : Radial P N A q) (unit : 1 ∈ P.dom)
include h

theorem fourth_step {x : G} (hx : x ∈ P.dom ^ N) :
    P.avg (fun s => q (x * s) ^ 4) ≤ q x ^ 4 + 12 * q x ^ 2 + 2 * A ^ 2 := by
  have one : P.avg (fun s => q (x * s) ^ 4) ≤ P.avg (fun s =>
      2 * q x ^ 2 * q (x * s) ^ 2 - q x ^ 4 + (8 * q x ^ 2 + 2 * A ^ 2) * q s ^ 2) := by
    apply P.mono
    intro s hs
    have e := sq_le_sq.mpr ((h.step x hx s hs).trans (le_abs_self _))
    have b := pow_le_pow_left₀ (h.nn s) (h.short s hs) 2
    nlinarith only [e, sq_nonneg (q (x * s) ^ 2 - q x ^ 2 - 2 * q s ^ 2),
      mul_le_mul_of_nonneg_right b (sq_nonneg (q s))]
  rw [P.add, P.sub, P.mul, P.const, P.mul, h.energy] at one
  linarith only [one, mul_le_mul_of_nonneg_left (h.increment x hx).2 (sq_nonneg (q x))]

include unit

theorem second (n : ℕ) (hn : n ≤ N) :
    (P.walk n).avg (fun x => q x ^ 2) ∈ Set.Icc ((n : ℝ) / 2) (2 * n) := by
  induction n with
  | zero => simp [h.zero]
  | succ n ih =>
    have prev := ih (by omega)
    rw [P.walk_last]
    have hx : ∀ x ∈ (P.walk n).dom, x ∈ P.dom ^ N := by
      rw [P.walk_dom]
      exact fun _ e => pow_subset_pow_right unit (by omega : n ≤ N) e
    constructor
    · refine le_trans ?_ ((P.walk n).mono (f := fun x => q x ^ 2 + 1 / 2)
        (fun x e => (h.increment x (hx _ e)).1))
      rw [Law.add, Law.const, Nat.cast_succ]
      linarith only [prev.1]
    · refine le_trans ((P.walk n).mono (g := fun x => q x ^ 2 + 2)
        (fun x e => (h.increment x (hx _ e)).2)) ?_
      rw [Law.add, Law.const, Nat.cast_succ]
      linarith only [prev.2]

theorem fourth (n : ℕ) (hn : n ≤ N) :
    (P.walk n).avg (fun x => q x ^ 4) ≤ 12 * (n : ℝ) ^ 2 + 2 * A ^ 2 * n := by
  induction n with
  | zero => simp [h.zero]
  | succ n ih =>
    have le : n ≤ N := by omega
    rw [P.walk_last]
    refine le_trans ((P.walk n).mono
      (g := fun x => q x ^ 4 + 12 * q x ^ 2 + 2 * A ^ 2) ?_) ?_
    · intro x hx
      rw [P.walk_dom] at hx
      exact h.fourth_step (pow_subset_pow_right unit le hx)
    rw [Law.add, Law.add, Law.const, Law.mul, Nat.cast_succ]
    linarith only [ih le, (h.second unit n le).2]

theorem first (n : ℕ) (hn : n ≤ N) (pos : 0 < (n : ℝ)) (big : A ^ 2 ≤ (n : ℝ)) :
    Real.sqrt n / 64 ≤ (P.walk n).avg q := by
  let r := Real.sqrt (n : ℝ)
  have rp : 0 < r := Real.sqrt_pos.mpr pos
  have e : r ^ 2 = (n : ℝ) := Real.sq_sqrt pos.le
  have b : (P.walk n).avg (fun x => 256 * (n : ℝ) * q x ^ 2) ≤
      (P.walk n).avg (fun x => 4096 * (n : ℝ) * r * q x + q x ^ 4) := by
    apply Law.mono
    intro x _
    by_cases small : q x ≤ 16 * r
    · have a := mul_le_mul_of_nonneg_right small (show 0 ≤ (n : ℝ) * q x by
        have := h.nn x; positivity)
      linarith only [a, sq_nonneg (q x ^ 2)]
    have a := pow_le_pow_left₀ (show 0 ≤ 16 * r by positivity) (le_of_not_ge small) 2
    have c := mul_le_mul_of_nonneg_right (show 256 * (n : ℝ) ≤ q x ^ 2 by linarith) (sq_nonneg (q
        x))
    have := h.nn x
    linarith only [c, show 0 ≤ 4096 * (n : ℝ) * r * q x by positivity]
  rw [Law.mul, Law.add, Law.mul] at b
  apply le_of_mul_le_mul_left _ (show 0 < (n : ℝ) * r by positivity)
  change (n : ℝ) * r * (r / 64) ≤ _
  linarith only [b, h.fourth unit n hn, mul_le_mul_of_nonneg_left big pos.le,
    mul_le_mul_of_nonneg_left (h.second unit n hn).1 pos.le,
    congrArg (fun y : ℝ => (n : ℝ) * y) e, sq_nonneg (n : ℝ)]

end Radial
end BGT.Walks
