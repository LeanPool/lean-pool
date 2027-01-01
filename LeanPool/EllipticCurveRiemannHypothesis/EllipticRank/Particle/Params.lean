/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Particle.Schedule
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Particle.Tickets
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.ShelfQueue

/-! # Size parameters and the clock dial -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Particle

open OAI.NumberTheory.RankCircuits.NSA
open Finset

namespace Run
open Oracle ShelfModel

open scoped Classical in
/-- The number `horizonN ^ capacity`. -/
def size : ℕˢ := horizonN ^ capacity

open scoped Classical in
/-- The internal clock given by the schedule at precision and size. -/
def dial : Hy Clock :=
  ★[n := size, p := precision](schedule p n)

open scoped Classical in
theorem size_bound {α : Type} {s : Hy (Finset α)} (h : Fits s) :
    ★[n := size](s.card ≤ n) := by
  obtain ⟨k,h⟩ := h
  rw [abs_of_pos horizon_inf.1,max_eq_right (by trop), abs_one,mul_one] at h
  have g := capacity_large k
  have p := horizonN_gt 1
  unfold horizonH at h
  unfold size
  standardize with h g p
  rw [abs_of_nonneg (by positivity)] at h
  exact le_trans (by exact_mod_cast h) (Nat.pow_le_pow_right (by omega) g)

open scoped Classical in
theorem horizon : horizonN ≤ size := by
  have g := capacity_large 1
  unfold size
  standardize with g
  exact Nat.le_self_pow (by omega) _

open scoped Classical in
theorem window :
    ★[c := dial](c.OK) ∧
    ★[c := dial,k := capacity,n := size,w := width]((c.span (k+k):ℝ)*n ≤ w) := by
  have g := capacity_large 1
  have e := (capacity_small fun k =>
    ⌈Real.exp (Real.exp (Real.exp (Real.exp (1000*(k:ℝ)))))⌉₊).trans
    (show idx ≤ horizonN from by unfold horizonN; standardize; exact le_max_left ..)
  unfold dial size width precision horizonH
  standardize with g e
  exact scheduled g _ e

end Run
end OAI.NumberTheory.EllipticRank.Particle
