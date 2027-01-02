/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Particle.Joint

/-! # Games with sparse challenges and budgets -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Particle

open OAI.NumberTheory.RankCircuits.NSA
open Finset

open scoped Classical in
/-- The numerical constraints linking `e`, `M`, `n` and `R`. -/
structure Budget (e M : ℝ) (n R : ℕ) : Prop where
  pos : 0 < e
  small : e ≤ 1
  one : 1 ≤ M
  two : 2 ≤ R
  many : n ≤ R
  detail : 16*n*M ≤ e*R

open scoped Classical in
/-- A game with coordinates, choices, a budget, and a sparse normalized challenge measure for each
row. -/
structure Game where
  /-- The finite nonempty type of coordinates of the game. -/
  I : Type
  /-- The nonempty type of choices available at each coordinate. -/
  C : Type
  [finite : Fintype I]
  [species : Nonempty I]
  [choices : Nonempty C]
  /-- The natural number bound on the support size of each challenge measure. -/
  R : ℕ
  /-- The real budget parameter `e` of the game. -/
  e : ℝ
  /-- The real budget parameter `M` of the game. -/
  M : ℝ
  ok : Budget e M (Fintype.card I) R
  /-- The measure on choices challenging coordinate `i` in row `a`, sparse and normalized over
  coordinates. -/
  challenge : (I → C) → I → FMeasure C
  sparse a i : (challenge a i).supp.card ≤ R
  one a : ∑ i, (challenge a i).mass = 1

open scoped Classical in
attribute [instance] Game.finite Game.species Game.choices

namespace Game

variable (g : Game)

open scoped Classical in
/-- The number of coordinates of the game. -/
abbrev n := Fintype.card g.I
open scoped Classical in
/-- A row, assigning a choice to every coordinate. -/
abbrev Row := g.I → g.C
open scoped Classical in
/-- A real-valued weight on coordinate-choice pairs. -/
abbrev Cost := g.I → g.C → ℝ
open scoped Classical in
/-- A probability distribution on rows. -/
abbrev Plan := FProb g.Row
open scoped Classical in
/-- A probability distribution on choices for each coordinate. -/
abbrev Lots := g.I → FProb g.C
open scoped Classical in
/-- A sequence of per-coordinate distributions. -/
abbrev Tape := ℕ → g.Lots

open scoped Classical in
theorem Mpos : 0 < g.M := lt_of_lt_of_le zero_lt_one g.ok.one

open scoped Classical in
instance : NeZero g.R := ⟨(show 0 < g.R from lt_of_lt_of_le (by decide) g.ok.two).ne'⟩

open scoped Classical in
/-- All weights lie in the interval `[1, M]`. -/
def Box (w : g.Cost) := ∀ i c, w i c ∈ Set.Icc 1 g.M

open scoped Classical in
/-- The mass of the challenge of row `a` at coordinate `i`. -/
def hit (i : g.I) (a : g.Row) := (g.challenge a i).mass

open scoped Classical in
theorem hit_nonneg i a : 0 ≤ g.hit i a := (g.challenge ..).mass_nonneg

open scoped Classical in
theorem hit_le i a : g.hit i a ≤ 1 :=
  (single_le_sum (fun j _ => g.hit_nonneg j a) (mem_univ i)).trans_eq (g.one a)

open scoped Classical in
/-- Incurred cost. -/
def incur (w : g.Cost) (a : g.Row) := ∑ i, g.hit i a * w i (a i)

open scoped Classical in
/-- Rival cost. -/
def rival (w : g.Cost) (a : g.Row) := ∑ i, (g.challenge a i).eval (w i)

open scoped Classical in
/-- The incurred weight of row `a` is at least `(1+e)` times the rival weight. -/
def Claim (w : g.Cost) (a : g.Row) :=
  (1+g.e) * g.rival w a ≤ g.incur w a

open scoped Classical in
/-- Conditional probability. -/
def Q (y : g.Lots) (i : g.I) (c : g.C) :=
  (joint y).eval fun a => g.hit i (Function.update a i c)

open scoped Classical in
theorem Q_nonneg y i c : 0 ≤ g.Q y i c :=
  (joint y).nonneg (fun _ => g.hit_nonneg _ _)

open scoped Classical in
theorem Q_le y i c : g.Q y i c ≤ 1 := eval_le _ fun _ => g.hit_le _ _

open scoped Classical in
theorem eval_Q (y : g.Lots) i : (y i).eval (g.Q y i) = (joint y).eval (g.hit i) :=
  (resample y y i (fun _ _ => rfl) _).symm

open scoped Classical in
theorem eq_Q (x y : g.Lots) (i) (h : ∀ j, j ≠ i → x j = y j) : g.Q x i = g.Q y i := by
  funext c
  unfold Q
  rw [resample x y i h]
  simp

open scoped Classical in
theorem incur_joint (y : g.Lots) (w : g.Cost) :
    (joint y).eval (g.incur w) = ∑ i, (y i).eval (fun c => g.Q y i c * w i c) := by
  unfold incur
  rw [FMeasure.eval_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [resample y y i (fun _ _ => rfl)]
  simp only [Function.update_self, eval_mul_right]
  rfl

end Game
end OAI.NumberTheory.EllipticRank.Particle
