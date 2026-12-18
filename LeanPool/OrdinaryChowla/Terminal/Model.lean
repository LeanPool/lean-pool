/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Terminal.Initial
public import LeanPool.OrdinaryChowla.Terminal.Descent
public import LeanPool.OrdinaryChowla.MarkedArithmetic.Scene
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Reduction of the terminal bound to the descent of polynomial tests -/

@[expose] public section
open Filter Finset
open scoped Topology
noncomputable section
open scoped ComplexConjugate BigOperators
namespace Chowla.Terminal
open Levels Levels.Harmonic Ladder Law MarkedGraph

open OAI.Erdos3 Real Direct
open scoped TensorProduct

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

variable {s d : ℕ} {G : Geometry s d} {h u : ℕ} {p q : ℝ} {f : Word} {D : Scene}

variable {a b B C : ℝ} {j : ℕ}

/-- Exclusion at just one loss exponent suffices. The selected
observables can have any fixed complexity. -/
theorem localSum_of_descent
    (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C) (hj : 1 ≤ j)
    (hd : Descent (scenes a b B C j)) (G : Geometry s d) (q : ℝ) :
    ∀ᶠ D in scenes a b B C j,
      LocalSum (nativeFamily G q) D.S D.U D.j D.h D.X (1 / (R D.x) ^ 2) := by
  classical
  filter_upwards [window, MarkedArithmetic.massError ha hb hB hC hj,
    hd.exclude s d 2 (by decide), rad_tendsto.eventually_ge_atTop 4,
    log_rad_tendsto.eventually_ge_atTop 3, log_rad_tendsto.eventually_ge_atTop q]
    with D hw hm he hr hq hq'
  have hr' : 0 < R D.x := by linarith
  have ht : 4 * (R D.x) ^ 2 ≤ rate D.x 2 := calc
    _ ≤ (R D.x) ^ 3 := by
      rw [pow_succ (R D.x) 2, mul_comm]
      exact mul_le_mul_of_nonneg_left hr (sq_nonneg _)
    _ = rate D.x 1 ^ 3 := by rw [rate_one hr']
    _ ≤ _ := rate_nat_pow (A:=3) (by simpa using hq) (by linarith) 1
  have hp : 0 ≤ log (rate D.x 2) := log_nonneg (rate_ge_one hw.1.scale 2)
  have hpq : q ≤ log (rate D.x 2) := by
    rw [rate, log_exp]
    nlinarith
  by_contra h
  have hh : 0 < D.h := (pow_pos (zero_lt_two.trans_le hw.1.posQ) _).trans_le hw.1.length
  apply he G
  exact ((Scene.many_of_large hh hw.1.scale hm h).mono ht).map
    (fun _ _ hl hf => hf.native (hl.ne_zero hh) hp hpq)

/-- Descent for all sufficiently large orders and every admissible terminal window. -/
def AllDescent (b : ℝ) : Prop :=
  ∀ a B : ℝ, 0 < a → b ≤ B →
    ∀ᶠ j : ℕ in atTop, ∀ C : ℝ, 0 < C → Descent (scenes a b B C j)

theorem AllDescent.estimate (hb : 1000000 ≤ b) (h : AllDescent b)
    (G : Geometry s d) (q : ℝ) :
    ModelEstimate (nativeFamily G q) b := by
  intro a B ha hB
  filter_upwards [h a B ha hB, eventually_ge_atTop 1] with j hj hj'
  intro C hC
  have hd := localSum_of_descent ha hb hB hC hj' (hj C hC) G q
  exact along_iff.mp hd

end Chowla.Terminal
