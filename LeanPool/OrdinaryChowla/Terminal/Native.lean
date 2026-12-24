/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Terminal.Partition
public import LeanPool.OrdinaryChowla.Direct.Geometry
public import Mathlib.Algebra.Ring.Periodic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Polynomial orbit tests with a periodic multiplier -/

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

variable {s d : ℕ} {G : Geometry s d} {h u : ℕ} {p p' : ℝ} {f : Word}

/-- Niltests in a single variable of weight one on the given geometry. -/
abbrev Nil (G : Geometry s d) := G.model.Niltest (fun _ : Unit => 1)

/-- A bounded periodic multiple of an orbit, restricted to a
subinterval of the block. The complexity parameter is logarithmic. -/
structure Native (G : Geometry s d) (h : ℕ) (p : ℝ) (u : ℕ) (f : Word)
    (T : Nil G) : Prop where
  complexity : T.ComplexityLE p
  norm : T.normBound ≤ 1
  data : ∃ l r m : ℕ, u ≤ l ∧ l ≤ r ∧ r ≤ u + h ∧ 0 < m ∧ (m : ℝ) ≤ exp p ∧
    ∃ ψ : Word, Function.Periodic ψ m ∧ (∀ n, ‖ψ n‖ ≤ 1) ∧
      ∀ n, f n = if n ∈ Ico l r then ψ n * T.eval (fun _ => n) else 0

/-- The block word is realized by a native niltest of the prescribed complexity. -/
def NativeTest (G : Geometry s d) (h : ℕ) (p : ℝ) (u : ℕ) (f : Word) : Prop :=
  ∃ T : Nil G, Native G h p u f T

variable {T : Nil G}

theorem Native.mono (hf : Native G h p u f T) (hp : p ≤ p') :
    Native G h p' u f T := by
  obtain ⟨l, r, m, hl, hr, ht, hm, hb, hw⟩ := hf.data
  exact ⟨hf.complexity.mono hp, hf.norm, l, r, m, hl, hr, ht, hm, hb.trans (exp_le_exp.mpr hp), hw⟩

end Chowla.Terminal
