/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Terminal.Model
public import LeanPool.OrdinaryChowla.Direct.NativeSource
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The terminal estimate for an arbitrary finite roster -/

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

attribute [local instance] Roster.fin

theorem roster_covers (B : Roster s q) (S : B.Selection) :
    Covers (B.source S).tests (fun i => nativeFamily (B.space i) q) := by
  intro w hw
  rcases (B.source_mem_iff S w).mp hw with hz|⟨i, a, _, g, rfl⟩
  · exact Or.inl hz
  exact Or.inr ⟨i, Geometry.retest a g, a.property.1, a.property.2, rfl⟩

theorem AllDescent.marked {b : ℝ} (hb : 1000000 ≤ b) (h : AllDescent b)
    {A : Wave.Source} (hn : NativeSource s q A) :
    Ladder.Marked A.system := by
  obtain ⟨B, S, rfl⟩ := hn
  exact Terminal.marked (roster_covers B S) (show 2 ≤ b by linarith)
    (fun i => h.estimate hb (B.space i) q)

end Chowla.Terminal
