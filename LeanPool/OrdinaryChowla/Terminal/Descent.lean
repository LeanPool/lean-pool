/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Terminal.Native
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Descent in dimension with variable degree and complexity -/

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

/-- A single common geometry, with potentially different orbits, periods,
cutoffs and observables at different vertices. -/
def Bad (D : Scene) (G : Geometry s d) (k : ℕ) : Prop :=
  D.Many (rate D.x k) (NativeTest G D.h (log (rate D.x k)))

variable {k l S K : ℕ} {a b B C : ℝ} {j : ℕ}

theorem Bad.mono (h : Bad D G k) (hx : 1 ≤ log (R D.x)) (hk : k ≤ l) :
    Bad D G l := by
  have hr := rate_mono hx hk
  refine Scene.Many.transfer h hr ?_
  rintro u f hl ⟨T, hT⟩
  exact ⟨f, ⟨T, hT.mono (log_le_log (rate_pos ..) hr)⟩, hl.mono hr⟩

/-- Each possible new dimension is smaller. The degree and the
exponent of the loss range over a fixed finite set. -/
def Drop (D : Scene) (d S K : ℕ) : Prop :=
  ∃ (s' d' : ℕ), s' ≤ S ∧ d' < d ∧ ∃ G' : Geometry s' d', Bad D G' K

theorem Drop.mono (h : Drop D d S K) {S' K' : ℕ}
    (hx : 1 ≤ log (R D.x)) (hs : S ≤ S') (hk : K ≤ K') :
    Drop D d S' K' := by
  obtain ⟨s', d', h₁, h₂, G', hG⟩ := h
  exact ⟨s', d', h₁.trans hs, h₂, G', hG.mono hx hk⟩

/-- Every bad geometry eventually yields an obstruction in smaller dimension with uniform
bounds. -/
def Descent (f : Filter Scene) : Prop :=
  ∀ s d k : ℕ, 1 ≤ k → ∃ S K : ℕ, 1 ≤ K ∧
    ∀ᶠ D in f, ∀ G : Geometry s d, Bad D G k → Drop D d S K

theorem Descent.exclude {f : Filter Scene} (h : Descent f)
    (s d k : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ D in f, ∀ G : Geometry s d, ¬ Bad D G k := by
  induction d using Nat.strong_induction_on generalizing s k with
  | ind d ih =>
    obtain ⟨S, K, hK, he⟩ := h s d k hk
    have hall : ∀ᶠ D in f, ∀ e ∈ range d, ∀ t ∈ range (S + 1),
        ∀ G : Geometry t e, ¬ Bad D G K := by
      refine (eventually_all_finset _).mpr fun e he =>
        (eventually_all_finset _).mpr fun t _ => ?_
      exact ih e (mem_range.mp he) t K hK
    filter_upwards [hall, he] with D hsmall hstep
    intro G hG
    obtain ⟨t, e, ht, he, G', hG'⟩ := hstep G hG
    exact hsmall e (mem_range.mpr he) t (mem_range.mpr (by omega)) G' hG'

end Chowla.Terminal
