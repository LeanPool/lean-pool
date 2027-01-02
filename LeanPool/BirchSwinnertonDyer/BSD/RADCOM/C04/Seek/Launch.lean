/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Seek.Stage
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Search.Statement

/-! # Initial decks -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find
open OAI.NumberTheory.HeckeWeil.AR

variable {E : Curve} {g : ℕ}

/-- Initial data for any scales chosen at the stage. -/
structure Plan (s : Stage E g) where
  /-- The search atlas of the initial decks. -/
  atlas : Search.Atlas g s.n s.A.L
  /-- The finite set of clusters assigned to each choice of axis indices. -/
  deck : (Axis g → ℕ) → Finset (Cluster E g)

instance (s : Stage E g) : Nonempty (Plan s) :=
  ⟨⟨⟨fun _ _ _ => False, fun _ _ _ => ⊥, fun _ _ _ _ => ⊥, fun _ _ _ => ⊥⟩, fun _ => ∅⟩⟩

/-- A plan starts a play: its deck is usable with grid points, search inputs exist in the window,
and peak height is small. -/
structure Play.Starts (s : Play E g) (p : Plan s.toStage) (ε : ℝ) : Prop where
  ok : s.Usable Finset.univ (p.deck s.j)
  tor : ∀ c ∈ p.deck s.j, ∀ i, c.P i ∈ E.grid (2 ^ s.k)
  search {z} : Window s.n z →
    ∃ t, Search.Input s.j p.atlas (canonLift s.G) z (s.price z) (s.peak (p.deck s.j) z) t
  height : s.B.ht (s.peak (p.deck s.j) 0) ≤ ↑(ε * s.weight Finset.univ : ℝ)

/-- Every basic stage has a plan that starts each ready play within any prescribed positive error.
-/
class Launch : Prop where
  prepare {E : Curve} {g} (s : Stage E g) (basic : s.Basic)
      (ε : (Axis g → ℕ) → ℝ) (hε : ∀ j, 0 < ε j) :
    ∃ p : Plan s, ∀ j, (s.play j).Ready → (s.play j).Starts p (ε j)

end OAI.NumberTheory.BSD.RADCOM.Find
