/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Bipartition.Projected
public import LeanPool.OrdinaryChowla.Subdirect.Linked

/-! # The common two-step graph from linked edges -/

@[expose] public section
noncomputable section
open Filter

namespace Chowla.Terminal
open Levels Direct MarkedGraph Real

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

theorem localProjection (s d : ℕ) : LocalProjection s d := by
  intro h u v p q G A T Q r he F hF hh hq hp hs hsr hd
  exact he.raw F hF hh hq hp hs hsr hd

theorem eventually_projected {a b B C : ℝ} {j : ℕ} (s d k l : ℕ)
    (hs : 2 ≤ s) (hl : 1 ≤ l) :
    ∀ᶠ D in scenes a b B C j, ∀ {G : Geometry s d} {α : Type*} [Fintype α]
      {E : Lift.Edges α} {z : α → ℕ} {f : α → Word} {T : α → Nil G},
      ∀ F : Subdirect.Frame G.L d, F.Bounds G.model.basis (log (rate D.x l)) →
      Graph E z f D.U D.X D.h D.Q (1 / rate D.x k) → Links D G z T E l →
      0 < D.U.card → Symmetric D G z f T E F (projectionCost k l) :=
  projected_of_local s d k l hs hl (localProjection s d)

end Chowla.Terminal
