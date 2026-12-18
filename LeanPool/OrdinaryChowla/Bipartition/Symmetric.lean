/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Subdirect.Projected
public import LeanPool.OrdinaryChowla.Terminal.Linked

/-! # A symmetric comparison graph with a fixed automorphism -/

@[expose] public section
noncomputable section
open Filter Finset

namespace Chowla.Terminal
open Levels Direct MarkedGraph OAI.Erdos3 Real

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

/-- Absorb projection, conversion to the graph scale, and the directed cut. -/
def projectionCost (k l : ℕ) : ℕ := max k ((l + 1) * 120) + 2

/-- The full vertex family is retained. The choice of side only
affects which automorphism is applied to its polynomial. -/
def Symmetric {s d : ℕ} {α : Type*} [Fintype α] (D : Scene) (G : Geometry s d)
    (z : α → ℕ) (f : α → Word) (T : α → Nil G) (E : Lift.Edges α)
    (F : Subdirect.Frame G.L d) (k : ℕ) : Prop :=
  ∃ φ : G.L ≃ₗ⁅ℚ⁆ G.L,
    (∀ i j, rationalLogHeight (G.model.basis.repr (φ (G.model.basis i)) j) ≤ log (rate D.x k)) ∧
    (∀ i j, rationalLogHeight (G.model.basis.repr (φ.symm (G.model.basis i)) j) ≤
      log (rate D.x k)) ∧
    ∃ b : ℕ, 0 < b ∧ (b : ℝ) ≤ rate D.x k ∧
      ∃ σ : α → Bool, ∃ E' : Lift.Edges α, E' ≤ E ∧
        Graph E' z f D.U D.X D.h D.Q (1 / rate D.x k) ∧
        Lift.Poly.Raw F.bracket (2 * s) b E' (fun i => position D.h (z i))
          (fun i => horiz F (if σ i then φ else .refl) (T i))
          (fun i => vertical F (if σ i then φ else .refl) (T i))
          D.Q (100 * (D.h : ℝ)) (rate D.x k)

end Chowla.Terminal
