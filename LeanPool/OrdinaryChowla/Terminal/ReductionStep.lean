/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Terminal.Linked
public import LeanPool.OrdinaryChowla.Terminal.Incidence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Dimension loss from horizontal approximations -/

@[expose] public section
noncomputable section
namespace Chowla.Terminal
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open OAI.Erdos3.VectorPolynomial Module Real
open Direct StepDrop Chowla.Pair
open scoped TensorProduct

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

variable {s d m : ℕ} {G : Geometry s d} {H p : ℝ}

open Finset Filter Levels MarkedGraph Ladder

variable {D : Scene} {V : Finset ℕ} {k l A : ℕ} {ι : Type*}

/-- Uniform passage from a family with the same horizontal obstruction
to a family on a single smaller rational geometry. -/
def Elimination (F : Filter Scene) (s d : ℕ) : Prop :=
  ∀ A k : ℕ, 1 ≤ k → ∃ S K : ℕ, ∀ᶠ D in F,
    ∀ (G : Geometry s d) (χ : G.L →ₗ[ℚ] ℚ),
      Subdirect.Horizontal χ → χ ≠ 0 →
      (∀ i, rationalLogHeight (χ (G.model.basis i)) ≤ log (rate D.x k)) →
      D.Many (rate D.x k) (fun u f => ∃ T : Nil G,
        Native G D.h (log (rate D.x k)) u f T ∧ Horizontal.Approx χ T A u D.h (rate D.x k)) →
      Drop D d S K

/-- Consequence of the lifted graph estimate on a two-step quotient. -/
def Projection (F : Filter Scene) (s d : ℕ) : Prop :=
  ∀ k l : ℕ, 1 ≤ k → 1 ≤ l →
    ∃ A K : ℕ, ∀ᶠ D in F, ∀ {G : Geometry s d} {ι : Type} [Fintype ι]
      {E : Lift.Edges ι} {z : ι → ℕ} {f : ι → Word} (T : ι → Nil G),
      (∃ x y : G.L, ⁅x, y⁆ ≠ 0) →
      G.model.GeometryComplexityLE (log (rate D.x l)) →
      Graph E z f D.U D.X D.h D.Q (1 / rate D.x k) →
      Links D G z T E l →
      Obstructed D G z T A K

variable {a b B C : ℝ} {j : ℕ}

theorem Elimination.drop (h : Elimination (scenes a b B C j) s d)
    (k A l : ℕ) (hk : 1 ≤ k) :
    ∃ S K : ℕ, ∀ᶠ D in scenes a b B C j, ∀ {G : Geometry s d} {V : Finset ℕ}
      {T : V → Nil G} {f : V → Word},
      Blocks D.X D.h (fun i : V => i.val) →
      (∀ i : V, D.Large (rate D.x k) i.val (f i)) →
      (∀ i : V, Native G D.h (log (rate D.x k)) i.val (f i) (T i)) →
      Obstructed D G (fun i : V => i.val) T A l →
      Drop D d S K := by
  obtain ⟨S, K, hK⟩ := h A (max k l) (hk.trans (le_max_left ..))
  refine ⟨S, K, ?_⟩
  filter_upwards [window, log_rad_tendsto.eventually_ge_atTop 1, hK] with D hw hx hD
  intro G V T f hb hl hn ho
  obtain ⟨χ, hχ, hhor, hb', hm⟩ := selected ho hb Subtype.val_injective hl hn hw.1.scale hx
  exact hD G χ hhor hχ hb' hm

end Chowla.Terminal
