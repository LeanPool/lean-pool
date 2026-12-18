/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Terminal.Descent
public import LeanPool.OrdinaryChowla.Forbidden.Scene
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Common horizontal obstruction on a selected set of vertices -/

@[expose] public section
noncomputable section
namespace Chowla.Terminal
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open OAI.Erdos3.VectorPolynomial Module Real
open Direct
open scoped TensorProduct

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

variable {s d m : ℕ} {G : Geometry s d} {H p : ℝ}

open Finset Filter Levels MarkedGraph Ladder

variable {D : Scene} {V : Finset ℕ} {k l A : ℕ} {ι : Type*}

/-- A common horizontal character but individual rational polynomials.
The degree is fixed independently of the geometry, as is the complexity
exponent. -/
def Obstructed (D : Scene) (G : Geometry s d) (z : ι → ℕ)
    (T : ι → Nil G) (A k : ℕ) : Prop :=
  ∃ χ : G.L →ₗ[ℚ] ℚ, χ ≠ 0 ∧ Subdirect.Horizontal χ ∧
    (∀ i, rationalLogHeight (χ (G.model.basis i)) ≤ log (rate D.x k)) ∧
    ∃ W : Finset ι, D.Y ≤ rate D.x k * W.card ∧
      ∀ i ∈ W, Horizontal.Approx χ (T i) A (z i) D.h (rate D.x k)

/-- Restore the set of locations from a finite set of indices. -/
theorem selected {T : ι → Nil G} {z : ι → ℕ} {f : ι → Word}
    (h : Obstructed D G z T A l)
    (hb : Blocks D.X D.h z) (hz : Function.Injective z)
    (hl : ∀ i, D.Large (rate D.x k) (z i) (f i))
    (ht : ∀ i, Native G D.h (log (rate D.x k)) (z i) (f i) (T i))
    (hr : 1 ≤ R D.x) (hx : 1 ≤ log (R D.x)) :
    ∃ χ : G.L →ₗ[ℚ] ℚ, χ ≠ 0 ∧ Subdirect.Horizontal χ ∧
      (∀ i, rationalLogHeight (χ (G.model.basis i)) ≤ log (rate D.x (max k l))) ∧
      D.Many (rate D.x (max k l)) (fun u g => ∃ t : Nil G,
        Native G D.h (log (rate D.x (max k l))) u g t ∧
        Horizontal.Approx χ t A u D.h (rate D.x (max k l))) := by
  obtain ⟨χ, hχ, hhor, hχ', W, hW, happ⟩ := h
  have hk := rate_mono hx (le_max_left k l)
  have hl' := rate_mono hx (le_max_right k l)
  have hh : Blocks D.X D.h (fun w : W.image z => w.val) := by
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact hb.extent i
    · rintro ⟨x, hx⟩ ⟨y, hy⟩ hne
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      obtain ⟨j, _, rfl⟩ := mem_image.mp hy
      exact hb.sep i j (fun he => hne (Subtype.ext (congrArg z he)))
  refine ⟨χ, hχ, hhor, fun i => (hχ' i).trans (log_le_log (rate_pos ..) hl'),
    rate_ge_one hr _, W.image z, hh, ?_, ?_⟩
  · rw [card_image_of_injective _ hz]
    exact hW.trans (mul_le_mul_of_nonneg_right hl' (Nat.cast_nonneg _))
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact ⟨f i, ⟨T i, (ht i).mono (log_le_log (rate_pos ..) hk), (happ i hi).mono hl'⟩,
      (hl i).mono hk⟩

end Chowla.Terminal
