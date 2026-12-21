/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Direct.Joint
public import LeanPool.OrdinaryChowla.Progressions.Nilpotent.NativeNilsequenceExpansion

/-! # A test on the product with its conjugate partner -/

@[expose] public section
noncomputable section
open OAI.Erdos3
open scoped TensorProduct

namespace Chowla.Direct.Joint

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

theorem exists_cross {s d : ℕ} (G : Geometry s d) {p : ℝ} (hp : 2 ≤ p)
    (A B : G.model.Niltest (fun _ : Unit => 1))
    (hA : A.ComplexityLE p) (hB : B.ComplexityLE p)
    (hA' : A.normBound ≤ 1) (hB' : B.normBound ≤ 1) :
    ∃ T : (space (fun _ : Bool => G)).model.Niltest (fun _ : Unit => 1),
      T.ComplexityLE (productNiltestBudget p) ∧ T.normBound ≤ 1 ∧
      T.orbit = combine (fun _ : Bool => G) (fun i => if i then B.orbit else A.orbit) ∧
      (∀ x, T.eval x = A.eval x * star (B.eval x)) ∧
      (∀ z, T.observable z = A.observable (view (fun _ : Bool => G) false z) *
        star (B.observable (view (fun _ : Bool => G) true z))) := by
  let D := fun _ : Bool => G
  let a : Bool → G.Observable p
    | false => ⟨A, hA, hA'⟩
    | true => ⟨B.conjugate, hB, hB'⟩
  have h₀ : 0 ≤ p := by linarith
  have hι : (Fintype.card Bool : ℝ) ≤ p := by simpa using hp
  let S := test D h₀ hι a
  refine ⟨S.val, S.property.1, S.property.2, ?_, ?_, ?_⟩
  · refine (test_orbit D h₀ hι a).trans (congrArg (combine D) ?_)
    funext i
    cases i <;> rfl
  · intro x
    dsimp only [S]
    rw [test_eval D h₀ hι a, Fintype.prod_bool]
    exact mul_comm _ _
  · intro z
    dsimp only [S]
    rw [test_observable D h₀ hι a, Fintype.prod_bool]
    exact mul_comm _ _

end Chowla.Direct.Joint
