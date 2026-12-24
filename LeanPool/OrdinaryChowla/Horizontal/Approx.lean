/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Terminal.Native
public import LeanPool.OrdinaryChowla.Subdirect.RealForm
public import LeanPool.OrdinaryChowla.PrimeTwist.ClearEval

/-! # A rational horizontal approximation on the original interval -/

@[expose] public noncomputable section

open OAI.Erdos3 Finset
open scoped TensorProduct

namespace Chowla.Horizontal
open Direct Terminal PrimeTwist.Spectrum

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

variable {s d : ℕ} {G : Geometry s d}

/-- A rational polynomial of degree at most A approximates the
horizontal component of the original orbit throughout the block.
Only the common denominator needs bounding. -/
def Approx (χ : G.L →ₗ[ℚ] ℚ) (T : Nil G) (A u h : ℕ) (V : ℝ) : Prop :=
  ∃ D : ℕ → ℤ, ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ V ∧
    ∀ n ∈ Ico u (u + h), |(m : ℝ) *
      Subdirect.realForm χ (G.model.filtration.realification.polynomialOrbitEval
        (fun _ : Unit => 1) (fun _ => (n : ℤ)) T.orbit).coord - rightEval A D n| ≤ V

theorem Approx.mono {χ : G.L →ₗ[ℚ] ℚ} {T : Nil G} {A u h : ℕ} {V W : ℝ}
    (hA : Approx χ T A u h V) (hVW : V ≤ W) :
    Approx χ T A u h W := by
  obtain ⟨D, m, hm, hv, he⟩ := hA
  exact ⟨D, m, hm, hv.trans hVW, fun n hn => (he n hn).trans hVW⟩

end Chowla.Horizontal
