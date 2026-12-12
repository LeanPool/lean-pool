/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173FiniteMatrixMasterBox
public import LeanPool.C173.C173Call45NativeMixedGridMoment

/-! The numerical master box for the native graph stiffness and mixed-grid shift. -/

@[expose] public section

open scoped BigOperators NNReal
open Set
open C173.RootDensity (harmonicGraphMatrix)
open C173.Call45 (stiffnessShiftSize)

namespace C173.Call47

/-- Specialize the numerical rectangle to any finite family of native graph models. -/
theorem harmonicGraphMasterBox_exists {ι Γ : Type*} [Fintype ι] [DecidableEq ι]
    [Finite Γ] (graphs : Γ → SimpleGraph ι) [∀ G, DecidableRel (graphs G).Adj]
    {α κ T : ℝ} {H : ℝ≥0} (hα : 0 < α) (hκ : 0 < κ) (hT : 0 < T) :
    let K (G : Γ) (a k : ℝ) := harmonicGraphMatrix (graphs G) a k
    ∃ amin U ρ alo ahi klo khi : ℝ,
      0 < amin ∧ 0 < U ∧ 0 < ρ ∧ ρ < α / 4 ∧
      alo < α ∧ α < ahi ∧ klo < κ ∧ κ < khi ∧
      let s := Icc alo ahi ×ˢ (Icc klo khi ×ˢ Icc 0 U)
      (∀ θ ∈ s, amin ≤ θ.1 ∧ 0 ≤ θ.2.1 ∧ 0 ≤ θ.2.2 ∧ θ.2.2 ≤ U) ∧
      (∀ G : Γ, ∀ θ ∈ s, stiffnessShiftSize (K G α κ) (K G θ.1 θ.2.1) ≤ ρ) ∧
      (∀ G : Γ, 2 * (((ρ + 2 * (∑ i, ∑ j, |K G α κ i j|) * ρ + ρ ^ 2) /
        (4 * T)) * ((H : ℝ) + 2)) < α / (2 * T)) := by
  simpa only [harmonicGraphMatrix, stiffnessShiftSize] using
    finiteMatrixMasterBox_exists (fun G ↦ (graphs G).lapMatrix ℝ) (H := H) hα hκ hT

end C173.Call47
