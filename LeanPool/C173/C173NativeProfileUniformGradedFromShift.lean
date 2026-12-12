/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileNativeGradedFeasibility
public import LeanPool.C173.C173NativeProfileFiniteResidualMinimum
import Mathlib.Tactic.Linarith

/-! # Separate T5's true vector limit from the alternative mixed shift -/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology
namespace C173.Call47

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The genuine common T5 vector limit and the actual uniform *single*
alternative mixed shift suffice for the full graded two-law expansion.
The shift is a distinct proof obligation, retaining the original
three-coordinate path. No nonzero secant or positive profile claim
is hidden in this triangle-inequality bridge. -/
theorem nativeProfile_uniform_graded_from_shift {α κ T : ℝ}
    (fR : ℝ → F) (fS : NativeGraphParams → F) (A U K q : F)
    (hT5 : Tendsto (fun g : ℝ ↦ (g^4)⁻¹ • (fR g-fS (α,κ,g)))
      (𝓝[Ioi 0] 0) (𝓝 q))
    (hShift : ∀ M ε : ℝ, 0 < ε → ∀ᶠ g in 𝓝[Ioi (0:ℝ)] 0, ∀ z : ℝ × ℝ × ℝ,
      ‖z‖ ≤ M →
      ‖(g^4)⁻¹ • (fS (nativeProfileGradedPath α κ T g z)-fS (α,κ,g))-
        nativeProfileNuisance A U K z‖ ≤ ε) :
    ∀ M ε : ℝ, 0 < ε → ∀ᶠ g in 𝓝[Ioi (0:ℝ)] 0, ∀ z : ℝ × ℝ × ℝ,
      ‖z‖ ≤ M →
      ‖(g^4)⁻¹ • (fR g-fS (nativeProfileGradedPath α κ T g z))-
        (q-nativeProfileNuisance A U K z)‖ ≤ ε := by
  intro M ε hε
  have he : 0 < ε/2 := by positivity
  have h₁ : ∀ᶠ g in 𝓝[Ioi (0:ℝ)] 0,
      ‖(g^4)⁻¹ • (fR g-fS (α,κ,g))-q‖ < ε/2 := by
    have h := (Metric.tendsto_nhds.mp hT5) (ε/2) he
    simpa only [dist_eq_norm] using h
  filter_upwards [h₁,hShift M (ε/2) he] with g hg ha
  intro z hz
  let W := fS (nativeProfileGradedPath α κ T g z)
  let V := fS (α,κ,g)
  let N := nativeProfileNuisance A U K z
  let c := (g^4)⁻¹
  have hh : c • (fR g-W)-(q-N) =
      (c • (fR g-V)-q)-(c • (W-V)-N) := by
    simp only [smul_sub]
    abel
  change ‖c • (fR g-W)-(q-N)‖ ≤ ε
  rw [hh]
  have h := (norm_sub_le _ _).trans (add_le_add hg.le (ha z hz))
  exact h.trans (by linarith)

end C173.Call47
