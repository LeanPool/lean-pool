/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileNativeGradedRemainder
public import LeanPool.C173.C173NativeProfileNativeLinearColumns
public import LeanPool.C173.C173NativeProfileUniformGradedFromShift
import Mathlib.Tactic.Linarith

/-! # Original graded fourth-order shift and uniform Appendix F expansion -/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology
namespace C173.Call47

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- This is the uniform original graded expansion in bounded coefficients,
with nuisance columns written as actual ordered root words. The native
spring column is half the third word minus the signed first shear times
the true mixed trap/quartic word. No competitive localization or strict
nonspan claim enters this proof. -/
theorem nativeProfile_B6_uniform_graded_words {fS : NativeGraphParams → F} (fR : ℝ → F)
    (B : List NativeGraphParams → NativeGraphParams → F) (q₄ : F)
    {α κ T alo ahi klo khi U : ℝ}
    (hal : alo < α) (hah : α < ahi) (hkl : klo < κ) (hkh : κ < khi) (hU : 0 < U)
    (hF : ContDiffAt ℝ 5 fS (α, κ, 0))
    (hAxis : (fun t : ℝ ↦ fS (α,κ+t,0)) =ᶠ[𝓝 0] fun _ ↦ fS (α,κ,0))
    (hRep : ∀ θ ∈ nativeGraphRectangle (alo,klo,0) (ahi,khi,U), fS θ = B [] θ)
    (hD : ∀ (w : List NativeGraphParams) (a v : NativeGraphParams) (q : Set ℝ), Convex ℝ q →
      (∀ t ∈ q, a+t • v ∈ nativeGraphRectangle (alo,klo,0) (ahi,khi,U)) → ∀ t ∈ q,
      HasDerivWithinAt (fun z : ℝ ↦ B w (a+z • v)) (B (v::w) (a+t • v)) q t)
    (hK : B [nativeGraphBasis 1] (α,κ,0) = 0)
    (hKU : B [nativeGraphBasis 2,nativeGraphBasis 1] (α,κ,0) =
      (3*nativeProfileDarkSpringSlope α κ T) • B [nativeGraphBasis 0] (α,κ,0))
    (hT5 : Tendsto (fun g : ℝ ↦ (g ^ 4)⁻¹ • (fR g-fS (α,κ,g)))
      (𝓝[Ioi 0] 0) (𝓝 ((1/2:ℝ) • q₄))) :
    let A := B [nativeGraphBasis 0] (α,κ,0)
    let U₀ := B [nativeGraphBasis 2] (α,κ,0)
    let K := (1/2:ℝ) • B [nativeGraphBasis 2,nativeGraphBasis 2,nativeGraphBasis 1] (α,κ,0) -
      (3*nativeProfileDarkSpringSlope α κ T) • B [nativeGraphBasis 2,nativeGraphBasis 0] (α,κ,0)
    ∀ M ε : ℝ, 0 < ε → ∀ᶠ g in 𝓝[Ioi (0:ℝ)] 0, ∀ z : ℝ × ℝ × ℝ,
      ‖z‖ ≤ M →
      ‖(g ^ 4)⁻¹ • (fR g-fS (nativeProfileGradedPath α κ T g z))-
        ((1/2:ℝ) • q₄-nativeProfileNuisance A U₀ K z)‖ ≤ ε := by
  let A := B [nativeGraphBasis 0] (α,κ,0)
  let U₀ := B [nativeGraphBasis 2] (α,κ,0)
  let K := (1/2:ℝ) • B [nativeGraphBasis 2,nativeGraphBasis 2,nativeGraphBasis 1] (α,κ,0) -
    (3*nativeProfileDarkSpringSlope α κ T) • B [nativeGraphBasis 2,nativeGraphBasis 0] (α,κ,0)
  refine nativeProfile_uniform_graded_from_shift fR fS A U₀ K ((1/2:ℝ) • q₄) hT5 ?_
  intro M ε hε
  have he : 0 < ε/2 := by linarith
  have hL := nativeProfile_B6_word_linear_shift B hal hah hkl hkh hU hF hRep hD hK hKU M (ε/2) he
  have hR := nativeProfile_uniform_graded_remainder (T := T) fS hF hAxis M (ε/2) he
  filter_upwards [hL,hR] with g hLg hRg z hz
  let d := nativeProfileGradedPath α κ T g z-(α,κ,g)
  let v := fS (nativeProfileGradedPath α κ T g z)-fS (α,κ,g)
  let L := fderiv ℝ fS (α,κ,g) d
  let N := nativeProfileNuisance A U₀ K z
  let r := (g ^ 4)⁻¹
  have hs : r • v-N = r • (v-L)+(r • L-N) := by simp only [smul_sub]; abel
  change ‖r • v-N‖ ≤ ε
  rw [hs]
  exact ((norm_add_le _ _).trans (add_le_add (hRg z hz) (hLg z hz))).trans (by linarith)

end C173.Call47
