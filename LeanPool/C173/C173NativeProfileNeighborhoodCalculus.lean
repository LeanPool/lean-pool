/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileIFTChart
import Mathlib.Tactic.FunProp

/-! # Calculus in one spring neighborhood of a genuine local matching chart -/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace C173.Call47

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Restricting a joint local smooth chart to nearby fixed-spring lines
gives Fréchet differentiation of the actual root there, and differentiation
of the local matched alternative with the original two-score equation. -/
theorem nativeProfile_neighborhood_chart_calculus {α κ : ℝ}
    {f : NativeGraphParams → F} {g : ℝ → F} {χ : ℝ × ℝ → NativeGraphParams}
    (A U : F) (hf : ContDiffAt ℝ 5 f (α, κ, 0)) (hχ : ContDiffAt ℝ 5 χ (0, κ))
    (hMatch : ∀ᶠ p in 𝓝 ((0, κ) : ℝ × ℝ), (χ p).2.1 = p.2 ∧
      nativeRegularReadout A U (f (χ p)) = nativeRegularReadout A U (g p.1)) :
    ∀ᶠ k in 𝓝 κ,
      ∃ (D : NativeGraphParams →L[ℝ] F) (z : NativeGraphParams),
        HasFDerivAt f D (α,k,0) ∧ HasDerivAt (fun t ↦ χ (t,k)) z 0 ∧
        ∀ᶠ t in 𝓝 (0:ℝ), (χ (t,k)).2.1 = k ∧
          nativeRegularReadout A U (f (χ (t,k))) = nativeRegularReadout A U (g t) := by
  have hlineF : Tendsto (fun k : ℝ ↦ ((α,k,0) : NativeGraphParams)) (𝓝 κ) (𝓝 (α,κ,0)) := by
    have hC : Continuous (fun k : ℝ ↦ ((α,k,0) : NativeGraphParams)) := by fun_prop
    exact hC.continuousAt
  have hlineχ : Tendsto (fun k : ℝ ↦ ((0,k) : ℝ × ℝ)) (𝓝 κ) (𝓝 (0,κ)) := by
    have hC : Continuous (fun k : ℝ ↦ ((0,k) : ℝ × ℝ)) := by fun_prop
    exact hC.continuousAt
  have hfE : ∀ᶠ k in 𝓝 κ, ContDiffAt ℝ 5 f (α,k,0) :=
    hlineF.eventually (hf.eventually (by decide))
  have hχE : ∀ᶠ k in 𝓝 κ, ContDiffAt ℝ 5 χ (0,k) :=
    hlineχ.eventually (hχ.eventually (by decide))
  obtain ⟨V,hVM,hVO,hV0⟩ := mem_nhds_iff.mp hMatch
  have hVE : ∀ᶠ k in 𝓝 κ, (0,k) ∈ V := hlineχ.eventually (hVO.mem_nhds hV0)
  filter_upwards [hfE,hχE,hVE] with k hfk hχk hVk
  have hC : Continuous (fun t : ℝ ↦ (t,k)) := by fun_prop
  have hχD : DifferentiableAt ℝ (fun t ↦ χ (t,k)) 0 :=
    (hχk.differentiableAt (by decide)).comp 0
      ((hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) k)).differentiableAt
  refine ⟨_,_,(hfk.differentiableAt (by decide)).hasFDerivAt,hχD.hasDerivAt,?_⟩
  have he : ∀ᶠ t in 𝓝 (0:ℝ), (t,k) ∈ V := hC.continuousAt (hVO.mem_nhds hVk)
  exact he.mono (fun _ ht ↦ hVM ht)

end C173.Call47
