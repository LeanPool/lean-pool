/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.Drift
public import LeanPool.LiYau.CD.Compact

/-! # Smoothness of the weighted curvature quantity -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
open VectorForm
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace DiffusionSymbol
variable {f g : X → ℝ} {x : X} (A : DiffusionSymbol I X)
variable [MeasurableSpace X] {μ : Measure X}
variable {A} [BorelSpace X]
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
  (s : SmoothDensity I μ ν)
variable (A)
include s
local notation "Y" => VectorForm.horizontal
variable [I.Boundaryless]
open Curvature Curvature.Calculus
variable {u F : ℝ → X → ℝ} {a b t R N c ρ κ : ℝ}
  {Z : DiffusionSymbol I X}
local notation "𝒟" => A.calculus s Z
local notation "g₀" => fun r => log ∘ u r
local notation "Q" => quantity 𝒟 (g₀) a b R c
variable (h : Smooth I (Ioi 0) u) (p : ∀ t > 0, ∀ x, 0 < u t x)
  (e : ∀ t > 0, timeD u t = A.operator s (u t))
include h p e

variable (Z a b R c)
theorem quantity_smooth :
    Smooth I (Ioi 0) (Q) := by
  have H := log_heat (D:=𝒟) h p e
  intro t j x
  let z : ℝ × X → ℝ := fun w => w.1 - a
  have C : ContMDiffAt (𝓘(ℝ,ℝ).prod I) 𝓘(ℝ,ℝ) ∞ z (t,x) :=
    contMDiffAt_fst.sub contMDiffAt_const
  have k : ContMDiffAt (𝓘(ℝ,ℝ).prod I) 𝓘(ℝ,ℝ) ∞
      (fun w : ℝ × X => -timeWeight b R (z w)) (t,x) := by
    unfold timeWeight
    exact ((contMDiffAt_const.mul (C.pow 2)).add
      ((contMDiffAt_const.mul (C.pow 3)).div_const _)).neg
  exact (((C.pow 2).mul ((𝒟).G_smooth isOpen_Ioi H.1 t j x)).add
    ((contMDiffAt_const.mul (C.pow 3)).mul ((𝒟).Z_smooth isOpen_Ioi H.1 t j x))).add
      (k.mul (H.1.time t j x))

variable (N)
theorem weighted_smooth :
    Smooth I (Ioi 0) (fun r y => u r y * ((Q) r y - loss b N R (r-a))) := by
  intro t j x
  have C : ContMDiffAt (𝓘(ℝ,ℝ).prod I) 𝓘(ℝ,ℝ) ∞ (fun w : ℝ × X => w.1 - a) (t,x) :=
    contMDiffAt_fst.sub contMDiffAt_const
  refine (h t j x).mul ((quantity_smooth A s a b R c Z h p e t j x).sub ?_)
  exact ((show ContDiff ℝ ∞ (loss b N R) by unfold loss; fun_prop).contDiffAt.contMDiffAt.comp _ C)

end DiffusionSymbol
end
end LiYau
