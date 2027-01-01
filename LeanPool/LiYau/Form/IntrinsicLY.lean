/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.IntrinsicHeat
public import LeanPool.LiYau.Form.OrbitLY

/-! # Transfer of the intrinsic kernel estimate directly from form data -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)


/-- The pointwise-in-time Li–Yau bound for almost every point in each kernel row. -/
def HasLY (p : ℝ → X → X → ℝ) (A Λ δ : ℝ) : Prop :=
  ∀ t > 0, ∀ x : X, ∀ᵐ y ∂μ, h.localGamma d (fun z => Real.log (p t x z)) y ≤
    δ * (deriv (fun s => p s x y) t / p t x y) + Λ + A / t

/-- A positive representative of the solution with an intrinsic Li–Yau estimate. -/
def SolutionLY (T A Λ δ : ℝ) (u w : ℝ → X → ℝ) : Prop :=
  (∀ᵐ t ∂volume, t ∈ Ioo 0 T → w t =ᵐ[μ] u t) ∧
  (∀ t ∈ Ioo 0 T, ∀ x, 0 < w t x) ∧
  (∀ k : ℕ, ContinuousOn (fun q : ℝ × X => iteratedDeriv k (fun s => w s q.2) q.1)
    (Ioo 0 T ×ˢ univ)) ∧
  (∀ k : ℕ, ∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (iteratedDeriv k (fun s => w s x))
    (iteratedDeriv (k+1) (fun s => w s x) t) t) ∧
  ∀ t ∈ Ioo 0 T, D.LocalDomain univ (fun x => Real.log (w t x)) ∧
    ∀ᵐ y ∂μ, h.localGamma d (fun x => Real.log (w t x)) y ≤
      δ * (deriv (fun s => w s y) t / w t y) + Λ + A / t

variable [μ.IsOpenPosMeasure] (m : h.Intrinsic d)
  {p : ℝ → X → X → ℝ} (K : h.Kernel p) {T A Λ δ : ℝ} {u : ℝ → X → ℝ}

include m K

theorem intrinsic_global_LY [CompleteSpace X] (hδ : 0 < δ) (l : h.HasLY d p A Λ δ)
    (hu : D.PositiveWeak T u) (z : D.GlobalEnergy (Ioo 0 T) u) :
    ∃ w, h.SolutionLY d T A Λ δ u w := by
  let : GeodesicSpace X := h.intrinsic_geodesic d m
  have : SFinite (K.intrinsicHeat h d m).μ := (inferInstance : SFinite μ)
  exact (K.intrinsicHeat h d m).global_form_LY (D := D) (K.intrinsicHeat_kernel h d m)
    hδ ((K.intrinsicHeat_LY_iff h d m A Λ δ).mpr l) hu z

theorem intrinsic_compact_LY [CompactSpace X] (hδ : 0 < δ) (l : h.HasLY d p A Λ δ)
    (hu : D.PositiveWeak T u) : ∃ w, h.SolutionLY d T A Λ δ u w :=
  h.intrinsic_global_LY d m K hδ l hu hu.1.globalEnergy

end
end LiYau.FormData.IsDirichlet
