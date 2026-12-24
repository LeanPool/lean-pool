/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B169.IntegratedAffinity
public import Mathlib.MeasureTheory.Group.Prod

/-! Exact positive-gap to total-duration change of coordinates.
For every nonnegative measurable test, the last strictly positive
wait is retained through the Lebesgue translation. -/

@[expose] public section
namespace U12B172
open Set MeasureTheory Function
open scoped ENNReal
noncomputable section




/-- Lebesgue measure restricted to strictly positive elapsed times. -/
def positiveTime : Measure ℝ := volume.restrict (Ioi (0:ℝ))

instance positiveTime_sigma : SigmaFinite positiveTime := by unfold positiveTime;infer_instance

variable {B : Type*} [MeasurableSpace B] (μ : Measure B) [SigmaFinite μ]
variable {τ : B → ℝ}

/-- Measurable change of coordinates adding the base-dependent elapsed time to the real
coordinate. -/
def addElapsed (mτ : Measurable τ) : B×ℝ ≃ᵐ B×ℝ where
  toEquiv :=
    { toFun:=fun p=>(p.1,τ p.1+p.2)
      invFun:=fun p=>(p.1,p.2-τ p.1)
      left_inv:=fun p=>by simp
      right_inv:=fun p=>by simp }
  measurable_toFun := measurable_fst.prodMk ((mτ.comp measurable_fst).add measurable_snd)
  measurable_invFun := measurable_fst.prodMk (measurable_snd.sub (mτ.comp measurable_fst))

/-- Points whose time coordinate is strictly larger than their base-dependent threshold. -/
def wedge (τ : B → ℝ) : Set (B×ℝ) := {p | τ p.1<p.2}

theorem wedge_measurable (mτ : Measurable τ) : MeasurableSet (wedge τ) :=
  measurableSet_lt (mτ.comp measurable_fst) measurable_snd

theorem addElapsed_preserving (mτ : Measurable τ) :
    MeasurePreserving (addElapsed mτ) (μ.prod volume) (μ.prod volume) := by
  change MeasurePreserving (fun p:B×ℝ=>(p.1,τ p.1+p.2)) (μ.prod volume) (μ.prod volume)
  exact (MeasurePreserving.id μ).skew_product (g:=fun z x=>τ z+x)
    ((mτ.comp measurable_fst).add measurable_snd)
    (Filter.Eventually.of_forall (fun z=>map_add_left_eq_self volume (τ z)))

/-- The entire product of prior coordinates and a positive residual
wait is pushed to the exact measurable positive chronological wedge. -/
theorem positive_wedge_map (mτ : Measurable τ) :
    (μ.prod positiveTime).map (addElapsed mτ)=
      (μ.prod volume).restrict (wedge τ) := by
  have eq : (addElapsed mτ ⁻¹' wedge τ)=univ ×ˢ Ioi (0:ℝ) := by
    ext p
    change (τ p.1<τ p.1+p.2)↔True ∧ 0<p.2
    simp
  rw [←(addElapsed_preserving μ mτ).map_eq,Measure.restrict_map
    (addElapsed mτ).measurable (wedge_measurable mτ),eq,
    ←Measure.prod_restrict,Measure.restrict_univ]
  rfl

theorem wedge_lintegral (mτ : Measurable τ) (f : B × ℝ → ℝ≥0∞) :
    (∫⁻ p, f p ∂μ.prod positiveTime) =
      ∫⁻ p in wedge τ, f ((addElapsed mτ).symm p) ∂μ.prod volume := by
  rw [← positive_wedge_map μ mτ, lintegral_map_equiv _ (addElapsed mτ)]
  simp

/-- Tonelli form of the exact change of variables, with the physical
total time positive whenever the spent times are nonnegative. -/
theorem integrated_chart (mτ : Measurable τ) (pτ : ∀ᵐ z ∂μ, 0 ≤ τ z) (f : B × ℝ → ℝ≥0∞)
    (mf : Measurable f) :
    (∫⁻ p, f p ∂μ.prod positiveTime) =
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ z, if τ z < t then f (z, t - τ z) else 0 ∂μ := by
  rw [wedge_lintegral μ mτ f, ← lintegral_indicator (wedge_measurable mτ)]
  let F : B × ℝ → ℝ≥0∞ := (wedge τ).indicator (f ∘ (addElapsed mτ).symm)
  have mF : Measurable F :=
    (mf.comp (addElapsed mτ).symm.measurable).indicator (wedge_measurable mτ)
  change (∫⁻ p, F p ∂μ.prod volume) = _
  rw [lintegral_prod_symm' _ mF, ← lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr
  intro t
  by_cases ht : 0 < t
  · rw [Set.indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht)]
    rfl
  · rw [Set.indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht)]
    calc
      _ = ∫⁻ _z, (0 : ℝ≥0∞) ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [pτ] with z hz
        exact
          Set.indicator_of_notMem (show (z, t) ∉ wedge τ from fun h => ht (hz.trans_lt h)) _
      _ = 0 := by simp

end
end U12B172
