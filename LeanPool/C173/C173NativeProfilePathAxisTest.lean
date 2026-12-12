/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfilePhysicalAxis
public import LeanPool.C173.C173NativeProfileRootTestMeasure
public import LeanPool.C173.C173NativeProfileZeroObservation
public import LeanPool.C173.C173NativeOffDiagonalRootRN

/-! # Comparing the native path root tangent with exactly the same target-law initial test -/
@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal NNReal

namespace C173.Call47
open Pathwise RootDensity Call46
open Call45 (stiffnessShiftSize)

variable {ι Ω Ω' : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {P' : Measure Ω'} (G : SimpleGraph ι) [DecidableRel G.Adj]

/-- The actual native observed root axis derivative, tested with any bounded
time-zero probe, equals the exact differentiated native initial Gibbs
expectation. Only nonnegative perturbations in the seated interval are
used. The target is typed over that interval, not over negative coupling. -/
theorem nativeGraphPathAxis_tested_eq_initial [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] {α κ T da du δ : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) (hda : 0 ≤ da) (hdu : 0 ≤ du)
    (hδ : 0 < δ) {H : ℝ≥0} (hH : 0 < H)
    (hNear : ∀ t ∈ Icc (0 : ℝ) δ, stiffnessShiftSize (harmonicGraphMatrix G α κ)
      (harmonicGraphMatrix G (α + t * da) κ) < α / 4)
    (path : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (target : ∀ t : Icc (0 : ℝ) δ, GibbsQuarticPath P'
      (harmonicGraphMatrix G (α + t.val * da) κ) (fun _ ↦ t.val * du) 0 T) :
    let μ := P.map (path.stateSegment H)
    let obs : StatePath ι H → C(Horizon H, ℝ) := fun p ↦ unweightedReadout.comp p
    let ν := μ.map obs
    let Q := gibbsMeasure 0 0 (harmonicGraphMatrix G α κ) T
    let β := nativeGraphInitialAxisPotential T da du
    ∀ (f : ℝ → Lp ℝ 2 ν) (g : Lp ℝ 2 ν),
      (∀ t ∈ Icc (0 : ℝ) δ, f t =ᵐ[ν]
        nativeGraphConditionalMixedRootJet G H.coe_nonneg μ (harmonicGraphMatrix G α κ) T []
          (α + t * da, κ, t * du)) →
      HasDerivWithinAt f g (Icc 0 δ) 0 →
      ∀ (ψ : ℝ → ℝ), Measurable ψ → ∀ {C : ℝ}, (∀ y, ‖ψ y‖ ≤ C) →
      2 * (∫ y, ψ (nativeZeroObservation H y) * (f 0 y * g y) ∂ν) =
        (∫ x, ψ (unweightedReadout x) * (-β x) ∂Q) +
          (∫ x, ψ (unweightedReadout x) ∂Q) * (∫ x, β x ∂Q) := by
  dsimp only
  classical
  let s := Icc (0 : ℝ) δ
  let K₀ : ι → ι → ℝ := harmonicGraphMatrix G α κ
  let μ := P.map (path.stateSegment H)
  let obs : StatePath ι H → C(Horizon H, ℝ) := fun p ↦ unweightedReadout.comp p
  let ν := μ.map obs
  let : IsFiniteMeasure μ := Measure.isFiniteMeasure_map P _
  let : IsFiniteMeasure ν := Measure.isFiniteMeasure_map μ _
  let L (t : s) := ((P'.map ((target t).stateSegment H)).map obs)
  let L₀ (t : ℝ) := if ht : t ∈ s then L ⟨t, ht⟩ else ν
  intro f g hF hD ψ hψ C hC
  have hL (t : ℝ) (ht : t ∈ s) : L₀ t = ν.withDensity (fun y ↦ ENNReal.ofReal ((f t y) ^ 2)) := by
    let : IsFiniteMeasure (P'.map ((target ⟨t, ht⟩).stateSegment H)) :=
      Measure.isFiniteMeasure_map P' _
    let : IsFiniteMeasure (L ⟨t, ht⟩) := Measure.isFiniteMeasure_map (P'.map ((target ⟨t,
      ht⟩).stateSegment H)) _
    have hcond := native_graph_observed_law_with_real_conditional_density G path (target ⟨t, ht⟩)
      hα hκ (mul_nonneg ht.1 hdu) hT (hNear t ht) hH
    have hLaw : L ⟨t, ht⟩ = ν.withDensity _ := hcond
    have hAc : L ⟨t, ht⟩ ≪ ν :=
      Eq.mpr (congrArg (fun m ↦ m ≪ ν) hLaw) (withDensity_absolutelyContinuous ν _)
    have hRn := nativeGraphConditionalMixedRootJet_matches_target_rn G (α + t * da, κ, t * du)
      hα hκ hT (mul_nonneg ht.1 hdu) (hNear t ht) hH path (target ⟨t, ht⟩)
    have hRn' : (L ⟨t, ht⟩).rnDeriv ν =ᵐ[ν] (fun y ↦ ENNReal.ofReal ((f t y) ^ 2)) := by
      filter_upwards [hRn, hF t ht] with y hy hz
      exact hy.trans (congrArg (fun x : ℝ ↦ ENNReal.ofReal (x ^ 2)) hz.symm)
    have hL₀ : L₀ t = L ⟨t, ht⟩ := dite_eq_left ht
    exact hL₀.trans ((Measure.withDensity_rnDeriv_eq _ _ hAc).symm.trans
      (withDensity_congr_ae hRn'))
  have hs₀ : (0 : ℝ) ∈ s := left_mem_Icc.mpr hδ.le
  have h := nativeRootSquare_tested_map_deriv hs₀ hD L₀ hL
    (nativeZeroObservation H) (measurable_nativeZeroObservation H) ψ hψ hC
  let Γ (t : ℝ) := gibbsMeasure (fun _ : ι ↦ t * du) 0 (harmonicGraphMatrix G (α + t * da) κ) T
  let F (x : ι → ℝ) := ψ (unweightedReadout x)
  have heq (t : ℝ) (ht : t ∈ s) : (∫ x, F x ∂Γ t) =
      ∫ y, ψ y ∂(L₀ t).map (nativeZeroObservation H) := by
    have hL₀ : L₀ t = L ⟨t, ht⟩ := dite_eq_left ht
    rw [hL₀, nativeObservedPath_zero_marginal (target ⟨t, ht⟩) hH,
      integral_map unweightedReadout.continuous.measurable.aemeasurable hψ.aestronglyMeasurable]
  have h' := h.congr heq (heq 0 hs₀)
  have hInit := nativeGraphInitialAxis_bounded_deriv G hα hκ hT hda hdu path F
    (hψ.comp unweightedReadout.continuous.measurable) (fun x ↦ hC (unweightedReadout x))
  have hInit' := hInit.mono (fun _ ht ↦ ht.1 : s ⊆ Ici 0)
  have hUniq := (uniqueDiffOn_Icc hδ) 0 hs₀
  exact (h'.derivWithin hUniq).symm.trans (hInit'.derivWithin hUniq)

end C173.Call47
