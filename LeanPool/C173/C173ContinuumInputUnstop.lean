/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173ContinuumUnstop
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! # C173 Continuum Input Unstop -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace C173

noncomputable section

variable {Ω ι E : Type*} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace E]
variable {P : Measure Ω} {K : ι → ι → ℝ} {T : ℝ}

/-- Increasing radii retain every fixed path eventually. The uniform
continuum envelope transfers the joint input law to the unstopped measure. -/
theorem native_inputLaw_of_stopped [IsFiniteMeasure P]
    (path : GibbsQuarticPath P K 0 0 T)
    {adj : ι → ι → ℝ} (hsym : ∀ i j, adj i j = adj j i) (hpos : ∀ i j, 0 ≤ adj i j)
    {α κ u τ : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hu : 0 ≤ u) (hT : 0 < T)
    (hK : ∀ x i, quarticForce K 0 0 x i = α * x i + κ * RootDensity.spring adj x i)
    (hτ : 0 < τ) (U : ℝ → Ω → E) {ν : Measure E}
    (hM : ∀ R : ℕ, AEMeasurable (nativeStoppedWeight path u (R + 1 : ℕ) τ) P)
    (hU : ∀ R : ℕ, AEMeasurable (fun w ↦ U (radiusStop path (R + 1 : ℕ) τ w) w) P)
    (hFull : AEMeasurable (U τ) P)
    (hL : ∀ R : ℕ,
      HasLaw (fun w ↦ U (radiusStop path (R + 1 : ℕ) τ w) w) ν
        (P.withDensity (fun w ↦ ENNReal.ofReal (nativeStoppedWeight path u (R + 1 : ℕ) τ w)))) :
    HasLaw (U τ) ν (P.withDensity (fun w ↦ ENNReal.ofReal (nativeWeightUntil path u τ w))) := by
  let d (R : ℕ) (w : Ω) := ENNReal.ofReal (nativeStoppedWeight path u (R + 1 : ℕ) τ w)
  let dFull (w : Ω) := ENNReal.ofReal (nativeWeightUntil path u τ w)
  let z (R : ℕ) (w : Ω) := U (radiusStop path (R + 1 : ℕ) τ w) w
  let C := (gibbsNormalizer 0 0 K T / gibbsNormalizer (fun _ ↦ u) 0 K T) *
        Real.exp ((9 * (Fintype.card ι : ℝ) * T * u / (8 * α)) * τ)
  refine ⟨hFull.mono_ac (withDensity_absolutelyContinuous _ _), ?_⟩
  ext s hs
  rw [Measure.map_apply_of_aemeasurable (hFull.mono_ac (withDensity_absolutelyContinuous _ _)) hs,
    withDensity_apply₀ _ (hFull.nullMeasurableSet_preimage hs), ← lintegral_indicator₀
      (hFull.nullMeasurableSet_preimage hs)]
  have hval (R : ℕ) : ∫⁻ w, (z R ⁻¹' s).indicator (d R) w ∂P = ν s := by
    have hm := congrArg (fun Q : Measure E ↦ Q s) (hL R).map_eq
    rw [Measure.map_apply_of_aemeasurable ((hU R).mono_ac (withDensity_absolutelyContinuous
      _ _)) hs,
      withDensity_apply₀ _ ((hU R).nullMeasurableSet_preimage hs),
      ← lintegral_indicator₀ ((hU R).nullMeasurableSet_preimage hs)] at hm
    exact hm
  have hm (R : ℕ) : AEMeasurable ((z R ⁻¹' s).indicator (d R)) P :=
    (ENNReal.measurable_ofReal.comp_aemeasurable (hM R)).indicator₀ ((hU
      R).nullMeasurableSet_preimage hs)
  have hbound (R : ℕ) : ∀ᵐ w ∂P, (z R ⁻¹' s).indicator (d R) w ≤ ENNReal.ofReal C := by
    filter_upwards [path.pathwise τ hτ] with w hw
    have hshift : ContinuousOn (path.shifted w) (Icc 0 τ) :=
      continuousOn_pi.2 fun i t ht ↦ (hw.2 t ht i).continuousAt.continuousWithinAt
    have hc : ContinuousOn (fun t ↦ path.state t w) (Icc 0 τ) := hshift.add hw.1
    refine (Set.indicator_le_self' (fun _ _ ↦ zero_le) w).trans (ENNReal.ofReal_le_ofReal ?_)
    exact (le_abs_self _).trans
      (by
        simpa only [Real.norm_eq_abs] using
          nativeStoppedWeight_envelope path hsym hpos hα hκ hu hT hK hτ.le w hc (R + 1 : ℕ))
  have hconv : ∀ᵐ w ∂P, Tendsto (fun R : ℕ ↦ (z R ⁻¹' s).indicator (d R) w) atTop
      (𝓝 (((U τ) ⁻¹' s).indicator dFull w)) := by
    filter_upwards [path.pathwise τ hτ] with w hw
    have hshift : ContinuousOn (path.shifted w) (Icc 0 τ) :=
      continuousOn_pi.2 fun i t ht ↦ (hw.2 t ht i).continuousAt.continuousWithinAt
    have hc : ContinuousOn (fun t ↦ path.state t w) (Icc 0 τ) := hshift.add hw.1
    apply tendsto_const_nhds.congr'
    filter_upwards [(tendsto_add_atTop_nat 1).eventually (radiusStop_eventually_eq_end path w hc)]
      with R hR
    have hR' : radiusStop path (R + 1 : ℕ) τ w = τ := hR
    change ((U τ) ⁻¹' s).indicator dFull w = (z R ⁻¹' s).indicator (d R) w
    by_cases hz : U τ w ∈ s <;>
      simp only [z, d, dFull, mem_preimage, hR', nativeStoppedWeight_eq_weightUntil, hz,
        indicator_of_mem, indicator_of_notMem, not_false_eq_true]
  have hlim := tendsto_lintegral_of_dominated_convergence' (fun _ ↦ ENNReal.ofReal C)
    hm hbound (by simp [lintegral_const, ENNReal.mul_ne_top]) hconv
  simp only [hval] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

end
end C173
