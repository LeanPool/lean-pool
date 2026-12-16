/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Arr.Defs
import LeanPool.FPPFluctuations.Arr.Limit.Core
import LeanPool.FPPFluctuations.Arr.Local.Rotation
import LeanPool.FPPFluctuations.Arr.Modulus.Main
import LeanPool.FPPFluctuations.Record.Basic
import LeanPool.FPPFluctuations.IsotropicVariance.Infra.TimeConstant.SettingBounds
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! # The one-point marginal of the centered limit field -/

public section

open Filter MeasureTheory Topology
open IsotropicVariance IsotropicVariance.Paper FPPFluctuations.Record FPPFluctuations.Strip
open scoped ENNReal

namespace FPPFluctuations.Arr.ArrLimit

universe u

private theorem aemeasurable_arr_prelimReal (X : Setting.{u} 1) (L A u v : ℝ) (z : ℝ × ℝ) :
    AEMeasurable (fun ω => prelimReal X L A ω u v z) X.P :=
  ((Infra.TimeConstant.aestronglyMeasurable_passTime X _ _).aemeasurable.sub
    aemeasurable_const).div_const A

private theorem tendsto_axial_duration_and_correction {X : Setting.{u} 1}
    (hnorm : X.IsNormalized) {m M : ℝ} (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) {L : ℕ → ℝ}
    (hL : IsRecordSeq X L) (p : TimePair) (x y : ℝ) :
    Tendsto (fun k => dist (pt (p.u * L k) (x * arrW (L k) (envelope X (L k))))
        (pt (p.v * L k) (y * arrW (L k) (envelope X (L k)))) / L k) atTop (𝓝 (p.dur : ℝ)) ∧
    Tendsto (fun k => eucCorr (L k) (envelope X (L k)) p.u p.v x y) atTop (𝓝 (kin p.dur x y)) := by
  let A (k : ℕ) := envelope X (L k)
  have ht : (p.dur : ℝ) = (p.v : ℝ) - p.u := Rat.cast_sub p.v p.u
  have hp : (p.u : ℝ) < p.v := by exact_mod_cast p.u_lt_v
  have hr : 0 < (p.dur : ℝ) := ht ▸ sub_pos.mpr hp
  have hκ : Tendsto (fun k => A k / L k) atTop (𝓝 0) :=
    (tendsto_envelope_div X hnorm hm hX).comp hL.2
  have hpos : ∀ᶠ k in atTop, 0 < L k ∧ 0 < A k := by
    filter_upwards [hL.2.eventually_ge_atTop (1 : ℝ)] with k hk
    have hLpos := zero_lt_one.trans_le hk
    exact ⟨hLpos, (Real.rpow_pos_of_pos hLpos _).trans_le (trialScale_envelope X hk).2.1⟩
  have hcorr : Tendsto (fun k => eucCorr (L k) (A k) p.u p.v x y) atTop (𝓝 (kin p.dur x y)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      (g := fun k => A k / L k * (y - x) ^ 4 / (p.dur : ℝ) ^ 3) ?_ ?_
    · filter_upwards [hpos] with k hk
      rw [Real.dist_eq, eucCorr_eq_phiCorr hk.1 hk.2 hp, ← ht]
      simpa only [kin, sub_zero] using
        (abs_phiCorr_sub_kin_le (b := y - x) (div_nonneg hk.2.le hk.1.le) hr)
    · simpa only [zero_mul, zero_div] using (hκ.mul_const ((y - x) ^ 4)).div_const ((p.dur : ℝ) ^ 3)
  refine ⟨?_, hcorr⟩
  have h := tendsto_const_nhds (x := (p.dur : ℝ)) |>.add (hκ.mul hcorr)
  rw [zero_mul, add_zero] at h
  apply h.congr'
  filter_upwards [hpos] with k hk
  rw [ht, eucCorr]
  change _ = dist (pt (p.u * L k) (x * arrW (L k) (A k)))
    (pt (p.v * L k) (y * arrW (L k) (A k))) / L k
  field_simp [hk.1.ne', hk.2.ne']
  ring

/-- (2) At any fixed pair of spatial points `𝒮_{u,v}(x, y) = 𝒟_{u,v}(x, y) − K_{v−u}(x, y)` has the
law of `𝒟_{0,v−u}(0, 0)` (l.268, l.282 last sentence). -/
theorem map_eval_sub_kin (m M : ℝ) (X : Setting.{u} 1) (hnorm : X.IsNormalized) (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) {L : ℕ → ℝ} (hL : IsRecordSeq X L)
    {μ : ProbabilityMeasure FieldArray} (hμ : IsArrLimit X L μ) (p : TimePair) (x y : ℝ) :
    (μ : Measure FieldArray).map (fun ζ => ζ p (x, y) - kin p.dur x y) =
      (μ : Measure FieldArray).map (fun ζ => ζ (pair 0 p.dur p.dur_pos) (0, 0)) := by
  let A (k : ℕ) := envelope X (L k)
  let ax := pair 0 p.dur p.dur_pos
  let v (k : ℕ) := dist (pt (p.u * L k) (x * arrW (L k) (A k)))
    (pt (p.v * L k) (y * arrW (L k) (A k))) / L k
  let F (k : ℕ) (ω : X.Ω) := prelimReal X (L k) (A k) ω 0 p.dur (0, 0)
  let G (k : ℕ) (ω : X.Ω) := prelimReal X (L k) (A k) ω 0 (v k) (0, 0)
  let D (k : ℕ) (_ω : X.Ω) := eucCorr (L k) (A k) p.u p.v x y - kin p.dur x y
  let H (k : ℕ) := G k + D k
  let Z (ζ : FieldArray) := ζ ax (0, 0)
  let U (ζ : FieldArray) := ζ p (x, y) - kin p.dur x y
  have hZ : Continuous Z := continuous_arrEval ax (0, 0)
  have hU : Continuous U := (continuous_arrEval p (x, y)).sub continuous_const
  have hF (k : ℕ) : AEMeasurable (F k) X.P := aemeasurable_arr_prelimReal X _ _ _ _ _
  have hG (k : ℕ) : AEMeasurable (G k) X.P := aemeasurable_arr_prelimReal X _ _ _ _ _
  obtain ⟨hv, hcorr⟩ := tendsto_axial_duration_and_correction hnorm hm hX hL p x y
  let ν (k : ℕ) := prelimLaw X (L k) (A k)
  have hFdist : TendstoInDistribution F atTop Z (fun _ => X.P) (μ : Measure FieldArray) := by
    refine ⟨hF, hZ.measurable.aemeasurable, ?_⟩
    apply (μ.tendsto_map_of_tendsto_of_continuous ν hμ hZ).congr'
    apply Eventually.of_forall
    intro k
    apply Subtype.ext
    change (X.P.map (prelimField X (L k) (A k))).map Z = X.P.map (F k)
    rw [AEMeasurable.map_map_of_aemeasurable hZ.measurable.aemeasurable (aemeasurable_prelimField X
    _ _)]
    congr 1
    funext ω
    change prelimReal X _ _ ω (↑(0 : ℚ)) p.dur (0, 0) = _
    rw [Rat.cast_zero]
  have hclose : TendstoInMeasure X.P (G - F) atTop 0 := by
    rw [tendstoInMeasure_iff_dist]
    intro η hη
    apply ENNReal.tendsto_nhds_zero.mpr
    intro ε hε
    obtain ⟨e, he, heε⟩ : ∃ e : ℝ, 0 < e ∧ ENNReal.ofReal e ≤ ε := by
      by_cases htop : ε = ∞
      · exact ⟨1, one_pos, htop ▸ le_top⟩
      · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' htop, (ENNReal.ofReal_toReal htop).le⟩
    have hr : 0 < (p.dur : ℝ) := by exact_mod_cast p.dur_pos
    obtain ⟨δ, ε₀, L₀, hδ, hε₀, hb⟩ := time_modulus_of_trialScale m M
      p.dur p.dur 0 (η / 2) e hr le_rfl (half_pos hη) he
    filter_upwards [eventually_record_trialScale hnorm hm hX hL L₀ hε₀,
      Metric.tendsto_nhds.mp hv δ hδ] with k hk hkv
    rw [Real.dist_eq] at hkv
    refine le_trans (measure_mono ?_) ((hb X hnorm hm hX _ _ hk.1 hk.2.1 hk.2.2 0 p.dur
      0 (v k) 0 0 (by rw [sub_zero]) (by rw [sub_zero])
      (by simpa only [sub_self, abs_zero] using hδ.le) hkv.le
      (by rw [abs_zero]) (by rw [abs_zero])).trans heε)
    intro ω hω
    change η ≤ dist (G k ω - F k ω) 0 at hω
    change η / 2 < |F k ω - G k ω|
    rw [Real.dist_eq, sub_zero, abs_sub_comm] at hω
    exact (half_lt_self hη).trans_le hω
  have hGdist := tendstoInDistribution_of_tendstoInMeasure_sub G Z hFdist hclose hG
  have hD : TendstoInMeasure X.P D atTop (fun _ => (0 : ℝ)) := by
    have hd := hcorr.sub_const (kin p.dur x y)
    rw [sub_self] at hd
    rw [tendstoInMeasure_iff_dist]
    intro η hη
    apply tendsto_const_nhds.congr'
    filter_upwards [Metric.tendsto_nhds.mp hd η hη] with k hk
    have hset : {ω : X.Ω | η ≤ dist (D k ω) 0} = ∅ := by
      ext ω
      exact ⟨fun hω => (not_le_of_gt hk) hω, False.elim⟩
    rw [hset, measure_empty]
  have hHdist : TendstoInDistribution H atTop Z (fun _ => X.P) (μ : Measure FieldArray) := by
    simpa only [add_zero] using hGdist.add_of_tendstoInMeasure_const hD
      (fun _ => aemeasurable_const)
  have hUmap := μ.tendsto_map_of_tendsto_of_continuous ν hμ hU
  have heq : (fun k => (ν k).map U) =ᶠ[atTop]
      (fun k => (⟨X.P.map (H k), inferInstance⟩ : ProbabilityMeasure ℝ)) := by
    filter_upwards [hL.2.eventually_ge_atTop (1 : ℝ)] with k hk
    have hkL := zero_lt_one.trans_le hk
    have hkA := (Real.rpow_pos_of_pos hkL _).trans_le (trialScale_envelope X hk).2.1
    apply Subtype.ext
    change (X.P.map (prelimField X (L k) (A k))).map U = X.P.map (H k)
    rw [AEMeasurable.map_map_of_aemeasurable hU.measurable.aemeasurable (aemeasurable_prelimField X
    _ _)]
    let shift : ℝ → ℝ := fun z => z - kin p.dur x y
    have hshift : Measurable shift := measurable_id.sub measurable_const
    have he := congrArg (Measure.map shift) (map_prelimReal_eq_axial X hkL hkA p.u p.v x y)
    rw [AEMeasurable.map_map_of_aemeasurable hshift.aemeasurable (aemeasurable_arr_prelimReal X _ _
    _ _ _),
      AEMeasurable.map_map_of_aemeasurable hshift.aemeasurable ((hG k).add_const _)] at he
    refine he.trans ?_
    congr 1
    funext ω
    change G k ω + eucCorr (L k) (A k) p.u p.v x y - kin p.dur x y =
      G k ω + (eucCorr (L k) (A k) p.u p.v x y - kin p.dur x y)
    ring
  exact congrArg (fun μ' : ProbabilityMeasure ℝ => (μ' : Measure ℝ))
    (tendsto_nhds_unique (hUmap.congr' heq) hHdist.tendsto)

end FPPFluctuations.Arr.ArrLimit
