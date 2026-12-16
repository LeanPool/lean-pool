/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Curvature.Approach.Rate.Saving
public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Walks
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.WalksAPI
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Stationarity and the bounded cover of short-span segments in the wider band. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BigOperators

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph CurvatureVariance.Infra.FPP
open CurvatureVariance.Infra.Percolation (latticeShift)

private theorem rate_layer_shift {L : ℕ} (hL : 1 ≤ L) (k y : ℤ)
    (d : (latticeGraph 1).Dart) :
    let d' := (latticeShift (cutSite L k y)).toHom.mapDart d
    layerOf L ⟨d'.edge, d'.edge_mem⟩ = layerOf L ⟨d.edge, d.edge_mem⟩ + k ∧
      (IsJoiningVertical L ⟨d'.edge, d'.edge_mem⟩ ↔ IsJoiningVertical L ⟨d.edge, d.edge_mem⟩) := by
  have hn : (L : ℤ) ≠ 0 := by omega
  have hm : min (d.fst.1 + k * L) (d.snd.1 + k * L) = min d.fst.1 d.snd.1 + k * L := by
    omega
  change min (d.fst.1 + k * L) (d.snd.1 + k * L) / (L : ℤ) =
      min d.fst.1 d.snd.1 / (L : ℤ) + k ∧
    ((d.fst.1 + k * L = d.snd.1 + k * L ∧ (L : ℤ) ∣ min (d.fst.1 + k * L) (d.snd.1 + k * L)) ↔
      (d.fst.1 = d.snd.1 ∧ (L : ℤ) ∣ min d.fst.1 d.snd.1))
  have hdvd : (L : ℤ) ∣ k * L := dvd_mul_left _ _
  constructor
  · rw [hm, Int.add_mul_ediv_right _ _ hn]
  · rw [hm, dvd_add_left hdvd, add_right_cancel_iff]

private theorem rate_layered_shift {L : ℕ} (hL : 1 ≤ L) (i j k y : ℤ)
    {u v : Vertex 1} (p : (latticeGraph 1).Walk u v) :
    IsLayeredWalk L (i + k) (j + k) (p.map (latticeShift (cutSite L k y)).toHom) ↔
      IsLayeredWalk L i j p := by
  simp only [IsLayeredWalk, Walk.darts_map, List.forall_mem_map, List.pairwise_map,
    (rate_layer_shift hL k y _).1, (rate_layer_shift hL k y _).2,
    add_le_add_iff_right, add_lt_add_iff_right]

private theorem rate_band_shift (μ : PtNorm 1) (t : ℝ) (L ρ b : ℕ)
    (κ y : ℤ) (c : ℝ) (v : Vertex 1) :
    latticeShift (cutSite L κ y) v ∈ bandRegion μ t L ρ b κ y c ↔
      v ∈ bandRegion μ t L ρ b 0 0 c := by
  change (_ ∧ _ ∧ |lineOffset t 0 ((v + cutSite L κ y) - cutSite L κ y)| ≤ _) ↔ _
  rw [add_sub_cancel_right]
  have hzero : cutSite L 0 0 = 0 := by
    apply Prod.ext
    · exact zero_mul _
    · rfl
  simp only [bandRegion, mem_ofPred_eq, hzero, sub_zero, zero_mul, zero_add, add_mul]
  change (κ * L ≤ v.1 + κ * L ∧ v.1 + κ * L ≤ κ * L + (b : ℤ) * L ∧ _) ↔ _
  constructor
  · rintro ⟨ha, hb, ho⟩
    exact ⟨by omega, by omega, ho⟩
  · rintro ⟨ha, hb, ho⟩
    exact ⟨by omega, by omega, ho⟩

private theorem rate_reducedCost_shift (μ : PtNorm 1) (t d : ℝ) (a : Vertex 1) (ω : Config 1)
    {u v : Vertex 1} (p : (latticeGraph 1).Walk u v) :
    reducedCost μ t d ω (p.map (latticeShift a).toHom) = reducedCost μ t d (translate a ω) p := by
  unfold reducedCost
  rw [walkCost_map_latticeShift]
  change _ - tangentLine μ t d ((v + a) - (u + a)) = _
  rw [add_sub_add_right_eq_sub]

/-- The probability of a band saving is independent of the integer base point. -/
theorem measure_segmentSavingEvent_band_translate {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} (hP : IsIIDWeights P F) (μ : PtNorm 1) (t : ℝ) {L : ℕ}
    (hL : 1 ≤ L) (ρ b : ℕ) (κ y : ℤ) (c h : ℝ) :
    P (segmentSavingEvent μ t L κ (κ + b) (bandRegion μ t L ρ b κ y c) h) =
      P (segmentSavingEvent μ t L 0 b (bandRegion μ t L ρ b 0 0 c) h) := by
  let a := cutSite L κ y
  let A := segmentSavingEvent μ t L 0 b (bandRegion μ t L ρ b 0 0 c) h
  have hm {u v : Vertex 1} (p : (latticeGraph 1).Walk u v) :
      IsSegmentIn L κ (κ + b) (bandRegion μ t L ρ b κ y c) (p.map (latticeShift a).toHom) ↔
        IsSegmentIn L 0 b (bandRegion μ t L ρ b 0 0 c) p := by
    simp only [IsSegmentIn, Walk.support_map, List.forall_mem_map, a]
    have hshift := rate_layered_shift hL 0 b κ y p
    rw [zero_add, add_comm (b : ℤ) κ] at hshift
    exact and_congr hshift (forall_congr' fun z => forall_congr' fun _ =>
      rate_band_shift μ t L ρ b κ y c z)
  have he : segmentSavingEvent μ t L κ (κ + b) (bandRegion μ t L ρ b κ y c) h =
      translate a ⁻¹' A := by
    ext ω
    constructor
    · rintro ⟨u, v, p, hp, hc⟩
      obtain ⟨u, rfl⟩ := (latticeShift a).surjective u
      obtain ⟨v, rfl⟩ := (latticeShift a).surjective v
      obtain ⟨q, rfl⟩ := (walkShiftEquiv a u v).surjective p
      exact ⟨u, v, q, (hm q).mp hp, (rate_reducedCost_shift μ t _ a ω q) ▸ hc⟩
    · rintro ⟨u, v, p, hp, hc⟩
      exact ⟨_, _, p.map (latticeShift a).toHom, (hm p).mpr hp,
        (rate_reducedCost_shift μ t _ a ω p).symm ▸ hc⟩
  rw [he]
  exact (IsIIDWeights.measurePreserving_translate hP a).measure_preimage
    (measurableSet_segmentSavingEvent ..).nullMeasurableSet

private theorem rate_offset_change_height (t : ℝ) (L : ℕ) (κ y d : ℤ) (v : Vertex 1) :
    lineOffset t 0 (v - cutSite L κ (y + d)) =
      lineOffset t 0 (v - cutSite L κ y) - d := by
  change (↑(v.2 0 - (y + d)) : ℝ) - 0 - t * ↑(v.1 - κ * L) =
    (↑(v.2 0 - y) : ℝ) - 0 - t * ↑(v.1 - κ * L) - d
  push_cast
  ring

/-- A segment of span at most half the band width lies in one of 25 deterministically
spaced translates of the narrow band. -/
theorem segmentIn_narrow_band_of_short_span {μ : PtNorm 1} {t : ℝ} {L ρ b : ℕ} {κ y : ℤ}
    (hW : 4 ≤ scaleW μ ((ρ : ℝ) * L) t) {u v : Vertex 1} {p : (latticeGraph 1).Walk u v}
    (hp : IsSegmentIn L κ (κ + b) (bandRegion μ t L ρ b κ y 3) p)
    (hs : transverseSpan t p ≤ scaleW μ ((ρ : ℝ) * L) t / 2) :
    ∃ k : Fin 25, IsSegmentIn L κ (κ + b)
      (bandRegion μ t L ρ b κ
        (y + ((k : ℕ) - (12 : ℤ)) * ⌊scaleW μ ((ρ : ℝ) * L) t / 2⌋) 1) p := by
  let W := scaleW μ ((ρ : ℝ) * L) t
  let d : ℤ := ⌊W / 2⌋
  let x := lineOffset t 0 (u - cutSite L κ y)
  have hx : |x| ≤ 3 * W := (hp.2 u p.start_mem_support).2.2
  have hdu : (d : ℝ) ≤ W / 2 := Int.floor_le _
  have hdl : W / 4 ≤ (d : ℝ) := by
    have h := Int.lt_floor_add_one (W / 2)
    linarith only [h, show 4 ≤ W from hW]
  have hd : 0 < (d : ℝ) := by linarith only [hdl, show 4 ≤ W from hW]
  let m : ℤ := ⌊x / d⌋
  have hm : (m : ℝ) ≤ x / d := Int.floor_le _
  have hm' : x / d < (m : ℝ) + 1 := Int.lt_floor_add_one _
  have hlo : -12 ≤ m := Int.le_floor.mpr ((le_div_iff₀ hd).mpr (by
    norm_num
    linarith only [hdl, (abs_le.mp hx).1]))
  have hhi : m ≤ 12 := (Int.floor_le_floor ((div_le_iff₀ hd).mpr (show x ≤ (12 : ℤ) * (d : ℝ) by
    norm_num
    linarith only [hdl, (abs_le.mp hx).2]))).trans (by norm_num)
  let k : Fin 25 := ⟨(m + 12).toNat, by omega⟩
  have hk : ((k : ℕ) : ℤ) - 12 = m := by
    change ((m + 12).toNat : ℤ) - 12 = m
    omega
  have herr : |x - ((m * d : ℤ) : ℝ)| ≤ W / 2 := by
    rw [Int.cast_mul, abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀ hd).mp hm))]
    have h := (div_lt_iff₀ hd).mp hm'
    rw [add_mul, one_mul] at h
    linarith only [h, hdu]
  refine ⟨k, hp.1, fun z hz => ?_⟩
  obtain ⟨hleft, hright, _⟩ := hp.2 z hz
  refine ⟨hleft, hright, ?_⟩
  rw [hk, rate_offset_change_height, one_mul]
  have hdiff : |lineOffset t 0 (z - cutSite L κ y) - x| ≤ W / 2 := by
    change |lineOffset t 0 (z - cutSite L κ y) - lineOffset t 0 (u - cutSite L κ y)| ≤ _
    rw [lineOffset_sub, sub_sub_sub_cancel_right, ← lineOffset_sub]
    exact (le_transverseSpan t p hz p.start_mem_support).trans hs
  calc |lineOffset t 0 (z - cutSite L κ y) - ((m * d : ℤ) : ℝ)|
    _ ≤ |lineOffset t 0 (z - cutSite L κ y) - x| + |x - ((m * d : ℤ) : ℝ)| := abs_sub_le _ _ _
    _ ≤ W := by linarith only [hdiff, herr]

end FPPCurvature
