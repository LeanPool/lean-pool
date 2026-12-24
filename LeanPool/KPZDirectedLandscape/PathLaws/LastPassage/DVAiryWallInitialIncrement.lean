/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryPhysicalWallComparison
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVConditionedCellModulus

/-! # DV airy wall initial increment -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws.DL
open PathLaws.BrownianBridgeGibbs

/-- The strict no-wall physical law is the scaled, reversed ordered bridge law.
The clock cancellation here is a Lean transport step composing
`map_unit_topBlock_order_only_to_physical` with
`map_orderedBrownianBridgeKernel_unitClock`; the paper's translated coalesced
melon comparison is represented below through the accepted initial case of
DV Lemma 3.2. -/
theorem physical_noWall_ordered_map {n : ℕ} (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (x y : Fin (n + 1) → ℝ) (hy : StrictAnti y) :
    let x' := fun i => x i.rev / Real.sqrt 2
    let y' := fun i => y i.rev / Real.sqrt 2
    let hy' : StrictMono y' := fun i j hij =>
      div_lt_div_of_pos_right (hy (Fin.rev_lt_rev.mpr hij)) (Real.sqrt_pos.2 (by norm_num))
    (orderedBrownianBridgeKernel T hT x' ⟨y', hy'⟩).map
      (fun Z i => Real.sqrt 2 • Z i.rev) =
    ProbabilityTheory.cond (Measure.pi fun i =>
      (brownianBridgeLaw hT (x i) (y i) (scaledPathLaw 2 standardWienerPathLaw) :
        Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)))
      {z | ∀ t, StrictAnti (fun i => z i t)} := by
  intro x' y' hy'
  let R := fun (Z : Fin (n + 1) → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) i =>
    bridgeTimeChange hT (Z i)
  let S := fun (Z : Fin (n + 1) → C(Set.Icc (0 : ℝ) 1, ℝ)) (i : Fin (n + 1)) =>
    Real.sqrt 2 • (Z i.rev).comp (topBlockInverseClock hT)
  have hR : Measurable R := Measurable.of_eval fun i =>
    (continuous_bridgeTimeChange hT).measurable.comp (measurable_pi_apply i)
  have hS : Measurable S := Measurable.of_eval fun i =>
    (((ContinuousMap.continuous_precomp (topBlockInverseClock hT)).const_smul
      (Real.sqrt 2)).measurable).comp (measurable_pi_apply i.rev)
  -- Compose the accepted unit-clock law with the physical restoration map.
  have hm := map_unit_topBlock_order_only_to_physical hT x y
  simp only [sub_zero] at hm
  rw [← map_orderedBrownianBridgeKernel_unitClock T hT x' y' hy',
    Measure.map_map hS hR] at hm
  convert hm using 1
  congr 1
  funext Z
  funext i
  ext t
  simp only [Function.comp_apply, S, R, bridgeTimeChange, ContinuousMap.comp_apply,
    ContinuousMap.smul_apply, smul_eq_mul, bridgeUnitTime_topBlockInverseClock]

/-- Lean's strict no-wall intermediate for DV Lemma 6.1's translated coalesced
melon comparison. Its initial-pin estimate is transported from the accepted
`dv_conditioned_initial_increment_tail` (DV Lemma 3.2) by clock, row-reversal,
and variance-two height restoration. -/
theorem physical_noWall_initial_lower_tail {n : ℕ} (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (x y : Fin (n + 1) → ℝ) (hx : StrictAnti x) (hy : StrictAnti y)
    (t : Set.Icc (0 : ℝ) (T : ℝ)) (α : ℝ) (hα : 0 ≤ α) :
    (ProbabilityTheory.cond (Measure.pi fun i =>
      (brownianBridgeLaw hT (x i) (y i) (scaledPathLaw 2 standardWienerPathLaw) :
        Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)))
      {z | ∀ t, StrictAnti (fun i => z i t)})
      {z | α * Real.sqrt t < x (Fin.last n) +
        (y (Fin.last n) - x (Fin.last n)) * (t : ℝ) / T - z (Fin.last n) t} ≤
    ENNReal.ofReal (2 * Real.exp (2 * (n + 1 : ℝ) - α ^ 2 / 32)) := by
  let x' := fun i : Fin (n + 1) => x i.rev / Real.sqrt 2
  let y' := fun i : Fin (n + 1) => y i.rev / Real.sqrt 2
  have hc : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hc2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hx' : StrictMono x' := fun i j hij =>
    div_lt_div_of_pos_right (hx (Fin.rev_lt_rev.mpr hij)) hc
  have hy' : StrictMono y' := fun i j hij =>
    div_lt_div_of_pos_right (hy (Fin.rev_lt_rev.mpr hij)) hc
  let F := fun (Z : Fin (n + 1) → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) (i : Fin (n + 1)) =>
    Real.sqrt 2 • Z i.rev
  have hF : Measurable F := Measurable.of_eval fun i =>
    ((continuous_id.const_smul (Real.sqrt 2)).measurable).comp (measurable_pi_apply i.rev)
  let D : Set (Fin (n + 1) → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) :=
    {z | α * Real.sqrt t < x (Fin.last n) +
      (y (Fin.last n) - x (Fin.last n)) * (t : ℝ) / T - z (Fin.last n) t}
  have hD : MeasurableSet D := (isOpen_lt continuous_const
    (continuous_const.sub ((continuous_eval_const t).comp (continuous_apply (Fin.last
      n))))).measurableSet
  -- Pull the physical event back through the exact scaled reversal.
  rw [← physical_noWall_ordered_map T hT x y hy, Measure.map_apply hF hD]
  have ht := dv_conditioned_initial_increment_tail T hT x' y' hx' hy'
    (Fin.last n).rev t false (α / Real.sqrt 2) (div_nonneg hα hc.le)
  dsimp only at ht
  have hset : F ⁻¹' D = {Z | (α / Real.sqrt 2) * Real.sqrt t <
      (-1 : ℝ) * (Z (Fin.last n).rev t - x' (Fin.last n).rev -
        (y' (Fin.last n).rev - x' (Fin.last n).rev) * (t : ℝ) / T)} := by
    ext Z
    simp only [mem_preimage, D, mem_ofPred_eq, F, ContinuousMap.smul_apply, smul_eq_mul,
      x', y', Fin.rev_rev]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hc]
    have he : (-1 : ℝ) * (Z (Fin.last n).rev t - x (Fin.last n) / Real.sqrt 2 -
        (y (Fin.last n) / Real.sqrt 2 - x (Fin.last n) / Real.sqrt 2) * (t : ℝ) / T) *
        Real.sqrt 2 = x (Fin.last n) + (y (Fin.last n) - x (Fin.last n)) * (t : ℝ) / T -
        Real.sqrt 2 * Z (Fin.last n).rev t := by
      field_simp [hc.ne']
      ring
    rw [he]
  rw [hset]
  -- The variance-two scale changes the exponent denominator from 16 to 32.
  have ha2 : (α / Real.sqrt 2) ^ 2 / 16 = α ^ 2 / 32 := by
    rw [div_pow, hc2]
    ring
  simpa only [Bool.false_eq_true, ite_false, ha2] using ht

/-- The fixed-fiber downward excursion bound in DV Lemma 6.1. The ordered
coupling compares the wall-conditioned block with the strict no-wall
intermediate; its translated coalesced-melon tail is then supplied by the
initial-pin case of `dv_conditioned_initial_increment_tail` (DV Lemma 3.2). -/
theorem physical_wall_initial_lower_tail {n : ℕ} (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (wall : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))
    (x y : Fin (n + 1) → ℝ) (hx : StrictAnti x) (hy : StrictAnti y)
    (hxw : ∀ i, wall ⟨0, ⟨le_rfl, hT.le⟩⟩ < x i)
    (hyw : ∀ i, wall ⟨T, ⟨hT.le, le_rfl⟩⟩ < y i)
    (t : Set.Icc (0 : ℝ) (T : ℝ)) (α : ℝ) (hα : 0 ≤ α) :
    (ProbabilityTheory.cond (Measure.pi fun i =>
      (brownianBridgeLaw hT (x i) (y i) (scaledPathLaw 2 standardWienerPathLaw) :
        Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)))
      {z | (∀ i t, wall t < z i t) ∧ ∀ t, StrictAnti (fun i => z i t)})
      {z | α * Real.sqrt t < x (Fin.last n) +
        (y (Fin.last n) - x (Fin.last n)) * (t : ℝ) / T - z (Fin.last n) t} ≤
    ENNReal.ofReal (2 * Real.exp (2 * (n + 1 : ℝ) - α ^ 2 / 32)) := by
  obtain ⟨Q, h1, h2, ho⟩ := physical_wall_ordered_coupling hT wall x y x y
    hx hy hx hy hxw hyw (fun _ => le_rfl) (fun _ => le_rfl)
  let ρ : Measure ((Fin (n+1) → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) ×
      (Fin (n+1) → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))) := Q
  have hc := PathLaws.AvoidingWalk.isClosed_interpolated_order (n + 1) (T : ℝ)
  have hord : ∀ᵐ z ∂ρ, ∀ i t, z.1 i t ≤ z.2 i t := by
    apply (ae_iff_measure_eq hc.measurableSet.nullMeasurableSet).2
    simpa only [measure_univ] using ho
  let D : Set (Fin (n+1) → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) :=
    {z | α * Real.sqrt t < x (Fin.last n) +
      (y (Fin.last n) - x (Fin.last n)) * (t : ℝ) / T - z (Fin.last n) t}
  have hD : MeasurableSet D := (isOpen_lt continuous_const
    (continuous_const.sub ((continuous_eval_const t).comp (continuous_apply (Fin.last
      n))))).measurableSet
  change ρ.map Prod.fst = _ at h1
  change ρ.map Prod.snd = _ at h2
  -- On the coupling's order event, a downward excursion of the wall path
  -- implies the same excursion of the lower no-wall path at the same pins.
  have hcomp : (ρ.map Prod.snd) D ≤ (ρ.map Prod.fst) D := by
    rw [Measure.map_apply measurable_snd hD, Measure.map_apply measurable_fst hD]
    apply measure_mono_ae
    filter_upwards [hord] with z hz h
    change α * Real.sqrt t < _ - z.2 (Fin.last n) t at h
    change α * Real.sqrt t < _ - z.1 (Fin.last n) t
    exact h.trans_le (sub_le_sub_left (hz (Fin.last n) t) _)
  rw [h1, h2] at hcomp
  exact hcomp.trans (physical_noWall_initial_lower_tail T hT x y hx hy t α hα)

end PathLaws.DL
