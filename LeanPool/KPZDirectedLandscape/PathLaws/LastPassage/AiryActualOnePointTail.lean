/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

import Mathlib.MeasureTheory.Order.Group.Lattice
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryActualTopRowMoment
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetLawUniqueness
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumLandscapeLawInterface

/-! # Airy actual one point tail -/

@[expose] public section

open Filter MeasureTheory Set
open PathLaws.BrownianBridgeGibbs
open scoped Topology

namespace PathLaws.DL

/-- The actual padded melon limit has the absolute detrended top-row tail
needed later in DOV `P:uniq-sheet`, from `detrended_clock_top_tails` and
the rectangular projections of `rescaledMelon_actual_ordered_padded_path_limit`.
The exponent is `3/2`; DOV's separate cubic lower bound is not asserted here. -/
theorem airy_actualTopRow_absolute_tail
    (P : ProbabilityMeasure LineEnsemble)
    (hrect : ∀ (k r N : ℕ) (y : Fin k → ℝ), StrictMono y →
      ∀ (rank : Fin k → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
        Tendsto (orderedRectangleLaw y rank hN) atTop
          (𝓝 (P.map (fun f (i : Fin (k * r)) =>
            f (rank (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)
              (y (finProdFinEquiv.symm i).1))))) :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧ ∀ s m : ℝ, 0 < m →
      (P : Measure LineEnsemble).real {L | m < |L 0 s + s ^ 2|} ≤
        (2 * C) * Real.exp (-d * m ^ ((3 : ℝ) / 2)) := by
  obtain ⟨C, d, hC, hd, htails⟩ := detrended_clock_top_tails
  refine ⟨C, d, hC, hd, ?_⟩
  intro s m hm
  let e : LineEnsemble → ℕ → ℝ := fun L i => L i s + s ^ 2
  have he : Continuous e := continuous_pi fun i =>
    ((continuous_eval_const s).comp (continuous_apply i)).add continuous_const
  -- The singleton-time rectangle cancels the deterministic parabola.
  have hread (r N : ℕ) (rank : Fin 1 → Fin r → ℕ)
      (hN : ∀ i j, rank i j < N + 1) :
      Tendsto (orderedRectangleLaw (fun _ : Fin 1 => s) rank hN) atTop
        (𝓝 ((P.map e).map (fun z (b : Fin (1 * r)) =>
          z (rank (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm b).2) - s ^ 2))) := by
    have hy : StrictMono (fun _ : Fin 1 => s) := by
      intro a b hab
      exact (Fin.not_lt_zero a (by omega)).elim
    have hr := hrect 1 r N (fun _ => s) hy rank hN
    have heq : (P.map e).map (fun z (b : Fin (1 * r)) =>
        z (rank (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm b).2) - s ^ 2) =
        P.map (fun f (b : Fin (1 * r)) =>
          f (rank (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm b).2) s) := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
        ProbabilityMeasure.toMeasure_map, Measure.map_map]
      · congr 1
        funext f b
        dsimp [e, Function.comp_def]
        ring
      · exact Measurable.of_eval fun b => (measurable_pi_apply _).sub measurable_const
      · exact he.measurable
    rw [heq]
    exact hr
  have hup := (htails s m (P.map e) (le_of_lt hm) hread).1
  have hlow := (htails s m (P.map e) (le_of_lt hm) hread).2
  have hprob : (P.map e : Measure (ℕ → ℝ)).real {v | m < |v 0|} ≤
      (2 * C) * Real.exp (-d * m ^ (3 / 2 : ℝ)) := by
    have hset : {v : ℕ → ℝ | m < |v 0|} ⊆
        {v | m < v 0} ∪ {v | v 0 ≤ -m} := by
      intro v hv
      change m < |v 0| at hv
      by_cases hx : 0 ≤ v 0
      · rw [abs_of_nonneg hx] at hv
        exact Or.inl hv
      · right
        have hv' : m < -(v 0) := by
          simpa only [abs_of_neg (lt_of_not_ge hx)] using hv
        change v 0 ≤ -m
        linarith only [hv']
    calc
      _ ≤ (P.map e : Measure (ℕ → ℝ)).real
          ({v | m < v 0} ∪ {v | v 0 ≤ -m}) := measureReal_mono hset
      _ ≤ (P.map e : Measure (ℕ → ℝ)).real {v | m < v 0} +
          (P.map e : Measure (ℕ → ℝ)).real {v | v 0 ≤ -m} := measureReal_union_le _ _
      _ ≤ C * Real.exp (-d * m ^ (3 / 2 : ℝ)) +
          C * Real.exp (-d * m ^ (3 / 2 : ℝ)) := add_le_add hup hlow
      _ = _ := by ring
  have hcompare : (P : Measure LineEnsemble).real {L | m < |L 0 s + s ^ 2|} =
      (P.map e : Measure (ℕ → ℝ)).real {v | m < |v 0|} := by
    let A : Set LineEnsemble := {L | m < |L 0 s + s ^ 2|}
    let B : Set (ℕ → ℝ) := {v | m < |v 0|}
    have hB : MeasurableSet B := by
      change MeasurableSet {v : ℕ → ℝ | m < |v 0|}
      exact measurableSet_lt measurable_const
        (continuous_abs.measurable.comp (measurable_pi_apply 0))
    have hpre : e ⁻¹' B = A := by
      ext L
      simp [A, B, e]
    change (P : Measure LineEnsemble).real A =
      ((P.map e : ProbabilityMeasure (ℕ → ℝ)).toMeasure).real B
    simp only [measureReal_def, ProbabilityMeasure.toMeasure_map,
      Measure.map_apply he.measurable hB, hpre]
  rw [hcompare]
  exact hprob

/-- DOV `D:airy-sheet` and `T:TW-airy`: the absolute one-point tail
from `airy_actualTopRow_absolute_tail` transfers to every spatial pair by the zero-row coupling
and diagonal stationarity. This is the later proof input, not the cubic lower tail. -/
theorem airySheet_absolute_tail
    (P : ProbabilityMeasure LineEnsemble)
    (hrect : ∀ (k r N : ℕ) (y : Fin k → ℝ), StrictMono y →
      ∀ (rank : Fin k → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
        Tendsto (orderedRectangleLaw y rank hN) atTop
          (𝓝 (P.map (fun f (i : Fin (k * r)) =>
            f (rank (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)
              (y (finProdFinEquiv.symm i).1)))))
    (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)) (hσ : IsAirySheetLaw P σ) :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧ ∀ x y m : ℝ, 0 < m →
      σ.toMeasure.real {f | m < |f (x,y) + (x-y)^2|} ≤
        (2*C) * Real.exp (-d * m ^ ((3 : ℝ)/2)) := by
  obtain ⟨C, d, hC, hd, ht⟩ := airy_actualTopRow_absolute_tail P hrect
  refine ⟨C, d, hC, hd, ?_⟩
  intro x y m hm
  obtain ⟨hstationary, π, hfst, hsnd, hcouple⟩ := hσ
  let s := y - x
  let A : Set LineEnsemble := {L | m < |L 0 s + s^2|}
  let B : Set C(ℝ × ℝ, ℝ) := {f | m < |f (0,s) + s^2|}
  let D : Set C(ℝ × ℝ, ℝ) := {f | m < |f (x,y) + (x-y)^2|}
  have hA : MeasurableSet A := by
    apply measurableSet_lt measurable_const
    exact (((ContinuousMap.measurable_eval s).comp
      (measurable_pi_apply (X := fun _ : ℕ => C(ℝ, ℝ)) 0)).add measurable_const).abs
  have hB : MeasurableSet B := by
    exact measurableSet_lt measurable_const
      (((ContinuousMap.measurable_eval (0,s)).add measurable_const).abs)
  -- The two coupling projections have identical events almost surely.
  have hcoupleSet : Prod.fst ⁻¹' A =ᵐ[π.toMeasure] Prod.snd ⁻¹' B := by
    filter_upwards [hcouple] with w hw
    simp only [Set.mem_preimage, A, B, mem_ofPred_eq, hw.1 s]
  have hrow : P.toMeasure.real A = σ.toMeasure.real B := by
    have hf := congrArg ProbabilityMeasure.toMeasure hfst
    have hs := congrArg ProbabilityMeasure.toMeasure hsnd
    simp only [ProbabilityMeasure.toMeasure_map] at hf hs
    simp only [measureReal_def, ← hf, ← hs,
      Measure.map_apply measurable_fst hA, Measure.map_apply measurable_snd hB]
    rw [measure_congr hcoupleSet]
  -- Shift the zero-row event by x and simplify the parabolic correction.
  have hshift : σ.toMeasure.real D = σ.toMeasure.real B := by
    have hpre : airySheetDiagonalShift x ⁻¹' B = D := by
      ext f
      simp only [Set.mem_preimage, B, D, mem_ofPred_eq,
        airySheetDiagonalShift, ContinuousMap.coe_mk, zero_add]
      dsimp [s]
      have hxy : y - x + x = y := by ring
      rw [hxy]
      have hsquare : (y - x)^2 = (x-y)^2 := by ring
      rw [hsquare]
    simp only [measureReal_def]
    calc
      (σ.toMeasure D).toReal = ((σ.toMeasure.map (airySheetDiagonalShift x)) B).toReal := by
        rw [Measure.map_apply (measurable_airySheet_diagonalShift x) hB, hpre]
      _ = (σ.toMeasure B).toReal := by rw [hstationary x]
  change σ.toMeasure.real D ≤ _
  rw [hshift, ← hrow]
  exact ht s m hm

/-- DOV `D:directed-landscape`: scaling the zero-pair marginal preserves
the absolute 3/2-exponent estimate from `airySheet_absolute_tail`. -/
theorem airySheet_scaled_zero_absolute_tail
    (P : ProbabilityMeasure LineEnsemble)
    (hrect : ∀ (k r N : ℕ) (y : Fin k → ℝ), StrictMono y →
      ∀ (rank : Fin k → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
        Tendsto (orderedRectangleLaw y rank hN) atTop
          (𝓝 (P.map (fun f (i : Fin (k * r)) =>
            f (rank (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)
              (y (finProdFinEquiv.symm i).1)))))
    (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)) (hσ : IsAirySheetLaw P σ) :
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ (d : ℝ) (hd : 0 < d) (m : ℝ), 0 < m →
      (σ.toMeasure.map (continuumLandscapeScaleSheet d hd)).real
        {f | m * d ^ ((1 : ℝ)/3) < |f (0,0)|} ≤
      (2*C) * Real.exp (-a * m ^ ((3 : ℝ)/2)) := by
  obtain ⟨C, a, hC, ha, ht⟩ := airySheet_absolute_tail P hrect σ hσ
  refine ⟨C, a, hC, ha, ?_⟩
  intro d hd m hm
  have hp : 0 < d ^ ((1 : ℝ)/3) := Real.rpow_pos_of_pos hd _
  have hscale : Measurable (continuumLandscapeScaleSheet d hd) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro p
    change Measurable (fun f : C(ℝ × ℝ, ℝ) =>
      d ^ ((1 : ℝ)/3) * f (p.1 * d ^ (-(2 : ℝ)/3), p.2 * d ^ (-(2 : ℝ)/3)))
    exact measurable_const.mul (ContinuousMap.measurable_eval _)
  let A : Set C(ℝ × ℝ, ℝ) := {f | m * d ^ ((1 : ℝ)/3) < |f (0,0)|}
  let B : Set C(ℝ × ℝ, ℝ) := {f | m < |f (0,0)|}
  have hA : MeasurableSet A := measurableSet_lt measurable_const
    (ContinuousMap.measurable_eval (0,0)).abs
  have hpre : continuumLandscapeScaleSheet d hd ⁻¹' A = B := by
    ext f
    simp only [Set.mem_preimage, A, B, mem_ofPred_eq, continuumLandscapeScaleSheet,
      ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
        zero_mul,
      abs_mul, abs_of_pos hp]
    rw [mul_comm (d ^ ((1 : ℝ)/3))]
    constructor <;> intro h <;> nlinarith
  change (σ.toMeasure.map (continuumLandscapeScaleSheet d hd)).real A ≤ _
  simp only [measureReal_def, Measure.map_apply hscale hA, hpre]
  simpa only [sub_self, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, add_zero,
    measureReal_def, B] using ht 0 0 m hm

end PathLaws.DL
