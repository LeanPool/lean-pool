/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryActualTopRowLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryTopClockTails
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryTopRowFirstMoment
public import LeanPool.KPZDirectedLandscape.PathLaws.BrownianBridgeGibbs.LineEnsembleExterior

/-! # Airy actual top row moment -/

@[expose] public section

open Filter MeasureTheory Set
open PathLaws.BrownianBridgeGibbs
open scoped Topology

namespace PathLaws.DL

/-- The actual padded melon limit has an integrable absolute top-row value at
time zero, an implicit input to the Birkhoff argument in DOV `P:uniq-sheet`
(lines 1990–1993). The time-zero readout transfers `detrended_clock_top_tails`
to the detrended curve law for the layer-cake argument. Stationarity and
ergodicity on the same law are separate inputs to Birkhoff. -/
theorem airy_actualTopRow_time_zero_abs_integrable
    (Q : ℕ → ProbabilityMeasure LineEnsemble)
    (hpad : ∀ n, (Q n : Measure LineEnsemble) =
      (rescaledBrownianMelonLaw (⟨n + 1, Nat.succ_pos n⟩ : ℕ+)).toMeasure.map
        (fun f i => if h : i < n + 1 then f ⟨i, h⟩ else 0))
    (P : ProbabilityMeasure LineEnsemble) (hQ : Tendsto Q atTop (𝓝 P)) :
    let μ : Measure C(ℝ, ℝ) := (P.map airySheetActualTopRow).toMeasure
    Integrable (fun f : C(ℝ, ℝ) => |f 0|) μ := by
  intro μ
  have hμ : IsProbabilityMeasure μ := inferInstanceAs
    (IsProbabilityMeasure (P.map airySheetActualTopRow).toMeasure)
  let _ : IsProbabilityMeasure μ := hμ
  obtain ⟨C, d, hC, hd, htails⟩ := detrended_clock_top_tails
  let e : LineEnsemble → ℕ → ℝ := fun L i => L i 0
  have he : Continuous e := continuous_pi fun i =>
    (continuous_eval_const 0).comp (continuous_apply i)
  have hclock (n : ℕ) : (Q n).map e = detrendedPaddedClockLaw 0 n := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, hpad, Measure.map_map]
    · change Measure.map _ _ = Measure.map _ _
      congr 1
      funext f i
      simp only [Function.comp_def, e]
      split <;> simp_all
    · exact he.measurable
    · exact Measurable.of_eval fun i => by split <;> fun_prop
  have hclockLimit : Tendsto (fun n => detrendedPaddedClockLaw 0 n) atTop
      (𝓝 (P.map e)) := by
    simpa only [← hclock, Function.comp_def] using
      ((ProbabilityMeasure.continuous_map he).continuousAt.tendsto.comp hQ)
  have hread (r N : ℕ) (rank : Fin 1 → Fin r → ℕ)
      (hN : ∀ i j, rank i j < N + 1) :=
    detrended_clock_subseq_readout 0 (P.map e) id strictMono_id hclockLimit rank hN
  have htails' : ∀ t : ℝ, 1 ≤ t →
      μ.real {f | t < |f 0|} ≤ (2 * C) * Real.exp (-d * t ^ ((3 : ℝ) / 2)) := by
    intro t ht
    have hup := (htails 0 t (P.map e) (by positivity) hread).1
    have hlow := (htails 0 t (P.map e) (by positivity) hread).2
    have hup' : (P.map e : Measure (ℕ → ℝ)).real {v | t < v 0} ≤
        C * Real.exp (-d * t ^ (3 / 2 : ℝ)) := hup
    have hlow' : (P.map e : Measure (ℕ → ℝ)).real {v | v 0 ≤ -t} ≤
        C * Real.exp (-d * t ^ (3 / 2 : ℝ)) := hlow
    have hprob : (P.map e : Measure (ℕ → ℝ)).real {v | t < |v 0|} ≤
        (2 * C) * Real.exp (-d * t ^ (3 / 2 : ℝ)) := by
      have hset : {v : ℕ → ℝ | t < |v 0|} ⊆
          {v | t < v 0} ∪ {v | v 0 ≤ -t} := by
        intro v hv
        change t < |v 0| at hv
        by_cases hx : 0 ≤ v 0
        · rw [abs_of_nonneg hx] at hv
          exact Or.inl hv
        · right
          have hv' : t < -(v 0) := by
            simpa only [abs_of_neg (lt_of_not_ge hx)] using hv
          have hv'' : v 0 < -t := by linarith [hv']
          exact le_of_lt hv''
      calc
        _ ≤ (P.map e : Measure (ℕ → ℝ)).real
            ({v | t < v 0} ∪ {v | v 0 ≤ -t}) := measureReal_mono hset
        _ ≤ _ := by
          calc
            _ ≤ (P.map e : Measure (ℕ → ℝ)).real {v | t < v 0} +
                (P.map e : Measure (ℕ → ℝ)).real {v | v 0 ≤ -t} := by
              exact measureReal_union_le _ _
            _ ≤ C * Real.exp (-d * t ^ (3 / 2 : ℝ)) +
                C * Real.exp (-d * t ^ (3 / 2 : ℝ)) := add_le_add hup' hlow'
            _ = (2 * C) * Real.exp (-d * t ^ (3 / 2 : ℝ)) := by ring
    have hcompare : μ.real {f | t < |f 0|} =
        (P.map e : Measure (ℕ → ℝ)).real {v | t < |v 0|} := by
      let A : Set C(ℝ, ℝ) := {f | t < |f 0|}
      let B : Set (ℕ → ℝ) := {v | t < |v 0|}
      have hA : MeasurableSet A := by
        change MeasurableSet {f : C(ℝ, ℝ) | t < |f 0|}
        exact measurableSet_lt measurable_const
          (continuous_abs.measurable.comp (ContinuousMap.measurable_eval 0))
      have hB : MeasurableSet B := by
        change MeasurableSet {v : ℕ → ℝ | t < |v 0|}
        exact measurableSet_lt measurable_const
          (continuous_abs.measurable.comp (measurable_pi_apply 0))
      have hpre : airySheetActualTopRow ⁻¹' A = e ⁻¹' B := by
        ext L
        simp [A, B, e, airySheetActualTopRow]
      change ((P.map airySheetActualTopRow : ProbabilityMeasure C(ℝ, ℝ)).toMeasure A).toReal =
        ((P.map e : ProbabilityMeasure (ℕ → ℝ)).toMeasure B).toReal
      rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply measurable_airySheet_actualTopRow hA,
        ProbabilityMeasure.toMeasure_map, Measure.map_apply he.measurable hB, hpre]
    rw [hcompare]
    exact hprob
  have hlintegrable : Integrable (fun f : C(ℝ, ℝ) => f 0) μ :=
    continuousCurve_time_zero_integrable_of_abs_tail μ (by positivity : 0 < 2 * C) hd htails'
  exact hlintegrable.abs

end PathLaws.DL
