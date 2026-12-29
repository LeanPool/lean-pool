/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryActualClockCountLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryActualRayFactorialMoments
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHActualAiryPathLimit
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryRankRigidity
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryIntervalJammedExponential

/-! # DV airy same law clock readout -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace PathLaws.DL
open PathLaws.BrownianBridgeGibbs

/-- A singleton clock is strictly monotone vacuously, so the rectangular
readout of an actual padded path limit is the singleton clock readout of its
evaluation law. The exact readout is used to identify the unique clock law
and to supply the readout hypotheses for `detrended_clock_rank_tail` and
`actual_airy_interval_jammed_tail`. Source:
`rescaledMelon_actual_ordered_padded_path_limit`. -/
theorem actual_padded_singleton_clock_readout
    (P : ProbabilityMeasure LineEnsemble)
    (hrect : ∀ (k r N : ℕ) (y : Fin k → ℝ), StrictMono y →
      ∀ (rank : Fin k → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
        Tendsto (orderedRectangleLaw y rank hN) atTop
          (𝓝 (P.map (fun f (i : Fin (k * r)) =>
            f (rank (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)
              (y (finProdFinEquiv.symm i).1)))))
    (s : ℝ) :
    let R : ProbabilityMeasure (ℕ → ℝ) :=
      P.map (fun L j => L j s + s ^ 2)
    ∀ (r N : ℕ) (rank : Fin 1 → Fin r → ℕ)
      (hN : ∀ i j, rank i j < N + 1),
      Tendsto (orderedRectangleLaw (fun _ : Fin 1 => s) rank hN) atTop
        (𝓝 (R.map (fun z (a : Fin (1 * r)) =>
          z (rank (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2) - s ^ 2))) := by
  dsimp only
  intro r N rank hN
  let e : LineEnsemble → ℕ → ℝ := fun L j => L j s + s ^ 2
  have he : Continuous e := continuous_pi fun j =>
    ((continuous_eval_const s).comp (continuous_apply j)).add continuous_const
  have hy : StrictMono (fun _ : Fin 1 => s) := by
    intro a b hab
    exact (Fin.not_lt_zero a (by omega)).elim
  have h := hrect 1 r N (fun _ => s) hy rank hN
  have heq : (P.map e).map (fun z (a : Fin (1 * r)) =>
      z (rank (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2) - s ^ 2) =
      P.map (fun f (a : Fin (1 * r)) =>
        f (rank (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2) s) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      ProbabilityMeasure.toMeasure_map, Measure.map_map]
    · congr 1
      funext f a
      dsimp [e, Function.comp_def]
      ring
    · exact Measurable.of_eval fun a => (measurable_pi_apply _).sub measurable_const
    · exact he.measurable
  rw [heq]
  exact h

/-- The actual padded path limit and the characterized singleton clock law
have the same detrended evaluation measure. This is the adapter used to pass
the accepted rank and interval tail estimates to the actual path limit.
Sources: `existsUnique_detrended_ordered_clock_law` and
`detrended_clock_readout_unique`. -/
theorem actual_padded_clock_law_eq_characterized
    (P : ProbabilityMeasure LineEnsemble)
    (hrect : ∀ (k r N : ℕ) (y : Fin k → ℝ), StrictMono y →
      ∀ (rank : Fin k → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
        Tendsto (orderedRectangleLaw y rank hN) atTop
          (𝓝 (P.map (fun f (i : Fin (k * r)) =>
            f (rank (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)
              (y (finProdFinEquiv.symm i).1)))))
    (s : ℝ) :
    ∃ Q : ProbabilityMeasure (ℕ → ℝ),
      (∀ᵐ v ∂(Q : Measure (ℕ → ℝ)), StrictAnti v ∧ Tendsto v atTop atBot) ∧
      (∀ (r N : ℕ) (rank : Fin 1 → Fin r → ℕ)
        (hN : ∀ i j, rank i j < N + 1),
        Tendsto (orderedRectangleLaw (fun _ : Fin 1 => s) rank hN) atTop
          (𝓝 (Q.map (fun z (a : Fin (1 * r)) =>
            z (rank (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2) - s ^ 2)))) ∧
      Q = P.map (fun L j => L j s + s ^ 2) := by
  let R : ProbabilityMeasure (ℕ → ℝ) := P.map (fun L j => L j s + s ^ 2)
  obtain ⟨Q, hQ, _hUnique⟩ := existsUnique_detrended_ordered_clock_law s
  have hR := actual_padded_singleton_clock_readout P hrect s
  have hQR : Q = R := detrended_clock_readout_unique s Q R hQ.2 hR
  exact ⟨Q, hQ.1, ⟨hQ.2, hQR⟩⟩

/-- The interval witness is obtained by lifting the one-clock interval law
through the constant-path map. Its finite evaluation law is the actual
detrended padded path readout by uniqueness of the characterized clock law.
Source: the accepted one-clock interval law
`exists_detrended_ordered_clock_interval_configuration`. -/
theorem exists_actual_padded_interval_configuration
    (P : ProbabilityMeasure LineEnsemble)
    (hrect : ∀ (k r N : ℕ) (y : Fin k → ℝ), StrictMono y →
      ∀ (rank : Fin k → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
        Tendsto (orderedRectangleLaw y rank hN) atTop
          (𝓝 (P.map (fun f (i : Fin (k * r)) =>
            f (rank (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)
              (y (finProdFinEquiv.symm i).1)))))
    (s a b : ℝ) (hab : a ≤ b) :
    ∃ μ : Measure (PathLaws.LastPassage.AiryIntervalSource s),
      μ.map (fun L j => L.val j s) =
        (P.map (fun L j => L j s + s ^ 2) : Measure (ℕ → ℝ)) ∧
      HasDeterminantalFactorialCorrelation
        (μ.map (PathLaws.LastPassage.intervalConfiguration s a b hab))
        (physicalAirySpectralKernel 0) := by
  obtain ⟨R, hRgood, hRread, hRP⟩ :=
    actual_padded_clock_law_eq_characterized P hrect s
  obtain ⟨Q, μ, _hQgood, hQread, hμ, hcorr⟩ :=
    exists_detrended_ordered_clock_interval_configuration s a b hab
  have hQR : Q = R := detrended_clock_readout_unique s Q R hQread hRread
  refine ⟨μ, ?_, ?_⟩
  · rw [hμ, hQR, hRP]
  · exact hcorr

/-- The full centered path law is restricted to the interval-source subtype
using the conull clock support of the unique detrended law. This subtype
restriction is a Lean adapter; the clock support follows from
`existsUnique_detrended_ordered_clock_law` and
`detrended_clock_readout_unique`. The restricted law supplies the input for
the downstream jammed-point application of Dauvergne–Virág, Proposition 5.4. -/
theorem exists_actual_centered_path_interval_source
    (P : ProbabilityMeasure LineEnsemble)
    (hrect : ∀ (k r N : ℕ) (y : Fin k → ℝ), StrictMono y →
      ∀ (rank : Fin k → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
        Tendsto (orderedRectangleLaw y rank hN) atTop
          (𝓝 (P.map (fun f (i : Fin (k * r)) =>
            f (rank (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)
              (y (finProdFinEquiv.symm i).1)))))
    (s : ℝ) :
    ∃ μ : Measure (PathLaws.LastPassage.AiryIntervalSource s),
      μ.map (fun L j => L.val j s) =
        ((P.map (fun L j => L j s + s ^ 2) : ProbabilityMeasure (ℕ → ℝ)) : Measure (ℕ → ℝ)) ∧
      μ.map Subtype.val = (P : Measure LineEnsemble).map
        (fun L j => L j + ContinuousMap.const ℝ (s ^ 2)) ∧ IsProbabilityMeasure μ := by
  classical
  let C : LineEnsemble → LineEnsemble := fun L j =>
    L j + ContinuousMap.const ℝ (s ^ 2)
  have hC : Measurable C := Measurable.of_eval fun j =>
    (measurable_pi_apply j).add measurable_const
  let W : Measure LineEnsemble := (P : Measure LineEnsemble).map C
  let e : LineEnsemble → ℕ → ℝ := fun f j => f j s
  have he : Measurable e := Measurable.of_eval fun j =>
    (ContinuousMap.measurable_eval s).comp (measurable_pi_apply j)
  let G : Set (ℕ → ℝ) := {v | StrictAnti v ∧ Tendsto v atTop atBot}
  have hG : MeasurableSet G := by
    have hanti : MeasurableSet {v : ℕ → ℝ | StrictAnti v} := by
      simp only [StrictAnti, Set.ofPred_forall, imp_iff_not_or, Set.ofPred_or]
      refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
        MeasurableSet.union ?_ (measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i))
      by_cases h : i < j <;> simp [h]
    have hbot : MeasurableSet {v : ℕ → ℝ | Tendsto v atTop atBot} := by
      have hevent (v : ℕ → ℝ) : Tendsto v atTop atBot ↔
          ∀ k : ℕ, ∃ N : ℕ, ∀ j : ℕ, N ≤ j → v j ≤ -(k : ℝ) := by
        rw [tendsto_atTop_atBot]
        refine ⟨fun h k => h _, fun h x => ?_⟩
        obtain ⟨k, hk⟩ := exists_nat_gt (-x)
        obtain ⟨N, hN⟩ := h k
        exact ⟨N, fun j hj => (hN j hj).trans (by linarith)⟩
      simp only [hevent, Set.ofPred_forall, Set.ofPred_exists, imp_iff_not_or, Set.ofPred_or]
      refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun N =>
        MeasurableSet.iInter fun j => MeasurableSet.union ?_
          (measurableSet_le (measurable_pi_apply j) measurable_const)
      by_cases h : N ≤ j <;> simp [h]
    exact hanti.inter hbot
  let B : Set LineEnsemble := e ⁻¹' G
  have hB : MeasurableSet B := hG.preimage he
  obtain ⟨R, hRgood, hRread, hRP⟩ := actual_padded_clock_law_eq_characterized P hrect s
  have hWgood : W B = 1 := by
    have hEval : W.map e = P.map (fun L j => L j s + s ^ 2) := by
      change ((P : Measure LineEnsemble).map C).map e = _
      rw [Measure.map_map]
      · rfl
      · exact he
      · exact hC
    change W (e ⁻¹' G) = 1
    rw [← Measure.map_apply he hG, hEval]
    have heq : (P.map (fun L j => L j s + s ^ 2) : ProbabilityMeasure (ℕ → ℝ)) = R := hRP.symm
    rw [heq]
    exact (mem_ae_iff_prob_eq_one hG).1 hRgood
  let μ : Measure (PathLaws.LastPassage.AiryIntervalSource s) :=
    W.comap (Subtype.val : PathLaws.LastPassage.AiryIntervalSource s → LineEnsemble)
  have hμ : μ.map Subtype.val = W := by
    have hsource : MeasurableSet B := hB
    have hae : ∀ᵐ L ∂W, L ∈ B := ae_iff.mpr (by
      change W Bᶜ = 0
      have hBfin : W B ≠ ⊤ := by simp [hWgood]
      rw [measure_compl hsource hBfin]
      have hWuniv : W Set.univ = 1 := by
        change ((P : Measure LineEnsemble).map C) Set.univ = 1
        rw [Measure.map_apply hC MeasurableSet.univ]
        simp
      simp [hWuniv, hWgood])
    exact (map_comap_subtypeVal (s := B) hsource W).trans
      (Measure.restrict_eq_self_of_ae_mem (s := B) hae)
  have hμprob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtypeVal.aemeasurable).1 (by
      rw [hμ]
      infer_instance)
  refine ⟨μ, ?_, ?_, hμprob⟩
  · calc
      μ.map (fun L j => L.val j s) = (μ.map Subtype.val).map e := by
        rw [Measure.map_map]
        · rfl
        · exact he
        · exact measurable_subtypeVal
      _ = W.map e := by rw [hμ]
      _ = (P.map (fun L j => L j s + s ^ 2) : Measure (ℕ → ℝ)) := by
        change ((P : Measure LineEnsemble).map C).map e = _
        rw [Measure.map_map]
        · rfl
        · exact he
        · exact hC
  · rw [hμ]

end PathLaws.DL
