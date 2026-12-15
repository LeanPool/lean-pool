/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.FiniteEdgeStep
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.RandomCocycle
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.RecoveryAE
public import LeanPool.LPPCommonDirection.LPP_Foundations.Statements.ShapeDefinitions
import LeanPool.LPPCommonDirection.Busemann.Process.NativeBoundaryEdgeLimitsAux
import LeanPool.LPPCommonDirection.LPP_Foundations.Probability.AdjacentAxisDifferenceSums
import LeanPool.LPPCommonDirection.LPP_Foundations.Probability.CoordinateLaw
import Mathlib.Tactic

/-!
# Strict edge means for recovering cocycles

Every stationary recovering cocycle edge has mean strictly above the weight mean for a
nondegenerate product law. Equality would force a transverse edge to diverge, using the
rectangle argument in Lemma 5.1 of arXiv:1510.00860v1.
-/

@[expose] public section

open Filter MeasureTheory LPPDifferentiability
open scoped BigOperators Topology

namespace LPP.Busemann

/-- Each stationary recovering cocycle edge has mean strictly above the weight
mean for a nondegenerate iid law. Equality on one axis would identify all its
parallel edges with the weights, and the finite rectangles of arXiv:1510.00860v1, Lemma 5.1,
would force the transverse edge to diverge. -/
theorem recovering_cocycle_edge_mean_gt_weight_mean
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : LPPStatements.NotAPointMass μ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (T : Lattice → Ω → Ω) (weights : Ω → Environment)
    (hWeights : Measurable weights) (hMarginal : P.map weights = environmentLaw μ)
    (hShift : ∀ z : Lattice, MeasurePreserving (T z) P P)
    (B : Lattice → Lattice → Ω → ℝ)
    (hB : isShiftCovariantCocycle P T B)
    (hInt : ∀ (x : Lattice) (i : Fin 2), Integrable (B x (x + finiteEdgeStep i)) P)
    (hRec : recoversWeightMapAE P weights B) :
    ∀ i : Fin 2, LPPStatements.weightMean μ < ∫ s, B 0 (finiteEdgeStep i) s ∂P := by
  let eval (x : Lattice) (s : Ω) := weights s x
  have hEvalMeas (x : Lattice) : Measurable (eval x) :=
    (measurable_environment_eval x).comp hWeights
  have hEvalLaw (x : Lattice) : P.map (eval x) = μ := by
    change P.map ((fun ω : Environment => ω x) ∘ weights) = μ
    rw [← Measure.map_map (measurable_environment_eval x) hWeights,
      hMarginal, environmentLaw_map_eval]
  have hWeightInt (x : Lattice) : Integrable (eval x) P := by
    have hEast : Integrable (B x (x + (1, 0))) P := hInt x 0
    have hNorth : Integrable (B x (x + (0, 1))) P := hInt x 1
    apply (hEast.abs.add hNorth.abs).mono' (hEvalMeas x).aestronglyMeasurable
    filter_upwards [hRec] with s hs
    have hr := hs x
    change min (B x (x + (1, 0)) s) (B x (x + (0, 1)) s) = eval x s at hr
    change ‖eval x s‖ ≤ |B x (x + (1, 0)) s| + |B x (x + (0, 1)) s|
    rw [Real.norm_eq_abs, ← hr]
    rcases le_total (B x (x + (1, 0)) s) (B x (x + (0, 1)) s) with h | h
    · rw [min_eq_left h]
      exact le_add_of_nonneg_right (abs_nonneg _)
    · rw [min_eq_right h]
      exact le_add_of_nonneg_left (abs_nonneg _)
  have hWeightMean (x : Lattice) : (∫ s, eval x s ∂P) = LPPStatements.weightMean μ := by
    have hm : AEStronglyMeasurable (fun t : ℝ => t) (P.map (eval x)) :=
      measurable_id.aestronglyMeasurable
    have h := integral_map (hEvalMeas x).aemeasurable hm
    rw [hEvalLaw x] at h
    exact h.symm
  have hEdgeMean (x : Lattice) (i : Fin 2) :
      (∫ s, B x (x + finiteEdgeStep i) s ∂P) = ∫ s, B 0 (finiteEdgeStep i) s ∂P := by
    have hCov : (fun s => B x (x + finiteEdgeStep i) s) =ᵐ[P]
        fun s => B 0 (finiteEdgeStep i) (T x s) := by
      filter_upwards [hB.2.1 0 (finiteEdgeStep i) x] with s hs
      simpa only [zero_add, add_comm (finiteEdgeStep i) x] using hs
    calc
      _ = ∫ s, B 0 (finiteEdgeStep i) (T x s) ∂P := integral_congr_ae hCov
      _ = _ := by
        have hm : AEStronglyMeasurable (B 0 (finiteEdgeStep i)) (P.map (T x)) := by
          rw [(hShift x).map_eq]
          simpa only [zero_add] using (hInt 0 i).aestronglyMeasurable
        have h := integral_map (hShift x).aemeasurable hm
        rw [(hShift x).map_eq] at h
        exact h.symm
  have hLower (i : Fin 2) : ∀ᵐ s ∂P, ∀ x : Lattice,
      eval x s ≤ B x (x + finiteEdgeStep i) s := by
    filter_upwards [hRec] with s hs
    intro x
    fin_cases i
    · exact (hs x).symm.trans_le (min_le_left _ _)
    · exact (hs x).symm.trans_le (min_le_right _ _)
  obtain ⟨E, hE, hEFull, hWalk⟩ :=
    exists_full_event_unbounded_adjacent_axis_difference_sums_of_nonpoint_mass μ hμ
  have hProjection : MeasurePreserving weights P (environmentLaw μ) :=
    ⟨hWeights, hMarginal⟩
  have hEnvEvent : ∀ᵐ s ∂P, weights s ∈ E :=
    hProjection.quasiMeasurePreserving.ae ((mem_ae_iff_prob_eq_one hE).mpr hEFull)
  -- Equality forces recovery on one axis; transverse growth contradicts a finite cocycle edge.
  have hStrict (i j : Fin 2)
      (hWalk' : ∀ᵐ s ∂P, ∀ x : Lattice, ∀ K : ℝ, ∃ n : ℕ,
        K < ∑ k ∈ Finset.range n,
          (weights s (x + (k + 1) • finiteEdgeStep i) -
            weights s (x + k • finiteEdgeStep i + finiteEdgeStep j))) :
      LPPStatements.weightMean μ < ∫ s, B 0 (finiteEdgeStep i) s ∂P := by
    have hLe (x : Lattice) : (eval x) ≤ᵐ[P] B x (x + finiteEdgeStep i) :=
      (hLower i).mono fun _ h => h x
    have hLeMean := integral_mono_ae (hWeightInt 0) (hInt 0 i) (hLe 0)
    rw [hWeightMean 0, hEdgeMean 0 i] at hLeMean
    refine lt_of_le_of_ne hLeMean ?_
    intro hEqual
    have hLong (x : Lattice) : ∀ᵐ s ∂P, B x (x + finiteEdgeStep i) s = eval x s := by
      have hMeans : (∫ s, eval x s ∂P) = ∫ s, B x (x + finiteEdgeStep i) s ∂P := by
        rw [hWeightMean x, hEdgeMean x i]
        exact hEqual
      exact ((integral_eq_iff_of_ae_le (hWeightInt x) (hInt x i) (hLe x)).mp hMeans).symm
    have hImpossible : ∀ᵐ _ ∂P, False := by
      filter_upwards [ae_all_iff.mpr hLong, hLower j, hB.2.2, hWalk'] with s hL hV hA hW
      have hLongLimit (x : Lattice) :
          Tendsto (fun _ : ℕ => B x (x + finiteEdgeStep i) s)
            atTop (𝓝 (weights s x)) := by
        rw [hL x]
        exact tendsto_const_nhds
      have hTransverse := transverse_tendsto_atTop_of_longitudinal (weights s)
        (fun (_ : ℕ) x y => B x y s) (finiteEdgeStep i) (finiteEdgeStep j)
        (fun _ => hA) (fun _ x => hV x) hLongLimit hW
      let c := B 0 (0 + finiteEdgeStep j) s
      have hLarge : ∀ᶠ _ : ℕ in atTop, c + 1 ≤ c :=
        (tendsto_atTop.mp (hTransverse 0)) (c + 1)
      obtain ⟨_, hn⟩ := hLarge.exists
      linarith only [hn]
    obtain ⟨_, hf⟩ := hImpossible.exists
    exact hf
  intro i
  fin_cases i
  · apply hStrict 0 1
    filter_upwards [hEnvEvent] with s hs
    intro x K
    obtain ⟨n, hn⟩ := (hWalk (weights s) hs x K).1
    refine ⟨n, ?_⟩
    simpa [finiteEdgeStep, Prod.smul_mk, Prod.add_def, Nat.cast_add, Nat.cast_one] using hn
  · apply hStrict 1 0
    filter_upwards [hEnvEvent] with s hs
    intro x K
    obtain ⟨n, hn⟩ := (hWalk (weights s) hs x K).2
    refine ⟨n, ?_⟩
    simpa [finiteEdgeStep, Prod.smul_mk, Prod.add_def, Nat.cast_add, Nat.cast_one] using hn

end LPP.Busemann
