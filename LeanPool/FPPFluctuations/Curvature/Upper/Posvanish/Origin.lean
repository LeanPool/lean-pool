/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import LeanPool.FPPFluctuations.Curvature.Upper.Frame.Defs
public import LeanPool.FPPFluctuations.Curvature.Upper.Record.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Curvature.Upper.Central.Main
import LeanPool.FPPFluctuations.Curvature.Upper.Tight.Main
import LeanPool.FPPFluctuations.Lattice.ScCentral.Laws
import LeanPool.FPPFluctuations.Lattice.ScUpper.Probability
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Metrizable.ContinuousMap

/-! Compactness and the central-value bound give an upper tail at the origin (pl:1198, 1208). -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology

private theorem upper_origin_laws_tight {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    [MeasurableSpace E] [T2Space E] [BorelSpace E] [SecondCountableTopology E]
    [TopologicalSpace.IsCompletelyPseudoMetrizableSpace E]
    (P : ProbabilityMeasure Ω) (U : ℕ → Ω → E) (hU : ∀ j, Measurable (U j))
    (hK : ∀ ε : ℝ, 0 < ε → ∃ K : Set E, IsCompact K ∧
      ∀ᶠ j in atTop, (P : Measure Ω) {ω | U j ω ∉ K} ≤ ENNReal.ofReal ε) :
    IsTightMeasureSet {((ν : ProbabilityMeasure E) : Measure E) | ν ∈ range (fun j => P.map (U j))}
      := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  by_cases htop : ε = ⊤
  · exact ⟨∅, isCompact_empty, fun _ _ => htop ▸ le_top⟩
  obtain ⟨K, hKc, hKt⟩ := hK ε.toReal (ENNReal.toReal_pos hε.ne' htop)
  obtain ⟨m, hm⟩ := eventually_atTop.1 hKt
  have hp (j : Fin m) : ∃ L : Set E, IsCompact L ∧ (P.map (U j) : Measure E) Lᶜ ≤ ε := by
    have ht : IsTightMeasureSet {(P.map (U j) : Measure E)} := isTightMeasureSet_singleton
    obtain ⟨L, hLc, hL⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht ε hε
    exact ⟨L, hLc, hL _ rfl⟩
  classical
  choose L hLc hLt using hp
  let L' := ⋃ i, L i
  have hL'c : IsCompact L' := isCompact_iUnion hLc
  refine ⟨K ∪ L', hKc.union hL'c, ?_⟩
  rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
  by_cases hj : m ≤ j
  · refine (measure_mono (compl_subset_compl.mpr subset_union_left)).trans ?_
    rw [P.map_apply' (hU j).aemeasurable hKc.isClosed.measurableSet.compl]
    rw [← ENNReal.ofReal_toReal htop]
    exact hm j hj
  · let i : Fin m := ⟨j, lt_of_not_ge hj⟩
    exact (measure_mono (compl_subset_compl.mpr ((subset_iUnion L i).trans
      subset_union_right))).trans
      (hLt i)

theorem upper_posvanish_origin_tail (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ < 1 / 2)
    (X₀ : ℝ) (n : ℕ → ℕ) (A x : ℕ → ℝ) (y : ℕ → ℤ) (σ : ℤ) (d : ℝ)
    (hA : Tendsto A atTop atTop) (hn : ∀ j, 1 ≤ n j) (hx : ∀ j, 1 ≤ x j ∧ x j ≤ X₀)
    (hy : ∀ j, |(y j : ℝ)| ≤ n j) (hreg : ∀ j, UpperRecordTail P μ ρ (n j) (A j))
    (hfail : ∀ j, ENNReal.ofReal (Real.exp (-x j)) <
      P {ω | envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) / 4 <
        |(passageTime ω 0 (vtx (n j) (y j)) : ℝ) - n j * slopeCost μ ((y j : ℝ) / n j)|})
    (hd : Tendsto (fun j => envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) /
      upperWidth μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)) atTop (𝓝 d))
    (hσ : (σ = 0 ∧ (0 < d ∨ ∀ j, |upperSecant μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)| ≤
        7 / 8 * μ.val (pt2 0 1))) ∨
      (d = 0 ∧ ∀ j, 7 / 8 * μ.val (pt2 0 1) <
        |upperSecant μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)| ∧
        (σ : ℝ) = SignType.sign ((y j : ℝ) / n j)))
    (N : ℕ → ℕ) (h : ℝ) (hh : 0 < h)
    (hN : Tendsto (fun j => (N j : ℝ) / ((1 + σ * ((y j : ℝ) / n j)) * n j)) atTop (𝓝 h))
    (mode : ScPenaltyChoice) (lam : ℝ) (hlam : 0 < lam) (hlam₁ : lam ≤ 1)
    (hmode : match mode with
      | .symm M => 1 ≤ M ∧ d = 0
      | .asymm δ => σ = 0 ∧ 0 < δ ∧ 4 * δ < d)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun j => P {ω |
      ((2 * (match mode with
        | .symm M => M * lam
        | .asymm δ => (μ.val (pt2 0 1) - δ) * lam / d) + ε : ℝ) : EReal) <
      upperPenalized μ σ ((y j : ℝ) / n j) (upperSecant μ ρ (A j * x j) (n j) ((y j : ℝ) / n j))
        (envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n j))
        (upperWidth μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)) 0 (N j)
        (upperPenalty μ mode lam (upperSecant μ ρ (A j * x j) (n j) ((y j : ℝ) / n j))
          (upperWidth μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) /
            envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)) 0)
        (upperPenalty μ mode lam (upperSecant μ ρ (A j * x j) (n j) ((y j : ℝ) / n j))
          (upperWidth μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) /
            envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)) 1)
        ω 0 0}) atTop (𝓝 0) := by
  obtain ⟨U, hU, hrepr, hK, _⟩ := upper_penalized_tight F hF P hP μ hμ ρ hρ hρ'
    X₀ n A x y σ d hA hn hx hy hreg hfail hd hσ N h hh hN mode lam hlam hlam₁ hmode
  let PP : ProbabilityMeasure (Config 1) := ⟨P, inferInstance⟩
  let a := 2 * (match (generalizing := false) mode with
    | .symm M => M * lam
    | .asymm δ => (μ.val (pt2 0 1) - δ) * lam / d) + ε
  have htail : Tendsto (fun j => P {ω | a < U j ω 0}) atTop (𝓝 0) := by
    refine sc_upper_tendsto_zero fun e he => ?_
    by_contra hb
    obtain ⟨f, hf, hbad⟩ := exists_seq_forall_of_frequently
      ((Filter.not_eventually.mp hb).mono fun _ hj => lt_of_not_ge hj)
    let laws := fun j => PP.map (U (f j))
    have ht := upper_origin_laws_tight PP (U ∘ f) (fun j => hU (f j)) (fun e he => by
      obtain ⟨K, hKc, hKt⟩ := hK e he
      exact ⟨K, hKc, hf.eventually hKt⟩)
    obtain ⟨Λ, _, g, hg, hlim⟩ :=
      (isCompact_closure_of_isTightMeasureSet ht).tendsto_subseq
        (x := laws) (fun j => subset_closure (mem_range_self j))
    let k := f ∘ g
    have hk : Tendsto k atTop atTop := hf.comp hg.tendsto_atTop
    have hσ' : (σ = 0 ∧ (0 < d ∨ ∀ j, |upperSecant μ ρ ((A ∘ k) j * (x ∘ k) j)
        ((n ∘ k) j) (((y ∘ k) j : ℝ) / (n ∘ k) j)| ≤ 7 / 8 * μ.val (pt2 0 1))) ∨
        (d = 0 ∧ ∀ j, 7 / 8 * μ.val (pt2 0 1) <
          |upperSecant μ ρ ((A ∘ k) j * (x ∘ k) j) ((n ∘ k) j) (((y ∘ k) j : ℝ) / (n ∘ k) j)| ∧
          (σ : ℝ) = SignType.sign (((y ∘ k) j : ℝ) / (n ∘ k) j)) := by
      rcases hσ with ⟨hs, hd' | hp⟩ | ⟨hd', hp⟩
      · exact Or.inl ⟨hs, Or.inl hd'⟩
      · exact Or.inl ⟨hs, Or.inr fun j => hp (k j)⟩
      · exact Or.inr ⟨hd', fun j => hp (k j)⟩
    obtain ⟨H, hH, _, hH₀, hprofile⟩ := upper_penalized_limit_central F hF P hP μ hμ ρ hρ hρ'
      X₀ (n ∘ k) (A ∘ k) (x ∘ k) (y ∘ k) σ d (hA.comp hk) (fun j => hn (k j))
      (fun j => hx (k j)) (fun j => hy (k j)) (fun j => hreg (k j)) (fun j => hfail (k j))
      (hd.comp hk) hσ' (N ∘ k) h hh (hN.comp hk) mode lam hlam hlam₁ hmode
      (U ∘ k) (fun j => hU (k j)) (hk.eventually hrepr) Λ hlim
    have hlimtail := sc_central_upper_tail_of_law PP (U ∘ k) (fun j => hU (k j))
      Λ hlim H hH hprofile (hH₀.trans_lt (lt_add_of_pos_right _ hε) : H 0 < a)
    obtain ⟨j, hj⟩ := (hlimtail.eventually_lt_const (ENNReal.ofReal_pos.mpr he)).exists
    exact (hbad (g j)).not_gt hj
  apply htail.congr'
  filter_upwards [hrepr] with j hj
  apply measure_congr
  filter_upwards [hj] with ω hω
  have heq := hω 0
  simp only [PiLp.zero_apply] at heq
  change a < U j ω 0 ↔ (a : EReal) < _
  rw [heq, EReal.coe_lt_coe_iff]

end FPPCurvature
