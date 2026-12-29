/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import LeanPool.FPPFluctuations.Lattice.ScPen.Defs
public import LeanPool.FPPFluctuations.Lattice.ScTail.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Lattice.ScCentral.Laws
import LeanPool.FPPFluctuations.Lattice.ScCentral.Profile
import LeanPool.FPPFluctuations.Lattice.ScTight
import LeanPool.FPPFluctuations.Lattice.ScLim
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! The limiting central value and its vanishing upper tail (scales.tex, lines 543–567). -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

theorem sc_penalized_central_limit_of_atom_lt_half_of_inputs
    (h_sc_penalized_limit_convex_of_atom_lt_half : ∀
      (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ρ : ℝ) (_hρ : 0 < ρ)
      (_hρ' : ρ < 1 / 2)
      (X₀ : ℝ) (_hX₀ : 1 ≤ X₀) (c : ℕ → ScStripFrame) (A x : ℕ → ℝ)
      (_ht : ∀ j, |(c j).t| ≤ 2) (_hA : ∀ j, 1 ≤ A j) (_hx : ∀ j, 1 ≤ x j ∧ x j ≤ X₀)
      (_hreg : ∀ j, ScRecordTail P μ ρ (c j).n (A j))
      (_hQ : ∀ j, (c j).Q = envelopeB μ ρ (A j * x j) (c j).n (c j).t)
      (_hn : Tendsto (fun j => (c j).n) atTop atTop)
      (_hw : Tendsto (fun j => (c j).width μ / (c j).n) atTop (𝓝 0))
      (N : ℕ → ℕ) (h : ℝ) (_hh : 0 < h)
      (_hN : Tendsto (fun j => (N j : ℝ) / (c j).n) atTop (𝓝 h))
      (_hwQ : Tendsto (fun j => (c j).width μ / (c j).Q ^ 2) atTop (𝓝 0))
      (d : ℝ) (_hd : Tendsto (fun j => (c j).Q / (c j).width μ) atTop (𝓝 d))
      (mode : ScPenaltyChoice) (lam : ℝ) (_hlam : 0 < lam) (_hlam₁ : lam ≤ 1)
      (_hmode : match mode with
        | .symm M => 1 ≤ M ∧ d = 0
        | .asymm δ => 0 < δ ∧ 4 * δ < d)
      (U : ℕ → Config 1 → C(EuclideanSpace ℝ (Fin 2), ℝ)) (_hU : ∀ j, Measurable (U j))
      (_hrepr : ∀ᶠ j in atTop, ∀ᵐ ω ∂P, ∀ z : EuclideanSpace ℝ (Fin 2),
        (c j).penalized μ 0 (N j) ((c j).penalty μ mode lam) ω z = (U j ω z : EReal))
      (Λ : ProbabilityMeasure C(EuclideanSpace ℝ (Fin 2), ℝ))
      (_hlim : Tendsto (fun j => ProbabilityMeasure.map (⟨P, inferInstance⟩ : ProbabilityMeasure
        (Config 1)) (U j))
        atTop (𝓝 Λ)),
      ∃ H : ℝ → ℝ, Continuous H ∧ ConvexOn ℝ univ H ∧
        ∀ᵐ (f : C(EuclideanSpace ℝ (Fin 2), ℝ)) ∂(Λ : Measure C(EuclideanSpace ℝ (Fin 2), ℝ)),
          ∀ z : EuclideanSpace ℝ (Fin 2), f z = H (z 1 - z 0))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 2)
    (X₀ : ℝ) (hX₀ : 1 ≤ X₀) (c : ℕ → ScStripFrame) (A x : ℕ → ℝ)
    (ht : ∀ j, |(c j).t| ≤ 2) (hA : ∀ j, 1 ≤ A j) (hx : ∀ j, 1 ≤ x j ∧ x j ≤ X₀)
    (hreg : ∀ j, ScRecordTail P μ ρ (c j).n (A j))
    (hQ : ∀ j, (c j).Q = envelopeB μ ρ (A j * x j) (c j).n (c j).t)
    (hn : Tendsto (fun j => (c j).n) atTop atTop)
    (hw : Tendsto (fun j => (c j).width μ / (c j).n) atTop (𝓝 0))
    (N : ℕ → ℕ) (h : ℝ) (hh : 0 < h)
    (hN : Tendsto (fun j => (N j : ℝ) / (c j).n) atTop (𝓝 h))
    (hwQ : Tendsto (fun j => (c j).width μ / (c j).Q ^ 2) atTop (𝓝 0))
    (d : ℝ) (hd : Tendsto (fun j => (c j).Q / (c j).width μ) atTop (𝓝 d))
    (mode : ScPenaltyChoice) (lam : ℝ) (hlam : 0 < lam) (hlam₁ : lam ≤ 1)
    (hmode : match mode with
      | .symm M => 1 ≤ M ∧ d = 0
      | .asymm δ => 0 < δ ∧ 4 * δ < d)
    (U : ℕ → Config 1 → C(EuclideanSpace ℝ (Fin 2), ℝ)) (hU : ∀ j, Measurable (U j))
    (hrepr : ∀ᶠ j in atTop, ∀ᵐ ω ∂P, ∀ z : EuclideanSpace ℝ (Fin 2),
      (c j).penalized μ 0 (N j) ((c j).penalty μ mode lam) ω z = (U j ω z : EReal))
    (Λ : ProbabilityMeasure C(EuclideanSpace ℝ (Fin 2), ℝ))
    (hlim : Tendsto (fun j => ProbabilityMeasure.map (⟨P, inferInstance⟩ : ProbabilityMeasure
      (Config 1)) (U j))
      atTop (𝓝 Λ)) :
    ∃ H : ℝ → ℝ, Continuous H ∧ ConvexOn ℝ univ H ∧ H 0 ≤ 2 * (match mode with
        | .symm M => M * lam
        | .asymm δ => (μ.val (pt2 0 1) - δ) * lam / d) ∧
      ∀ᵐ (f : C(EuclideanSpace ℝ (Fin 2), ℝ)) ∂(Λ : Measure C(EuclideanSpace ℝ (Fin 2), ℝ)),
        ∀ z : EuclideanSpace ℝ (Fin 2), f z = H (z 1 - z 0) := by
  obtain ⟨H, hH, hc, hprofile⟩ :=
    h_sc_penalized_limit_convex_of_atom_lt_half F hexp hatom P hP μ hμ ρ hρ hρ'
      X₀ hX₀ c A x ht hA hx hreg hQ hn hw N h hh hN hwQ d hd mode lam hlam hlam₁
      hmode U hU hrepr Λ hlim
  have hcentral := sc_central_profile_upper F hexp hatom P hP μ hμ ρ hρ hρ'
    X₀ hX₀ c A x ht hA hx hreg hQ hn hw N h hh hN d hd mode lam hlam hlam₁
    hmode U hU hrepr Λ hlim H hH hc hprofile
  exact ⟨H, hH, hc, hcentral, hprofile⟩

theorem sc_penalized_central_upper_of_atom_lt_half_of_inputs
    (h_sc_penalized_limit_convex_of_atom_lt_half : ∀
      (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ρ : ℝ) (_hρ : 0 < ρ)
      (_hρ' : ρ < 1 / 2)
      (X₀ : ℝ) (_hX₀ : 1 ≤ X₀) (c : ℕ → ScStripFrame) (A x : ℕ → ℝ)
      (_ht : ∀ j, |(c j).t| ≤ 2) (_hA : ∀ j, 1 ≤ A j) (_hx : ∀ j, 1 ≤ x j ∧ x j ≤ X₀)
      (_hreg : ∀ j, ScRecordTail P μ ρ (c j).n (A j))
      (_hQ : ∀ j, (c j).Q = envelopeB μ ρ (A j * x j) (c j).n (c j).t)
      (_hn : Tendsto (fun j => (c j).n) atTop atTop)
      (_hw : Tendsto (fun j => (c j).width μ / (c j).n) atTop (𝓝 0))
      (N : ℕ → ℕ) (h : ℝ) (_hh : 0 < h)
      (_hN : Tendsto (fun j => (N j : ℝ) / (c j).n) atTop (𝓝 h))
      (_hwQ : Tendsto (fun j => (c j).width μ / (c j).Q ^ 2) atTop (𝓝 0))
      (d : ℝ) (_hd : Tendsto (fun j => (c j).Q / (c j).width μ) atTop (𝓝 d))
      (mode : ScPenaltyChoice) (lam : ℝ) (_hlam : 0 < lam) (_hlam₁ : lam ≤ 1)
      (_hmode : match mode with
        | .symm M => 1 ≤ M ∧ d = 0
        | .asymm δ => 0 < δ ∧ 4 * δ < d)
      (U : ℕ → Config 1 → C(EuclideanSpace ℝ (Fin 2), ℝ)) (_hU : ∀ j, Measurable (U j))
      (_hrepr : ∀ᶠ j in atTop, ∀ᵐ ω ∂P, ∀ z : EuclideanSpace ℝ (Fin 2),
        (c j).penalized μ 0 (N j) ((c j).penalty μ mode lam) ω z = (U j ω z : EReal))
      (Λ : ProbabilityMeasure C(EuclideanSpace ℝ (Fin 2), ℝ))
      (_hlim : Tendsto (fun j => ProbabilityMeasure.map (⟨P, inferInstance⟩ : ProbabilityMeasure
        (Config 1)) (U j))
        atTop (𝓝 Λ)),
      ∃ H : ℝ → ℝ, Continuous H ∧ ConvexOn ℝ univ H ∧
        ∀ᵐ (f : C(EuclideanSpace ℝ (Fin 2), ℝ)) ∂(Λ : Measure C(EuclideanSpace ℝ (Fin 2), ℝ)),
          ∀ z : EuclideanSpace ℝ (Fin 2), f z = H (z 1 - z 0))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 2)
    (X₀ : ℝ) (hX₀ : 1 ≤ X₀) (c : ℕ → ScStripFrame) (A x : ℕ → ℝ)
    (ht : ∀ j, |(c j).t| ≤ 2) (hA : ∀ j, 1 ≤ A j) (hx : ∀ j, 1 ≤ x j ∧ x j ≤ X₀)
    (hreg : ∀ j, ScRecordTail P μ ρ (c j).n (A j))
    (hQ : ∀ j, (c j).Q = envelopeB μ ρ (A j * x j) (c j).n (c j).t)
    (hn : Tendsto (fun j => (c j).n) atTop atTop)
    (hw : Tendsto (fun j => (c j).width μ / (c j).n) atTop (𝓝 0))
    (N : ℕ → ℕ) (h : ℝ) (hh : 0 < h)
    (hN : Tendsto (fun j => (N j : ℝ) / (c j).n) atTop (𝓝 h))
    (hwQ : Tendsto (fun j => (c j).width μ / (c j).Q ^ 2) atTop (𝓝 0))
    (d : ℝ) (hd : Tendsto (fun j => (c j).Q / (c j).width μ) atTop (𝓝 d))
    (mode : ScPenaltyChoice) (lam : ℝ) (hlam : 0 < lam) (hlam₁ : lam ≤ 1)
    (hmode : match mode with
      | .symm M => 1 ≤ M ∧ d = 0
      | .asymm δ => 0 < δ ∧ 4 * δ < d) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun j => P {ω |
        ((2 * (match mode with
        | .symm M => M * lam
        | .asymm δ => (μ.val (pt2 0 1) - δ) * lam / d) + ε : ℝ) : EReal) <
          (c j).penalized μ 0 (N j) ((c j).penalty μ mode lam) ω 0}) atTop (𝓝 0) := by
  intro ε hε
  let a := 2 * (match mode with
    | .symm M => M * lam
    | .asymm δ => (μ.val (pt2 0 1) - δ) * lam / d)
  let p (j : ℕ) := P {ω | ((a + ε : ℝ) : EReal) <
    (c j).penalized μ 0 (N j) ((c j).penalty μ mode lam) ω 0}
  change Tendsto p atTop (𝓝 0)
  by_contra hb
  rw [ENNReal.tendsto_nhds_zero] at hb
  push Not at hb
  obtain ⟨e, he, hfreq⟩ := hb
  obtain ⟨τ, hτ, hpτ⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨K, U, hU, hrepr, hLip, htail⟩ :=
    sc_exists_penalized_tight_of_atom_lt_half F hexp hatom P hP μ hμ ρ hρ hρ'
      X₀ hX₀ c A x ht hA hx hreg hQ hn hw N h hh hN d hd mode lam hlam hlam₁ hmode
  let P' : ProbabilityMeasure (Config 1) := ⟨P, inferInstance⟩
  obtain ⟨σ, hσ, Λ, hΛ, _⟩ := sc_exists_subseq_tendsto_lipschitz_laws P' K
    (U ∘ τ) (fun j => hU (τ j)) (fun j => hLip (τ j)) (fun δ hδ => by
      obtain ⟨M, hM, hMtail⟩ := htail δ hδ
      exact ⟨M, hM, fun j => hMtail (τ j)⟩)
  let ψ := τ ∘ σ
  have hψ := hτ.tendsto_atTop.comp hσ.tendsto_atTop
  have hre : ∀ᶠ j in atTop, ∀ᵐ ω ∂P, ∀ z : EuclideanSpace ℝ (Fin 2),
      (c (ψ j)).penalized μ 0 (N (ψ j)) ((c (ψ j)).penalty μ mode lam) ω z =
        (U (ψ j) ω z : EReal) := hψ.eventually (hrepr.mono fun _ hr => hr.1.mono fun _ hz z =>
          (hz z).1)
  obtain ⟨H, hH, _, hval, hprof⟩ := sc_penalized_central_limit_of_atom_lt_half_of_inputs
    h_sc_penalized_limit_convex_of_atom_lt_half F hexp hatom P hP μ hμ ρ hρ hρ'
    X₀ hX₀ (c ∘ ψ) (A ∘ ψ) (x ∘ ψ) (fun j => ht (ψ j)) (fun j => hA (ψ j))
    (fun j => hx (ψ j)) (fun j => hreg (ψ j)) (fun j => hQ (ψ j))
    (hn.comp hψ) (hw.comp hψ) (N ∘ ψ) h hh (hN.comp hψ) (hwQ.comp hψ)
    d (hd.comp hψ) mode lam hlam hlam₁ hmode (U ∘ ψ) (fun j => hU (ψ j)) hre Λ hΛ
  have hupper := sc_central_upper_tail_of_law P' (U ∘ ψ) (fun j => hU (ψ j)) Λ hΛ H hH hprof
    (show H 0 < a + ε from hval.trans_lt (lt_add_of_pos_right _ hε))
  have heq : (fun j => p (ψ j)) =ᶠ[atTop] fun j => P {ω | a + ε < U (ψ j) ω 0} := by
    filter_upwards [hre] with j hj
    apply measure_congr
    filter_upwards [hj] with ω hω
    rw [hω 0, EReal.coe_lt_coe_iff]
  have hp0 : Tendsto (fun j => p (ψ j)) atTop (𝓝 0) := hupper.congr' heq.symm
  obtain ⟨j, hj⟩ := (hp0.eventually_lt_const he).exists
  exact hj.not_gt (hpτ (σ j))

end FPPLattice
