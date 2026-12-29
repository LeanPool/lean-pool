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
public import LeanPool.FPPFluctuations.Lattice.ScPen.Defs
public import LeanPool.FPPFluctuations.Lattice.ScTail.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Lattice.ScUpper.Asymm
import LeanPool.FPPFluctuations.Lattice.ScUpper.Symm
import LeanPool.FPPFluctuations.Lattice.ScUpper.Records
import LeanPool.FPPFluctuations.Lattice.ScUpper.Probability
import LeanPool.FPPFluctuations.Lattice.ScWidth.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.MetricSpace.Sequences

/-! Bounded-record upper deviations, conditional on the central strip upper estimate. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

/-- The upper side of the bounded-record contradiction, given the central strip estimate. -/
theorem sc_upper_of_atom_lt_half_of_inputs
    (h_sc_penalized_central_upper_of_atom_lt_half : ∀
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
        | .asymm δ => 0 < δ ∧ 4 * δ < d),
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun j => P {ω |
          ((2 * (match mode with
          | .symm M => M * lam
          | .asymm δ => (μ.val (pt2 0 1) - δ) * lam / d) + ε : ℝ) : EReal) <
            (c j).penalized μ 0 (N j) ((c j).penalty μ mode lam) ω 0}) atTop (𝓝 0))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 2) (X₀ : ℝ) (n : ℕ → ℕ) (A x : ℕ → ℝ) (y : ℕ → ℤ)
    (hA : Tendsto A atTop atTop) (hn : ∀ j, 1 ≤ n j) (hx : ∀ j, 1 ≤ x j ∧ x j ≤ X₀)
    (hy : ∀ j, |(y j : ℝ)| ≤ 2 * n j) (hreg : ∀ j, ScRecordTail P μ ρ (n j) (A j))
    (hfail : ∀ j, ENNReal.ofReal (Real.exp (-x j)) <
      P {ω | envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) / 4 <
        |(passageTime ω 0 (vtx (n j) (y j)) : ℝ) - n j * slopeCost μ ((y j : ℝ) / n j)|}) :
    ∀ η : ℝ, 0 < η → Tendsto (fun j => P {ω | η * envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)
      <
        (passageTime ω 0 (vtx (n j) (y j)) : ℝ) - n j * slopeCost μ ((y j : ℝ) / n j)}) atTop (𝓝 0)
          := by
  intro η hη
  refine sc_upper_tendsto_zero fun ε hε => ?_
  by_contra hnot
  have hbad := (hA.eventually_ge_atTop (1 : ℝ)).and_frequently
    ((Filter.not_eventually.mp hnot).mono fun _ hj => lt_of_not_ge hj)
  obtain ⟨f, hf, hfbad⟩ := exists_seq_forall_of_frequently hbad
  let t (j : ℕ) := (y (f j) : ℝ) / n (f j)
  let Q (j : ℕ) := envelopeB μ ρ (A (f j) * x (f j)) (n (f j)) (t j)
  have ht (j : ℕ) : |t j| ≤ 2 := by
    have hn' : 0 < (n (f j) : ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans_le (hn (f j)))
    dsimp only [t]
    rw [abs_div, abs_of_pos hn', div_le_iff₀ hn']
    exact hy (f j)
  obtain ⟨k, hk, hbounds⟩ := scWidth_bounds μ hρ hρ'.le
  have hQpos (j : ℕ) : 0 < Q j := by
    have hz := one_le_mul_of_one_le_of_one_le (hfbad j).1 (hx (f j)).1
    have hb := (hbounds (n (f j)) _ (t j) (hn (f j)) hz ((ht j).trans (by norm_num))).1
    have hn' : 0 < (n (f j) : ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans_le (hn (f j)))
    exact (mul_pos (mul_pos hk (sq_pos_of_pos (zero_lt_one.trans_le hz)))
      (Real.rpow_pos_of_pos hn' ρ)).trans_le hb
  let c (j : ℕ) : ScStripFrame := ⟨n (f j), hn (f j), t j, Q j, hQpos j⟩
  obtain ⟨ht₂, hnTop, hw, hwQ, ⟨k₁, hk₁, hQfloor⟩, hwTop, hratio⟩ :=
    sc_upper_record_limits F hexp hatom P hP μ hμ ρ hρ hρ' c (A ∘ f) (x ∘ f) (y ∘ f)
      (fun _ => rfl) (fun j => (hfbad j).1) (hA.comp hf) (fun j => (hx (f j)).1)
      (fun j => hy (f j)) (fun _ => rfl) (fun j => hfail (f j))
  have hQTop : Tendsto (fun j => (c j).Q) atTop atTop := by
    have hp := (tendsto_rpow_atTop hρ).comp (tendsto_natCast_atTop_atTop.comp hnTop)
    exact tendsto_atTop_mono hQfloor (hp.const_mul_atTop hk₁)
  obtain ⟨d, hd, g, hg, hdlim⟩ := isCompact_Icc.isSeqCompact (fun j => hratio j)
  let c' := c ∘ g
  let A' := A ∘ f ∘ g
  let x' := x ∘ f ∘ g
  let y' := y ∘ f ∘ g
  have hgTop := hg.tendsto_atTop
  have hX₀ : 1 ≤ X₀ := (hx 0).1.trans (hx 0).2
  have hcentral := h_sc_penalized_central_upper_of_atom_lt_half F hexp hatom P hP μ hμ ρ hρ hρ'
    X₀ hX₀ c' A' x' (fun j => ht₂ (g j)) (fun j => (hfbad (g j)).1)
    (fun j => hx (f (g j))) (fun j => hreg (f (g j))) (fun _ => rfl) (hnTop.comp hgTop)
    (hw.comp hgTop)
  have htend : Tendsto (fun j => P {ω | η * (c' j).Q <
      (passageTime ω 0 (vtx (c' j).n (y' j)) : ℝ) - (c' j).n * slopeCost μ (c' j).t}) atTop (𝓝 0)
        := by
    rcases hd.1.eq_or_lt with rfl | hdpos
    · refine sc_upper_symm_tendsto F hexp hatom P hP μ hμ ρ hρ hρ' X₀ hX₀ c' A' x' y'
        (fun _ => rfl) (fun j => ht₂ (g j)) (fun j => (hfbad (g j)).1) (fun j => hx (f (g j)))
        (fun j => hreg (f (g j))) (fun _ => rfl) (hnTop.comp hgTop) (hw.comp hgTop)
        (hwTop.comp hgTop) hdlim ?_ η hη
      intro N h hh hN M lam hM hlam hlam₁ e he
      exact hcentral N h hh hN (hwQ.comp hgTop) 0 hdlim (.symm M) lam hlam hlam₁ ⟨hM, rfl⟩ e he
    · have hN : Tendsto (fun j => ((c' j).n : ℝ) / (c' j).n) atTop (𝓝 1) := by
        refine tendsto_const_nhds.congr fun j => ?_
        exact (div_self (Nat.cast_ne_zero.mpr (ne_of_gt (zero_lt_one.trans_le (c' j).hn)))).symm
      refine sc_upper_asymm_tendsto F hexp hatom P hP μ hμ ρ hρ hρ' X₀ hX₀ c' A' x' y'
        (fun _ => rfl) (fun j => ht₂ (g j)) (fun j => (hfbad (g j)).1) (fun j => hx (f (g j)))
        (fun j => hreg (f (g j))) (fun _ => rfl) (hnTop.comp hgTop) (hw.comp hgTop)
        (hwTop.comp hgTop) (hQTop.comp hgTop) d hdpos hd.2 hdlim ?_ η hη
      intro δ lam hδ hδd hlam hlam₁ e he
      exact hcentral (fun j => (c' j).n) 1 zero_lt_one hN (hwQ.comp hgTop) d hdlim
        (.asymm δ) lam hlam hlam₁ ⟨hδ, hδd⟩ e he
  obtain ⟨j, hj⟩ := (htend.eventually_lt_const (ENNReal.ofReal_pos.mpr hε)).exists
  exact (not_lt_of_ge hj.le) (hfbad (g j)).2

end FPPLattice
