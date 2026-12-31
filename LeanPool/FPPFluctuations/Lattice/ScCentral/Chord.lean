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
import LeanPool.FPPFluctuations.Lattice.ScPair.Main
import LeanPool.FPPFluctuations.Lattice.ScTight.TestWalk
import LeanPool.FPPFluctuations.Lattice.ScTight.Minimum
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! A fixed upper quantile of a rounded central chord has sublinear growth in its length. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

private theorem sc_central_round_slope (t : ℝ) (s : ℕ) (hs : 1 ≤ s) (ht : |t| ≤ 2) :
    |(⌊t * s⌋ : ℝ)| ≤ 3 * (s : ℝ) := by
  have hs₁ : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have ha := abs_add_le ((⌊t * s⌋ : ℝ) - t * s) (t * s)
  rw [sub_add_cancel, abs_mul, abs_of_nonneg (Nat.cast_nonneg s : (0 : ℝ) ≤ s)] at ha
  have hb := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg s : (0 : ℝ) ≤ s)
  linarith only [ha, hb, sc_tight_round_dist (t * s), hs₁]

private theorem sc_central_round_centering (b : ScStripFrame) (μ : PtNorm 1)
    (s : ℕ) (hs : 1 ≤ s) (hp : |b.secant μ| ≤ μ.val (pt2 0 1)) :
    (s : ℝ) * slopeCost μ ((⌊b.t * s⌋ : ℝ) / s) -
      scLinear μ b.t (b.secant μ) (vtx s ⌊b.t * s⌋) ≤ 2 * μ.val (pt2 0 1) := by
  let k := (⌊b.t * s⌋ : ℝ)
  let V := μ.val (pt2 0 1)
  have hs₀ : (0 : ℝ) < s := Nat.cast_pos.mpr (zero_lt_one.trans_le hs)
  have hV : 0 ≤ V := (abs_nonneg _).trans hp
  have hdist : |k - b.t * s| ≤ 1 := sc_tight_round_dist _
  have he : |k / s - b.t| = |k - b.t * s| / s := by
    rw [show k / s - b.t = (k - b.t * s) / s by field_simp, abs_div, abs_of_pos hs₀]
  have hL := abs_slopeCost_sub_le μ (k / s) b.t
  rw [he] at hL
  have hshape := mul_le_mul_of_nonneg_left hL hs₀.le
  rw [mul_comm (s : ℝ) (_ * _), mul_assoc, div_mul_cancel₀ _ hs₀.ne'] at hshape
  have hg := mul_le_mul_of_nonneg_left (le_abs_self (slopeCost μ (k / s) - slopeCost μ b.t)) hs₀.le
  have hg' := (hg.trans hshape).trans (mul_le_of_le_one_right hV hdist)
  have hc : -(b.secant μ * (k - b.t * s)) ≤ V := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul hp hdist (abs_nonneg _) hV).trans (le_of_eq (mul_one _))
  change (s : ℝ) * slopeCost μ (k / s) -
    ((s : ℝ) * slopeCost μ b.t + b.secant μ * (k - b.t * s)) ≤ 2 * V
  linarith only [hg', hc]

theorem sc_central_chord_quantile
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 2) (c : ℕ → ScStripFrame) (A x : ℕ → ℝ)
    (ht : ∀ j, |(c j).t| ≤ 2) (hA : ∀ j, 1 ≤ A j) (hx : ∀ j, 1 ≤ x j)
    (hreg : ∀ j, ScRecordTail P μ ρ (c j).n (A j))
    (hQ : ∀ j, (c j).Q = envelopeB μ ρ (A j * x j) (c j).n (c j).t)
    (hQtop : Tendsto (fun j => (c j).Q) atTop atTop)
    (hwtop : Tendsto (fun j => (c j).width μ) atTop atTop)
    (hp : ∀ j, |(c j).secant μ| ≤ μ.val (pt2 0 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℕ → ℕ) (r : ℝ), 1 < r →
      Tendsto (fun j => (s j : ℝ) / (c j).n) atTop (𝓝 r) →
      ∀ᶠ j in atTop, P {ω | C * r ^ (1 - ρ / 2) <
        (c j).reduced μ 0 (vtx (s j) ⌊(c j).t * s j⌋)
          (passageTime ω 0 (vtx (s j) ⌊(c j).t * s j⌋) : ℝ)} ≤
            ENNReal.ofReal (Real.exp (-3)) := by
  obtain ⟨C, hC, hpair⟩ := sc_pair_of_atom_lt_half F hexp hatom P hP μ hμ ρ hρ hρ'
  let γ := 1 - ρ / 2
  let β := (1 - ρ) / 4
  refine ⟨18 * C, by positivity, ?_⟩
  intro s r hr hs
  let R (j : ℕ) : ℝ := (s j : ℝ) / (c j).n
  have hR : ∀ᶠ j in atTop, 1 < R j := hs.eventually_const_lt hr
  have hγ : Tendsto (fun j => R j ^ γ) atTop (𝓝 (r ^ γ)) :=
    (Real.continuousAt_rpow_const r γ (Or.inl (by positivity))).tendsto.comp hs
  have hβ : Tendsto (fun j => max 1 (R j ^ β)) atTop (𝓝 (max 1 (r ^ β))) :=
    tendsto_const_nhds.max ((Real.continuousAt_rpow_const r β
      (Or.inl (by positivity))).tendsto.comp hs)
  have hK : Tendsto (fun j => |(⌊(c j).t * s j⌋ : ℝ) - (c j).t * s j| /
      (c j).width μ) atTop (𝓝 0) := by
    have hu := tendsto_inv_atTop_zero.comp hwtop
    refine tendsto_const_nhds.squeeze' hu (Eventually.of_forall fun j => ?_)
      (Eventually.of_forall fun j => ?_)
    · exact div_nonneg (abs_nonneg _) ((c j).sc_tight_width_pos μ).le
    · change _ ≤ ((c j).width μ)⁻¹
      rw [← one_div]
      exact div_le_div_of_nonneg_right (sc_tight_round_dist _) ((c j).sc_tight_width_pos μ).le
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hK
  rw [Real.sqrt_zero] at hsqrt
  let W (j : ℕ) := R j ^ γ + max 1 (R j ^ β) *
    Real.sqrt (|(⌊(c j).t * s j⌋ : ℝ) - (c j).t * s j| / (c j).width μ)
  have hW : Tendsto W atTop (𝓝 (r ^ γ)) := by
    simpa only [W, Function.comp_apply, mul_zero, add_zero] using hγ.add (hβ.mul hsqrt)
  have hround : Tendsto (fun j => 2 * μ.val (pt2 0 1) / (c j).Q) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, Function.comp_apply, mul_zero] using
      (tendsto_inv_atTop_zero.comp hQtop).const_mul (2 * μ.val (pt2 0 1))
  have hsum : Tendsto (fun j => 9 * C * W j + 2 * μ.val (pt2 0 1) / (c j).Q)
      atTop (𝓝 (9 * C * r ^ γ)) := by
    simpa only [add_zero] using (hW.const_mul (9 * C)).add hround
  have hmargin : 9 * C * r ^ γ < 18 * C * r ^ γ := by
    have hrp := Real.rpow_pos_of_pos (zero_lt_one.trans hr) γ
    nlinarith only [mul_pos hC hrp]
  filter_upwards [hR, hsum.eventually_lt_const hmargin] with j hj hsumj
  let b := c j
  let k := ⌊b.t * s j⌋
  have hs₁ : 1 ≤ s j := by
    by_contra! h
    have he : s j = 0 := by omega
    simp [R, he] at hj
    norm_num at hj
  have hw₀ : 0 ≤ W j := by dsimp only [W]; positivity
  have hv : 3 / x j ≤ 3 := by
    have hx₀ : 0 < x j := zero_lt_one.trans_le (hx j)
    exact (div_le_iff₀ hx₀).mpr (by linarith only [hx j])
  have hv₀ : 0 ≤ 3 / x j := div_nonneg (by norm_num) (zero_le_one.trans (hx j))
  have hm : max (3 / x j) ((3 / x j) ^ 2) ≤ 9 :=
    max_le (hv.trans (by norm_num)) (by nlinarith only [mul_nonneg hv₀ (sub_nonneg.mpr hv), hv])
  have htj := hpair b.n (A j) (x j) b.t b.hn (hA j) (hx j) (ht j) (hreg j)
    0 (s j) k hs₁ (sc_central_round_slope b.t (s j) hs₁ (ht j)) 3 (by norm_num)
  rw [← hQ j] at htj
  have hWj : scTimeFactor ρ ((s j : ℝ) / b.n) +
      max 1 (((s j : ℝ) / b.n) ^ β) * Real.sqrt (|(k : ℝ) - b.t * s j| / b.width μ) = W j := by
    rw [scTimeFactor, ite_eq_right (not_le.mpr hj)]
  change P {ω | C * max (3 / x j) ((3 / x j) ^ 2) *
    (scTimeFactor ρ ((s j : ℝ) / b.n) + max 1 (((s j : ℝ) / b.n) ^ β) *
      Real.sqrt (|(k : ℝ) - b.t * s j| / b.width μ)) * b.Q <
        |(passageTime ω 0 (0 + vtx (s j) k) : ℝ) - s j * slopeCost μ ((k : ℝ) / s j)|} ≤ _ at htj
  rw [hWj, zero_add] at htj
  refine (measure_mono ?_).trans htj
  intro ω hω
  by_contra hgood
  change ¬ (C * max (3 / x j) ((3 / x j) ^ 2) * W j * b.Q <
    |(passageTime ω 0 (vtx (s j) k) : ℝ) - s j * slopeCost μ ((k : ℝ) / s j)|) at hgood
  have hcost := (le_abs_self _).trans (le_of_not_gt hgood)
  have hcenter := sc_central_round_centering b μ (s j) hs₁ (hp j)
  have hcost' : b.reduced μ 0 (vtx (s j) k) (passageTime ω 0 (vtx (s j) k) : ℝ) ≤
      9 * C * W j + 2 * μ.val (pt2 0 1) / b.Q := by
    rw [ScStripFrame.reduced, sub_zero, div_le_iff₀ b.hQ, add_mul, div_mul_cancel₀ _ b.hQ.ne']
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hC.le) hw₀) b.hQ.le
    linarith only [hcost, hcenter, hmul]
  exact (not_lt_of_ge (hcost'.trans hsumj.le)) hω

end FPPLattice
