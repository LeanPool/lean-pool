/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.CorRate.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Lattice.CorRate.Positive
import LeanPool.FPPFluctuations.Lattice.CorRate.Limit
import LeanPool.FPPFluctuations.Lattice.Classical.Paths
import LeanPool.FPPFluctuations.Lattice.Classical.Passage
import LeanPool.FPPFluctuations.Lattice.StrictCmp.HighEdges
import LeanPool.FPPFluctuations.Lattice.CorChart.Coordinates
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.MeanBasic
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.ConcentrationTails
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Geodesics.Basic
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb

/-! Probability of bounded-length witnesses along arbitrarily long multiples of a lattice ray. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

/-- The free cost event with a self-avoiding witness of bounded length. -/
def corTubeShortEvent (z : Vertex 1) (L : ℕ) (b : ℝ) : Set (Config 1) :=
  {ω | ∃ γ : (latticeGraph 1).Walk 0 z, γ.IsPath ∧ γ.length ≤ L ∧ (walkCost ω γ : ℝ) ≤ b}

private theorem corTube_budget_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) {k : ℤ} (hk : |k| ≤ 1) (z : Vertex 1) :
    μ.val (point z) ≤ (3 * weightMean F) * corRadius k z := by
  have hiP := integrable_passageTime_of_exp F hexp P hP
  obtain ⟨b, hb, hi⟩ := hexp
  have hh := IsIIDWeights.integral_passageTime_le hP (integrable_coe_of_exp hb hi) 0 z
  have hmean := le_meanTime (IsIIDWeights.measurePreserving_translate hP)
    hiP hμ z
  have hz : l1Dist 0 z = l1Norm z := by
    change (0 - z.1).natAbs + (∑ i : Fin 1, (0 - z.2 i).natAbs) =
      z.1.natAbs + ∑ i : Fin 1, (z.2 i).natAbs
    simp only [zero_sub, Int.natAbs_neg]
  rw [hz] at hh
  calc
    μ.val (point z) ≤ (l1Norm z : ℝ) * weightMean F := hmean.trans hh
    _ ≤ (3 * corRadius k z : ℝ) * weightMean F :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast cor_l1Norm_le hk z) (weightMean_nonneg F)
    _ = _ := by ring

private theorem corTube_free_lower {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (k : ℤ) (z : {z : Vertex 1 // z ≠ 0}) (a ε : ℝ) (hε : 0 < ε)
    (hp : 0 < P (corFreeEvent 0 z.val (μ.val (point z.val) - a * corRadius k z.val))) :
    ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (Real.exp (-((n : ℝ) * corRadius k z.val) *
        ((corRate P μ k z a).toReal + ε))) ≤
        P (corFreeEvent 0 (n • z.val) ((n : ℝ) * (μ.val (point z.val) - a *
            corRadius k z.val))) := by
  let t := μ.val (point z.val) - a * corRadius k z.val
  let r := (corRate P μ k z a).toReal
  have hlim := (corRate_finite_limit P hP μ k z a hp).2.2
  filter_upwards [hlim.eventually_lt_const (lt_add_of_pos_right r hε),
    eventually_ge_atTop (1 : ℕ)] with n hn hn₁
  have hN : 0 < (n : ℝ) * corRadius k z.val :=
    mul_pos (by exact_mod_cast (show 0 < n by omega)) (by exact_mod_cast corRadius_pos k z.property)
  have hc := (div_lt_iff₀ hN).mp hn
  have hf := corFreeCost_lt_top_of_one P hP z.val t hp n
  apply ENNReal.log_le_log_iff.mp
  rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp]
  apply EReal.neg_le_neg_iff.mp
  change corFreeCost P z.val t n ≤ -((_ : ℝ) : EReal)
  rw [← corFreeCost_coe_toReal P z.val t n hf, ← EReal.coe_neg, EReal.coe_le_coe_iff]
  linarith only [hc, show -(-(↑n * ↑(corRadius k z.val)) * (r + ε)) =
    (r + ε) * (↑n * ↑(corRadius k z.val)) by ring]

private theorem corTube_short_measure {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (h0 : F {0} < ENNReal.ofReal (bondCriticalProb 1)) {c B : ℝ}
    (z : Vertex 1) (L : ℕ) (hb : B ≤ c * L) (hc : 0 ≤ c) :
    P (corFreeEvent 0 z B) ≤ P (corTubeShortEvent z L B) +
      P {ω | ∃ (y : Vertex 1) (γ : (latticeGraph 1).Walk 0 y), γ.IsPath ∧ L ≤ γ.length ∧
        (walkCost ω γ : ℝ) ≤ c * γ.length} := by
  refine (measure_mono_ae ?_).trans (measure_union_le _ _)
  filter_upwards [Infra.Geodesics.ae_exists_isPath_walkCost_eq_passageTime le_rfl F h0 P hP]
    with ω hω hfree
  obtain ⟨γ, hγ, heq⟩ := hω 0 z
  have hcost : (walkCost ω γ : ℝ) ≤ B := by rw [heq]; exact hfree
  by_cases hL : γ.length ≤ L
  · exact Or.inl ⟨γ, hγ, hL, hcost⟩
  · have hl : L ≤ γ.length := le_of_lt (lt_of_not_ge hL)
    exact Or.inr ⟨z, γ, hγ, hl, hcost.trans (hb.trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hl) hc))⟩

/-- Along a ray of bounded rate, Kesten's tail removes long witnesses at arbitrarily small
exponential cost. The length constant and cost bound are uniform over all three charts. -/
theorem corTube_eventually_short (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1))
    (hgap : ∃ c : ℝ, 0 < c ∧ ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F →
      ∀ μ : PtNorm 1, IsTimeConstant P μ → ∀ a b : ℝ,
        ((minWeight F : ℝ) + c) * (|a| + |b|) ≤ μ.val (pt2 a b)) (P : Measure (Config 1))
        [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ (A M : ℝ) (K : ℕ), 0 < A ∧ 0 < M ∧ 0 < K ∧
      ∀ (k : ℤ), |k| ≤ 1 → ∀ (z : {z : Vertex 1 // z ≠ 0}) (a : ℝ), 0 ≤ a → a < A →
        corRate P μ k z a ≤ (1 : EReal) →
        let b : ℝ := μ.val (point z.val) - a * corRadius k z.val
        b ≤ M * corRadius k z.val ∧
          ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ᶠ n : ℕ in atTop,
            ENNReal.ofReal (Real.exp (-((n : ℝ) * corRadius k z.val) *
              ((corRate P μ k z a).toReal + ε))) ≤
              P (corTubeShortEvent (n • z.val) (K * (n * corRadius k z.val)) ((n : ℝ) * b)) := by
  have h0 := hzero
  obtain ⟨c, d, C, hc, hd, hC, htail⟩ :=
    measure_exists_isPath_walkCost_le_mul_length_le F h0
  obtain ⟨A, hA, q, hq, hpos⟩ := corRate_exists_positive_budget F hgap P hP μ hμ
  let M := 3 * weightMean F + 1
  have hM : 0 < M := by linarith only [weightMean_nonneg F]
  obtain ⟨K, hK⟩ := exists_nat_gt (max (M / c) (3 / d))
  have hK₁ : M ≤ c * K := by
    have := (div_lt_iff₀ hc).mp ((le_max_left _ _).trans_lt hK)
    linarith only [this]
  have hK₂ : 3 ≤ d * K := by
    have := (div_lt_iff₀ hd).mp ((le_max_right _ _).trans_lt hK)
    linarith only [this]
  have hK₀ : 0 < K := by
    by_contra! h
    have : K = 0 := by omega
    norm_num [this] at hK₂
  refine ⟨A, M, K, hA, hM, hK₀, ?_⟩
  intro k hk z a ha haA hr b
  have hb : b ≤ M * corRadius k z.val := by
    have hb' := corTube_budget_le F hexp P hP μ hμ hk z.val
    dsimp [b, M]
    nlinarith only [hb', mul_nonneg ha (Nat.cast_nonneg (corRadius k z.val) : (0 : ℝ) ≤ _),
      Nat.cast_nonneg (corRadius k z.val) (α := ℝ)]
  refine ⟨hb, ?_⟩
  intro ε hε
  let r := (corRate P μ k z a).toReal
  have hr₁ : r ≤ 1 := by
    simpa [r] using EReal.toReal_le_toReal hr
      ((EReal.bot_lt_coe 0).trans_le (corRate_nonneg P μ k z a)).ne'
      (show ((1 : ℝ) : EReal) ≠ ⊤ from EReal.coe_ne_top 1)
  have hp : 0 < P (corFreeEvent 0 z.val b) := by
    have := (pos_iff_ne_zero.mpr (pow_ne_zero _ hq.ne') : 0 < q ^ (3 * corRadius k z.val * 1))
    simpa only [one_nsmul, Nat.cast_one, one_mul] using
      this.trans_le (hpos k hk z.val a haA 1)
  have hrad : 0 < (corRadius k z.val : ℝ) := by exact_mod_cast corRadius_pos k z.property
  let N (n : ℕ) : ℝ := (n : ℝ) * corRadius k z.val
  have hN : Tendsto N atTop atTop :=
    (tendsto_mul_const_atTop_of_pos hrad).mpr tendsto_natCast_atTop_atTop
  filter_upwards [corTube_free_lower P hP μ k z a (ε / 2) (by linarith only [hε.1]) hp,
    hN.eventually_ge_atTop (max 0 (max (Real.log C) (Real.log 2 / (ε / 2))))] with n hf hn
  let L := K * (n * corRadius k z.val)
  have hL : (L : ℝ) = K * N n := by simp [L, N]
  have hn₀ : 0 ≤ N n := (le_max_left _ _).trans hn
  have hnC : Real.log C ≤ N n :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hnε : Real.log 2 ≤ N n * (ε / 2) :=
    (div_le_iff₀ (by linarith only [hε.1])).mp
      ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hcheap : (n : ℝ) * b ≤ c * L := by
    rw [hL, ← mul_assoc]
    calc
      (n : ℝ) * b ≤ (n : ℝ) * (M * corRadius k z.val) :=
        mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
      _ = M * N n := by dsimp [N]; ring
      _ ≤ c * (K : ℝ) * N n := mul_le_mul_of_nonneg_right hK₁ hn₀
  have hbad : C * Real.exp (-(d * L)) ≤ Real.exp (-(N n) * (r + ε)) := by
    rw [← Real.exp_log hC, ← Real.exp_add, hL, ← mul_assoc]
    apply Real.exp_le_exp.mpr
    nlinarith only [hnC, mul_le_mul_of_nonneg_right hK₂ hn₀,
      mul_le_mul_of_nonneg_left (show r + ε ≤ 2 by linarith only [hr₁, hε.2]) hn₀]
  have hdouble : 2 * Real.exp (-(N n) * (r + ε)) ≤ Real.exp (-(N n) * (r + ε / 2)) := by
    conv_lhs => rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith only [hnε]
  have hu := (corTube_short_measure P hP h0 (n • z.val) L hcheap hc.le).trans
    (add_le_add_right ((htail P hP 0 L).trans (ENNReal.ofReal_le_ofReal hbad)) _)
  let p := ENNReal.ofReal (Real.exp (-(N n) * (r + ε)))
  have hh : p + p ≤ P (corTubeShortEvent (n • z.val) L ((n : ℝ) * b)) + p := by
    rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]
    exact (ENNReal.ofReal_le_ofReal (by linarith only [hdouble])).trans (hf.trans hu)
  exact (ENNReal.add_le_add_iff_right (ENNReal.ofReal_ne_top)).mp hh

end FPPLattice
