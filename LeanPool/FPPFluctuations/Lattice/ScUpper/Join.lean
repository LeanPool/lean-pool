/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.ScPen.Defs
import LeanPool.FPPFluctuations.Lattice.ScCell.Estimate
import LeanPool.FPPFluctuations.Lattice.ScTightGlobal
import LeanPool.FPPFluctuations.Lattice.Strip.Fields
public import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Translation
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! Joining a minimizing strip pair to the original endpoints. -/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP
open scoped ENNReal

theorem sc_upper_linear_full (c : ScStripFrame) (μ : PtNorm 1) (y : ℤ)
    (ht : c.t = (y : ℝ) / c.n) :
    scLinear μ c.t (c.secant μ) (vtx c.n y) = c.n * slopeCost μ c.t := by
  have hn : (c.n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (zero_lt_one.trans_le c.hn))
  have hy : (y : ℝ) - c.t * c.n = 0 := by rw [ht, div_mul_cancel₀ _ hn, sub_self]
  simp only [scLinear, vtx, Int.cast_natCast, hy, mul_zero, add_zero]

theorem sc_upper_penaltyPair_translate (c : ScStripFrame) (μ : PtNorm 1)
    (o : Vertex 1) (N : ℕ) (φ : Fin 2 → ℝ → ℝ) (ω : Config 1)
    (z : EuclideanSpace ℝ (Fin 2)) (i k : ℤ) :
    c.penaltyPair μ 0 N φ (translate o ω) z i k = c.penaltyPair μ o N φ ω z i k := by
  simp only [ScStripFrame.penaltyPair, ScStripFrame.stripKernel, Prod.fst_zero, zero_add,
    stripTime_translate, add_comm o]
  rw [add_comm (N : ℤ) o.1]

theorem sc_upper_join_le (c : ScStripFrame) (μ : PtNorm 1) (ω : Config 1)
    (o r : Vertex 1) (N : ℕ) (i k : ℤ) (φ : Fin 2 → ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) {a₁ a₂ U : ℝ}
    (h₁ : c.reduced μ 0 (o + vtx 0 i) (passageTime ω 0 (o + vtx 0 i) : ℝ) ≤ a₁)
    (h₂ : c.reduced μ (o + vtx N k) r (passageTime ω (o + vtx N k) r : ℝ) ≤ a₂)
    (hU : c.penaltyPair μ o N φ ω z i k ≤ (U : EReal)) :
    c.reduced μ 0 r (passageTime ω 0 r : ℝ) ≤
      a₁ + a₂ + U - (φ 0 (c.startHeight μ i - z 0) + φ 1 (c.endHeight μ N k - z 1)) := by
  let p := o + vtx 0 i
  let q := o + vtx N k
  let cost := fun u v : Vertex 1 => (passageTime ω u v : ℝ)
  let lin := scLinear μ c.t (c.secant μ)
  let pen := φ 0 (c.startHeight μ i - z 0) + φ 1 (c.endHeight μ N k - z 1)
  have hc : (c.freeKernel μ o N ω i k + pen : ℝ) ≤ U := by
    apply EReal.coe_le_coe_iff.mp
    rw [EReal.coe_add]
    exact (add_le_add_left (c.freeKernel_le_stripKernel μ o N ω i k) _).trans hU
  have ht (u v w : Vertex 1) : cost u w ≤ cost u v + cost v w := by
    exact_mod_cast passageTime_triangle ω u v w
  have hsum : c.reduced μ 0 r (cost 0 r) ≤
      c.reduced μ 0 p (cost 0 p) + c.freeKernel μ o N ω i k + c.reduced μ q r (cost q r) := by
    simp only [ScStripFrame.freeKernel, ScStripFrame.reduced, scCell_linear_sub]
    change (cost 0 r - (lin r - lin 0)) / c.Q ≤
      (cost 0 p - (lin p - lin 0)) / c.Q + (cost p q - (lin q - lin p)) / c.Q +
        (cost q r - (lin r - lin q)) / c.Q
    rw [← add_div, ← add_div, div_le_div_iff_of_pos_right c.hQ]
    linarith only [ht 0 p r, ht p q r]
  linarith only [hsum, h₁, h₂, hc]

private theorem sc_upper_sqrt_ge_abs (lam s : ℝ) :
    |s| ≤ Real.sqrt (lam ^ 2 + s ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

theorem sc_upper_symm_penalty_nonneg (c : ScStripFrame) (μ : PtNorm 1)
    {M : ℝ} (hM : 0 ≤ M) (lam : ℝ) (l : Fin 2) (s : ℝ) :
    0 ≤ c.penalty μ (.symm M) lam l s :=
  mul_nonneg hM (Real.sqrt_nonneg _)

theorem sc_upper_asymm_penalty_correction (c : ScStripFrame) (μ : PtNorm 1)
    {δ : ℝ} (hδ : δ ≤ μ.val (pt2 0 1)) {w : ℝ} (hw : 0 ≤ w)
    (hwidth : c.width μ = w) (lam : ℝ) (s r : ℝ) :
    w / c.Q * (μ.val (pt2 0 1) * |s| - c.secant μ * s) +
      w / c.Q * (μ.val (pt2 0 1) * |r| + c.secant μ * r) ≤
      c.penalty μ (.asymm δ) lam 0 s + c.penalty μ (.asymm δ) lam 1 r +
        (δ * (w / c.Q)) * (|s| + |r|) := by
  have h₀ := mul_le_mul_of_nonneg_left (sc_upper_sqrt_ge_abs lam s) (sub_nonneg.mpr hδ)
  have h₁ := mul_le_mul_of_nonneg_left (sc_upper_sqrt_ge_abs lam r) (sub_nonneg.mpr hδ)
  have h₀' := mul_le_mul_of_nonneg_left h₀ (div_nonneg hw c.hQ.le)
  have h₁' := mul_le_mul_of_nonneg_left h₁ (div_nonneg hw c.hQ.le)
  simp only [ScStripFrame.penalty, scPenAsym, hwidth, ite_true,
    show (1 : Fin 2) ≠ 0 from by decide, ite_false, one_mul, neg_one_mul]
  linarith only [h₀', h₁']

end FPPLattice
