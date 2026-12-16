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
public import LeanPool.FPPFluctuations.Lattice.PowTree.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Lattice.PowTree.FarGap
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import LeanPool.FPPFluctuations.Lattice.PowTree.Tangent
import LeanPool.FPPFluctuations.Lattice.PowPinCore.LowerTail
import LeanPool.FPPFluctuations.Lattice.PowTest.FreeTail
import LeanPool.FPPFluctuations.Lattice.ThmD
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! Free lower tails for all terminal displacements farther than one quarter of
the longitudinal distance, including the unbounded range of heights. -/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

private theorem powTree_summable_exp_height {δ : ℝ} (hδ : 0 < δ) :
    Summable fun y : ℤ => Real.exp (-(δ * |(y : ℝ)|)) := by
  have hn : Summable fun n : ℕ => Real.exp (n * (-δ)) :=
    Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr hδ)
  refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
  · refine hn.congr fun n => ?_
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    ring_nf
  · refine hn.congr fun n => ?_
    rw [Int.cast_neg, abs_neg, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    ring_nf

theorem powTree_exists_far_bad_event
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ (n : ℕ), N ≤ n → ∀ t : ℝ, |t| ≤ 3 / 2 →
      DifferentiableAt ℝ (slopeCost μ) t → ∀ k : ℤ,
      ∃ B : Set (Config 1), MeasurableSet B ∧ P.real B ≤ (n : ℝ) ^ (-5 : ℝ) ∧
        ∀ ω ∉ B, ∀ y : ℤ, (n : ℝ) / 4 < |(y : ℝ) - k - n * t| →
          powTangent μ t (point (vtx n y) - point (vtx 0 k)) ≤
            (passageTime ω (vtx 0 k) (vtx n y) : ℝ) := by
  obtain ⟨l, hl, hgap⟩ := powTree_exists_far_tangent_gap μ
    (strictConvex_timeConstant_of_atom_lt_half F hexp hatom P hP μ hμ)
  obtain ⟨c, R, hc, hR, htail⟩ :=
    pow_measure_free_pair_bad F (assumptionW_of_atom_lt_half F hexp hatom)
  let δ := min 1 (Real.sqrt l)
  have hδ : 0 < δ := lt_min one_pos (Real.sqrt_pos.mpr hl)
  have hδ₁ : δ ≤ 1 := min_le_left ..
  have hδ₂ : δ ^ 2 ≤ l := (pow_le_pow_left₀ hδ.le (min_le_right ..) 2).trans_eq (Real.sq_sqrt hl.le)
  let γ := c * δ ^ 4
  have hγ : 0 < γ := by dsimp [γ]; positivity
  let W (j : ℤ) := Real.exp (-(γ * |(j : ℝ)|))
  have hW : Summable W := powTree_summable_exp_height hγ
  let A := ∑' j, W j
  have hA : 0 ≤ A := tsum_nonneg fun _ => Real.exp_nonneg _
  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 10 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp tendsto_natCast_atTop_atTop
  have hsmall : ∀ᶠ n : ℕ in atTop, Real.exp (-(γ * n)) * A ≤ (n : ℝ) ^ (-5 : ℝ) := by
    have h := (isLittleO_exp_neg_mul_rpow_atTop hγ (-5)).comp_tendsto
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have hnorm := h.bound (show 0 < (max A 1)⁻¹ by positivity)
    filter_upwards [hnorm] with n hn
    simp only [Function.comp_apply, Real.norm_of_nonneg (Real.exp_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _), neg_mul] at hn
    have hA' : A ≤ max A 1 := le_max_left ..
    calc
      _ ≤ Real.exp (-(γ * n)) * max A 1 := mul_le_mul_of_nonneg_left hA' (Real.exp_nonneg _)
      _ ≤ ((max A 1)⁻¹ * (n : ℝ) ^ (-5 : ℝ)) * max A 1 :=
        mul_le_mul_of_nonneg_right hn (hA.trans hA')
      _ = _ := by field_simp
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hsmall.and
    ((hpow.eventually_ge_atTop δ⁻¹).and
      ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop R)))
  refine ⟨max N 2, le_max_right .., ?_⟩
  intro n hn t ht hdiff k
  have hn₂ : 2 ≤ n := (le_max_right ..).trans hn
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨hsmalln, hδn, hRn⟩ := hN n ((le_max_left ..).trans hn)
  let r (j : ℤ) := (n : ℝ) + |(j : ℝ)|
  let x := vtx 0 k
  let z (j : ℤ) := vtx n (k + j)
  let D (j : ℤ) : Set (Config 1) :=
    {ω | δ ^ 2 * r j < |(passageTime ω x (z j) : ℝ) - μ.1 (point (z j) - point x)|}
  let B := ⋃ j : ℤ, D j
  have hD (j : ℤ) : MeasurableSet (D j) :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp
      (((continuous_subtype_val : Continuous ((↑) : ℝ≥0 → ℝ)).measurable.comp
        (measurable_passageTime x (z j))).sub_const _))
  have hDprob (j : ℤ) : P (D j) ≤ ENNReal.ofReal (Real.exp (-(γ * n)) * W j) := by
    have hr : (n : ℝ) ≤ r j := le_add_of_nonneg_right (abs_nonneg _)
    have hδn' : (n : ℝ) ^ (-1 / 10 : ℝ) ≤ δ := by
      rw [show (-1 / 10 : ℝ) = -(1 / 10) by ring, Real.rpow_neg hn₀.le]
      exact (inv_le_comm₀ (Real.rpow_pos_of_pos hn₀ _) hδ).mpr hδn
    have hδr : r j ^ (-1 / 10 : ℝ) ≤ δ :=
      (Real.rpow_le_rpow_of_nonpos hn₀ hr (by norm_num)).trans hδn'
    have hdist : ‖point (z j) - point x‖ ≤ 8 * r j := by
      have hh := pow_point_vtx_sub (n : ℤ) j k
      change point (z j) - point x = _ at hh
      rw [hh, Int.cast_natCast]
      have h := pow_norm_pt2_le (n : ℝ) (j : ℝ)
      rw [abs_of_nonneg hn₀.le] at h
      exact h.trans (le_mul_of_one_le_left (hn₀.le.trans hr) (by norm_num))
    have hh := htail P hP μ hμ (r j) δ (hRn.trans hr) hδr hδ₁ x (z j) hdist
    change P (D j) ≤ _ at hh
    dsimp only [γ, r, W] at hh ⊢
    rw [← Real.exp_add, show -(c * δ ^ 4 * (n : ℝ)) + -(c * δ ^ 4 * |(j : ℝ)|) =
      -(c * δ ^ 4 * (n + |(j : ℝ)|)) by ring]
    exact hh
  have hB : MeasurableSet B := MeasurableSet.iUnion hD
  have hB' : P B ≤ ENNReal.ofReal (Real.exp (-(γ * n)) * A) := by
    calc
      _ ≤ ∑' j, P (D j) := measure_iUnion_le D
      _ ≤ ∑' j, ENNReal.ofReal (Real.exp (-(γ * n)) * W j) := tsum_le_tsum hDprob
      _ = _ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (hW.mul_left _), tsum_mul_left]
  refine ⟨B, hB, ?_, ?_⟩
  · have h := (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top P _) (by positivity)).mp hB'
    exact h.trans hsmalln
  · intro ω hω y hy
    let j := y - k
    have hy' : z j = vtx n y := by dsimp [z, j]; rw [add_sub_cancel]
    have hno : ω ∉ D j := fun hj => hω (Set.mem_iUnion.mpr ⟨j, hj⟩)
    have hh : |(passageTime ω x (z j) : ℝ) - μ.1 (point (z j) - point x)| ≤ δ ^ 2 * r j :=
      le_of_not_gt hno
    have he := pow_point_vtx_sub (n : ℤ) j k
    change point (z j) - point x = _ at he
    rw [Int.cast_natCast] at he
    have hfar : (n : ℝ) / 4 ≤ |(j : ℝ) - t * n| := by
      dsimp [j]
      rw [Int.cast_sub, mul_comm t]
      exact hy.le
    have hs := hgap ht hdiff hn₀.le hfar
    have hg : powTangent μ t (point (z j) - point x) + δ ^ 2 * r j ≤ μ.1 (point (z j) - point x) :=
      by
      rw [he]
      have hr : 0 ≤ r j := by dsimp [r]; positivity
      have h := mul_le_mul_of_nonneg_right hδ₂ hr
      rw [abs_of_nonneg hn₀.le] at hs
      exact (add_le_add_right h _).trans hs
    rw [← hy']
    linarith only [hg, (abs_le.mp hh).1]

end FPPLattice
