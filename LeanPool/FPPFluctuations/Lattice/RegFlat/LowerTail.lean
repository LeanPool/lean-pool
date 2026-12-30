/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.RegFlat.Defs
public import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Weights.AssumptionW
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Lattice.RegFlat.Geometry
import LeanPool.FPPFluctuations.Lattice.Classical.Passage
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Uniform coercive lower bound with an exponential failure probability

The ordinary free-time concentration bound is applied with parameter proportional
to the sum of strip width, terminal displacement and excess. The resulting
estimates sum over all integer terminal heights.
-/

public section

open MeasureTheory CurvatureVariance Set
open scoped NNReal ENNReal

namespace FPPLattice

private theorem reg_summable_exp_height (x : ℤ) {δ : ℝ} (hδ : 0 < δ) :
    Summable fun y : ℤ => Real.exp (-δ * |(y : ℝ) - x|) := by
  have hn : Summable fun n : ℕ => Real.exp (n * (-δ)) :=
    Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr hδ)
  have hz : Summable fun z : ℤ => Real.exp (-δ * |(z : ℝ)|) := by
    refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
    · refine hn.congr fun n => ?_
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), mul_comm]
    · refine hn.congr fun n => ?_
      rw [Int.cast_neg, abs_neg, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n),
        mul_comm]
  refine ((Equiv.subRight x).summable_iff.mpr hz).congr fun y => ?_
  change Real.exp (-δ * |((y - x : ℤ) : ℝ)|) = _
  rw [Int.cast_sub]

private theorem reg_concentration_scale {C α : ℝ} (hC : 0 < C) (hα : 0 < α) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {R r : ℝ}, 0 ≤ r → r ≤ R →
      C * (Real.sqrt (r * (δ * R)) + δ * R) ≤ α * R := by
  let d := min 1 (α / (2 * C))
  have hd : 0 < d := lt_min one_pos (div_pos hα (by positivity))
  have hd₁ : d ≤ 1 := min_le_left _ _
  have hdα : 2 * C * d ≤ α := by
    have hh := (le_div_iff₀ (show 0 < 2 * C by positivity)).mp (min_le_right 1 (α / (2 * C)))
    linarith only [hh, mul_comm d (2 * C)]
  refine ⟨d ^ 2, by positivity, ?_⟩
  intro R r hr hrR
  have hR := hr.trans hrR
  have hroot : Real.sqrt (r * (d ^ 2 * R)) ≤ d * R := by
    rw [← Real.sqrt_sq (mul_nonneg hd.le hR)]
    apply Real.sqrt_le_sqrt
    nlinarith only [mul_le_mul_of_nonneg_right hrR (show 0 ≤ d ^ 2 * R by positivity)]
  have hdd : d ^ 2 ≤ d := by nlinarith only [mul_nonneg hd.le (sub_nonneg.mpr hd₁)]
  calc
    _ ≤ C * (d * R + d ^ 2 * R) := by gcongr
    _ = C * (d + d ^ 2) * R := by ring
    _ ≤ α * R := by
      have hh := mul_le_mul_of_nonneg_left hdd hC.le
      exact mul_le_mul_of_nonneg_right (show C * (d + d ^ 2) ≤ α by nlinarith only [hdα, hh]) hR

/-- At fixed width the reduced costs admit a simultaneous affine lower bound
in the terminal displacement, except on an event with exponential tail. -/
theorem reg_measure_exists_stripCost_lt_coercive (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hW : AssumptionW 1 F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (t b κ : ℝ) (hκ : 0 < κ) (hb : |b| ≤ μ.val (pt2 0 1) - κ)
    (a a' x : ℤ) (ha : 2 ≤ |a' - a|) :
    ∃ B A δ : ℝ, 0 ≤ B ∧ 0 < A ∧ 0 < δ ∧
      ∀ u : ℝ, 0 ≤ u →
        P {ω | ∃ y : ℤ, regStripCost μ t b a a' x y ω <
          ((κ / 2 * |(y : ℝ) - x| - (B + u) : ℝ) : EReal)} ≤
            ENNReal.ofReal (A * Real.exp (-δ * u)) := by
  obtain ⟨C, hC, htail⟩ := measure_abs_passageTime_sub_integral_gt_le F hW
  obtain ⟨_, _, hmean⟩ := integral_passageTime_sub_timeConstant_bounds F hW
  let α := min κ 1 / 2
  have hα : 0 < α := half_pos (lt_min hκ one_pos)
  have hακ : α ≤ κ / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hα₁ : α ≤ 1 := by dsimp [α]; linarith [min_le_right κ (1 : ℝ)]
  obtain ⟨δ, hδ, hscale⟩ := reg_concentration_scale hC hα
  let w := |(a' : ℝ) - a|
  let K := μ.val (pt2 1 0) + |slopeCost μ t - b * t|
  let B := (K + α) * w + α / δ
  have hB : 0 ≤ B := by
    dsimp [B, K, w]
    have := apply_nonneg μ.val (pt2 1 0)
    positivity
  let g (y : ℤ) := Real.exp (-δ * |(y : ℝ) - x|)
  let A := ∑' y : ℤ, g y
  have hg (y : ℤ) : 0 < g y := Real.exp_pos _
  have hgS : Summable g := reg_summable_exp_height x hδ
  have hA : 0 < A := (hg x).trans_le (hgS.le_tsum x fun y _ => (hg y).le)
  refine ⟨B, A, δ, hB, hA, hδ, fun u hu => ?_⟩
  let E (y : ℤ) := {ω | regStripCost μ t b a a' x y ω <
    ((κ / 2 * |(y : ℝ) - x| - (B + u) : ℝ) : EReal)}
  have hp (y : ℤ) : P (E y) ≤ ENNReal.ofReal (g y * Real.exp (-δ * u)) := by
    let r := ‖point (vtx a' y) - point (vtx a x)‖
    let z := |(y : ℝ) - x|
    let R := w + z + u + 1 / δ
    have hw : 0 ≤ w := abs_nonneg _
    have hz : 0 ≤ z := abs_nonneg _
    have hR : 0 ≤ R := by dsimp [R]; positivity
    have hr : r ≤ R := (reg_vtx_norm_sub_le a a' x y).trans (by
      change w + z ≤ w + z + u + 1 / δ
      linarith only [hu, one_div_nonneg.mpr hδ.le])
    have hv : 1 ≤ δ * R := by
      calc
        1 = δ * (1 / δ) := by field_simp
        _ ≤ _ :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity : 0 ≤ w + z + u)) hδ.le
    have hxy : vtx a x ≠ vtx a' y := by
      intro he
      have hh : a = a' := congrArg Prod.fst he
      subst a'
      norm_num at ha
    have hlo := (hmean P hP μ hμ _ _ hxy).1
    have hgeom := reg_timeConstant_sub_charge_ge μ t b κ hb a a' x y
    have hαR : α * R ≤ κ / 2 * z + (B + u) - K * w := by
      dsimp [R, B]
      nlinarith only [mul_le_mul_of_nonneg_right hακ hz, mul_le_mul_of_nonneg_right hα₁ hu,
        show α * (1 / δ) = α / δ by ring]
    refine ((measure_mono ?_).trans (htail P hP _ _ hxy (δ * R) hv)).trans ?_
    · intro ω hω
      change regStripCost μ t b a a' x y ω <
        ((κ / 2 * z - (B + u) : ℝ) : EReal) at hω
      rw [regStripCost_eq_coe μ t b ha, EReal.coe_lt_coe_iff] at hω
      have hfree := reg_free_le_strip_real ha x y ω
      have hdev : α * R < -((passageTime ω (vtx a x) (vtx a' y) : ℝ) -
          ∫ ω', (passageTime ω' (vtx a x) (vtx a' y) : ℝ) ∂P) := by
        change κ * z - K * w ≤ _ at hgeom
        linarith only [hlo, hgeom, hαR, hω, hfree]
      exact (hscale (norm_nonneg _) hr).trans_lt (hdev.trans_le (neg_le_abs _))
    · apply ENNReal.ofReal_le_ofReal
      dsimp [g, z]
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      dsimp [R, z]
      nlinarith only [mul_nonneg hδ.le hw, mul_nonneg hδ.le (one_div_nonneg.mpr hδ.le)]
  calc
    _ = P (⋃ y : ℤ, E y) := by rw [Set.ofPred_exists]
    _ ≤ ∑' y : ℤ, P (E y) := measure_iUnion_le _
    _ ≤ ∑' y : ℤ, ENNReal.ofReal (g y * Real.exp (-δ * u)) := tsum_le_tsum hp
    _ = ENNReal.ofReal (A * Real.exp (-δ * u)) := by
      simp only [ENNReal.ofReal_mul (hg _).le, ENNReal.tsum_mul_right]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun y => (hg y).le) hgS,
        ← ENNReal.ofReal_mul (tsum_nonneg fun y => (hg y).le)]

end FPPLattice
