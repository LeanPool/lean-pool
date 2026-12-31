/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorRate.Events
import LeanPool.FPPFluctuations.Lattice.CorChart.Coordinates
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.MeanDefs

/-! Invariance under replacing a lattice representative by a positive multiple. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

theorem corRate_radius_nsmul (k : ℤ) (z : Vertex 1) (m : ℕ) :
    (corRadius k (m • z) : ℝ) = (m : ℝ) * corRadius k z := by
  rw [← corPointRadius_point, point_nsmul, ← corPointRadius_point]
  change max |(m : ℝ) * (point z).fst + (k : ℝ) * ((m : ℝ) * (point z).snd 0)|
      |(m : ℝ) * (point z).snd 0| = _
  rw [show (m : ℝ) * (point z).fst + (k : ℝ) * ((m : ℝ) * (point z).snd 0) =
      (m : ℝ) * ((point z).fst + (k : ℝ) * (point z).snd 0) by ring,
    abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg m), ← mul_max_of_nonneg _ _ (Nat.cast_nonneg
      m)]
  rfl

private theorem corRateTerm_multiple (P : Measure (Config 1)) (μ : PtNorm 1) (k : ℤ)
    (z w : {z : Vertex 1 // z ≠ 0}) (a : ℝ) (n i m : ℕ)
    (hw : w.val = m • z.val) (hi : i + 1 = (n + 1) * m) :
    corRateTerm P μ k w a n = corRateTerm P μ k z a i := by
  have hend : (n + 1) • w.val = (i + 1) • z.val := by rw [hw, smul_smul, hi]
  have hi' : (i + 1 : ℝ) = (n + 1 : ℝ) * m := by exact_mod_cast hi
  simp only [corRateTerm, hend]
  rw [hw, corRate_radius_nsmul, point_nsmul, map_smul_eq_mul, Real.norm_natCast, hi']
  rw [show (n + 1 : ℝ) * ((m : ℝ) * μ.val (point z.val) - a * ((m : ℝ) * corRadius k z.val)) =
      (n + 1 : ℝ) * m * (μ.val (point z.val) - a * corRadius k z.val) by ring, ← mul_assoc]

private theorem corRate_measure_pow_le {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (x : Vertex 1) (t : ℝ) (m : ℕ) :
    P (corFreeEvent 0 x t) ^ m ≤ P (corFreeEvent 0 (m • x) ((m : ℝ) * t)) := by
  induction m with
  | zero =>
    simp [corFreeEvent, passageTime_self]
  | succ m ih =>
    rw [pow_succ]
    have hmul : P (corFreeEvent 0 x t) ^ m * P (corFreeEvent 0 x t) ≤
        P (corFreeEvent 0 (m • x) ((m : ℝ) * t)) * P (corFreeEvent 0 x t) := by
      gcongr
    refine hmul.trans ?_
    simpa only [Nat.succ_eq_add_one, add_nsmul, one_nsmul, Nat.cast_add, Nat.cast_one, add_mul,
      one_mul] using corFreeEvent_measure_mul_le hP (m • x) x ((m : ℝ) * t) t

private theorem corRateTerm_repeat {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (k : ℤ) (z : {z : Vertex 1 // z ≠ 0}) (a : ℝ)
    (n i m : ℕ) (hm : 0 < m) (hi : i + 1 = (n + 1) * m) :
    corRateTerm P μ k z a i ≤ corRateTerm P μ k z a n := by
  let t := μ.val (point z.val) - a * corRadius k z.val
  let D : ℝ := (n + 1 : ℝ) * corRadius k z.val
  have hi' : (i + 1 : ℝ) = (n + 1 : ℝ) * m := by exact_mod_cast hi
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hend : m • ((n + 1) • z.val) = (i + 1) • z.val := by rw [smul_smul, hi, mul_comm]
  have hthreshold : (m : ℝ) * ((n + 1 : ℝ) * t) = (i + 1 : ℝ) * t := by rw [hi']; ring
  have h := ENNReal.log_monotone
    (corRate_measure_pow_le P hP ((n + 1) • z.val) ((n + 1 : ℝ) * t) m)
  rw [hend, hthreshold, ENNReal.log_pow, EReal.mul_comm (m : EReal)] at h
  have hcost : corFreeCost P z.val t (i + 1) ≤
      corFreeCost P z.val t (n + 1) * (m : EReal) := by
    simpa only [corFreeCost, Nat.cast_add, Nat.cast_one, EReal.neg_mul] using
      EReal.neg_le_neg_iff.mpr h
  rw [corRateTerm_eq_freeCost, corRateTerm_eq_freeCost]
  have hden : (((i + 1 : ℝ) * corRadius k z.val : ℝ) : EReal) = (D : EReal) * (m : EReal) := by
    rw [← EReal.coe_natCast, ← EReal.coe_mul, EReal.coe_eq_coe_iff, hi']
    dsimp only [D]
    ring
  have hden₀ : 0 ≤ (((i + 1 : ℝ) * corRadius k z.val : ℝ) : EReal) :=
    EReal.coe_nonneg.mpr (by positivity)
  change corFreeCost P z.val t (i + 1) / _ ≤ corFreeCost P z.val t (n + 1) / (D : EReal)
  refine (EReal.div_le_div_right_of_nonneg hden₀ hcost).trans_eq ?_
  rw [hden, ← EReal.coe_natCast,
    EReal.mul_div_mul_cancel (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
      (fun he => hm' (EReal.coe_eq_coe_iff.mp he))]

theorem corRate_eq_of_nsmul (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (k : ℤ) (z : {z : Vertex 1 // z ≠ 0})
    (m : ℕ+) (w : {w : Vertex 1 // w ≠ 0}) (hw : w.val = m.val • z.val) (a : ℝ) :
    corRate P μ k w a = corRate P μ k z a := by
  have hex (n : ℕ) : ∃ i : ℕ, i + 1 = (n + 1) * m.val := by
    obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le'
      (show 1 ≤ (n + 1) * m.val from Nat.mul_pos (Nat.succ_pos n) m.pos)
    exact ⟨i, hi.symm⟩
  unfold corRate
  apply le_antisymm
  · apply le_iInf
    intro n
    obtain ⟨i, hi⟩ := hex n
    exact (iInf_le _ n).trans ((corRateTerm_multiple P μ k z w a n i m.val hw hi).le.trans
      (corRateTerm_repeat P hP μ k z a n i m.val m.pos hi))
  · apply le_iInf
    intro n
    obtain ⟨i, hi⟩ := hex n
    rw [corRateTerm_multiple P μ k z w a n i m.val hw hi]
    exact iInf_le _ i

end FPPLattice
