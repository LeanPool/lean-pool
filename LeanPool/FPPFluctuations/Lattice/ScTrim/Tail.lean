/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Defs
public import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Weights.AssumptionW
import LeanPool.FPPFluctuations.Lattice.Classical.Passage
import LeanPool.FPPFluctuations.Lattice.ApGeom.AngleChart
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Lattice
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Simultaneous lower bounds for free passage along the two faces of a polynomial box. -/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP MeasureTheory Set
open scoped NNReal ENNReal BigOperators Finset

private theorem sc_trim_vertical_point_sub (o : Vertex 1) (k i j : ℤ) :
    point (o + vtx k j) - point (o + vtx k i) = ((j : ℝ) - i) • pt2 0 1 := by
  rw [apGeom_pt2_smul, mul_zero, mul_one, ← point_sub, add_sub_add_left_eq_sub]
  apply WithLp.ofLp_injective
  apply Prod.ext
  · change ((k - k : ℤ) : ℝ) = 0
    simp
  · apply PiLp.ext
    intro l
    exact Int.cast_sub j i

private theorem sc_trim_vertical_norm (o : Vertex 1) (k i j : ℤ) :
    ‖point (o + vtx k j) - point (o + vtx k i)‖ = |(j : ℝ) - i| := by
  rw [sc_trim_vertical_point_sub, norm_smul, Real.norm_eq_abs, apGeom_pt2_norm]
  norm_num

private theorem sc_trim_scale_le {A κ r v : ℝ} (hA : 0 ≤ A) (hκ : 0 < κ)
    (hr : 0 ≤ r) (hv : 0 ≤ v) :
    A * (Real.sqrt (r * v) + v) ≤ κ * r + (A + κ * (A / κ) ^ 2) * v := by
  have he : κ * (A / κ) = A := by field_simp
  have hs := sq_nonneg (Real.sqrt r - A / κ * Real.sqrt v)
  rw [sub_sq, Real.sq_sqrt hr, mul_pow, Real.sq_sqrt hv] at hs
  have h := mul_nonneg hκ.le hs
  have hp := mul_nonneg (mul_nonneg hA (Real.sqrt_nonneg r)) (Real.sqrt_nonneg v)
  rw [Real.sqrt_mul hr]
  linear_combination h + hp - 2 * Real.sqrt r * Real.sqrt v * he

private theorem sc_trim_measure_face_pair_le
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hW : AssumptionW 1 F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (o : Vertex 1) (k i j : ℤ) (v : ℝ), 1 ≤ v →
      P {ω | (passageTime ω (o + vtx k i) (o + vtx k j) : ℝ) <
        (μ.val (pt2 0 1) - κ) * |(j : ℝ) - i| - B * v} ≤
        ENNReal.ofReal (Real.exp (-v)) := by
  obtain ⟨A, hA, hconc⟩ := measure_abs_passageTime_sub_integral_gt_le F hW
  obtain ⟨_, _, hmean⟩ := integral_passageTime_sub_timeConstant_bounds F hW
  let B := A + κ * (A / κ) ^ 2
  have hB : 0 < B := add_pos_of_pos_of_nonneg hA (mul_nonneg hκ.le (sq_nonneg _))
  refine ⟨B, hB, fun o k i j v hv => ?_⟩
  by_cases hij : i = j
  · subst j
    have hs : {ω | (passageTime ω (o + vtx k i) (o + vtx k i) : ℝ) <
        (μ.val (pt2 0 1) - κ) * |(i : ℝ) - i| - B * v} = ∅ := by
      ext ω
      simp only [sub_self, abs_zero, mul_zero, zero_sub, mem_ofPred_eq, mem_empty_iff_false,
        iff_false]
      exact not_lt_of_ge ((neg_nonpos.mpr (mul_nonneg hB.le (by linarith))).trans
        (NNReal.coe_nonneg _))
    rw [hs, measure_empty]
    exact zero_le
  · let x := o + vtx k i
    let y := o + vtx k j
    have hxy : x ≠ y := by
      intro h
      apply hij
      exact add_left_cancel (congrArg (fun z : Vertex 1 => z.2 0) h :
        o.2 0 + i = o.2 0 + j)
    have hm := (hmean P hP μ hμ x y hxy).1
    rw [show point y - point x = _ from sc_trim_vertical_point_sub o k i j,
      map_smul_eq_mul, Real.norm_eq_abs, mul_comm] at hm
    have hd := sc_trim_scale_le hA.le hκ (abs_nonneg ((j : ℝ) - i)) (by linarith : 0 ≤ v)
    refine (measure_mono ?_).trans (hconc P hP x y hxy v hv)
    intro ω hω
    change (passageTime ω x y : ℝ) < _ at hω
    change A * (Real.sqrt (‖point y - point x‖ * v) + v) <
      |(passageTime ω x y : ℝ) - _|
    rw [show ‖point y - point x‖ = _ from sc_trim_vertical_norm o k i j, lt_abs]
    exact Or.inr (by linarith only [hm, hd, hω])

private theorem sc_trim_log_ge_one {X : ℝ} (hX : 3 ≤ X) : 1 ≤ Real.log X := by
  have h := Real.le_log_one_add_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)
  have h₃ : 1 ≤ Real.log 3 := by norm_num at h ⊢; exact h
  exact h₃.trans (Real.log_le_log (by norm_num) hX)

private theorem sc_trim_face_card_le (n D N : ℕ) (hn : 1 ≤ n) :
    let R : ℤ := ((2 + n : ℕ) ^ D : ℕ)
    let I := Finset.Icc (-R) R
    let J := ({0, (N : ℤ)} : Finset ℤ) ×ˢ (I ×ˢ I)
    (J.card : ℝ) ≤ (2 + (n : ℝ)) ^ (2 * D + 3) := by
  intro R I J
  let X : ℝ := 2 + n
  have hX : 3 ≤ X := by dsimp [X]; exact_mod_cast (show 3 ≤ 2 + n by omega)
  have hR : (R : ℝ) = X ^ D :=
    (Int.cast_natCast (R := ℝ) ((2 + n) ^ D)).trans (by simp [X])
  have hR₀ : 0 ≤ R := Int.natCast_nonneg _
  have hR₁ : 1 ≤ X ^ D := one_le_pow₀ (by linarith)
  have hI : (I.card : ℝ) = 2 * X ^ D + 1 := by
    have hIC : (I.card : ℤ) = 2 * R + 1 := by
      change ((Finset.Icc (-R) R).card : ℤ) = _
      rw [Int.card_Icc_of_le (a := -R) (b := R) (by omega)]
      omega
    have hh := congrArg (fun z : ℤ => (z : ℝ)) hIC
    push_cast at hh
    rwa [hR] at hh
  have hJ : (({0, (N : ℤ)} : Finset ℤ).card : ℝ) ≤ 2 := by
    exact_mod_cast (Finset.card_insert_le (s := ({(N : ℤ)} : Finset ℤ)) 0).trans_eq (by simp)
  change (J.card : ℝ) ≤ X ^ (2 * D + 3)
  dsimp only [J]
  rw [Finset.card_product, Finset.card_product]
  push_cast
  calc
    _ ≤ 2 * (3 * X ^ D * (3 * X ^ D)) := by
      have hI' : (I.card : ℝ) ≤ 3 * X ^ D := by linarith only [hI, hR₁]
      gcongr
    _ = 18 * (X ^ D) ^ 2 := by ring
    _ ≤ X ^ 3 * (X ^ D) ^ 2 := by
      have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hX 3
      norm_num at hp
      gcongr
      linarith only [hp]
    _ = X ^ (2 * D + 3) := by rw [← pow_mul, ← pow_add]; congr 1; omega

/-- All same-face pairs with transverse coordinates in the box satisfy the
lower passage-time bound outside an event of measure at most `(2+n)⁻¹`. -/
theorem sc_trim_measure_face_failure_le
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hW : AssumptionW 1 F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (κ : ℝ) (hκ : 0 < κ) (D : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (o : Vertex 1) (N : ℕ),
      P {ω | ∃ (k i j : ℤ), (k = 0 ∨ k = (N : ℤ)) ∧
        |(i : ℝ)| ≤ (2 + (n : ℝ)) ^ D ∧ |(j : ℝ)| ≤ (2 + (n : ℝ)) ^ D ∧
        (passageTime ω (o + vtx k i) (o + vtx k j) : ℝ) <
          (μ.val (pt2 0 1) - κ) * |(j : ℝ) - i| - K * Real.log (2 + n) ^ 2} ≤
      ENNReal.ofReal ((2 + n)⁻¹) := by
  classical
  obtain ⟨B, hB, hpair⟩ := sc_trim_measure_face_pair_le F hW P hP μ hμ hκ
  let L : ℕ := 2 * D + 4
  let K := B * (L : ℝ)
  have hL : 1 ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by dsimp [L]; omega)
  refine ⟨K, mul_pos hB (zero_lt_one.trans_le hL), fun n hn o N => ?_⟩
  let X : ℝ := 2 + n
  have hX : 3 ≤ X := by dsimp [X]; exact_mod_cast (show 3 ≤ 2 + n by omega)
  have hX₀ : 0 < X := by linarith
  have hlog := sc_trim_log_ge_one hX
  let v : ℝ := (L : ℝ) * Real.log X
  have hv : 1 ≤ v := by
    calc 1 = 1 * 1 := by norm_num
      _ ≤ v := mul_le_mul hL hlog zero_le_one (by linarith)
  have hallow : B * v ≤ K * Real.log X ^ 2 := by
    rw [show B * v = K * Real.log X by simp only [v, K, mul_assoc]]
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ hlog (by decide : 2 ≠ 0))
      (mul_nonneg hB.le (by linarith))
  let R : ℤ := ((2 + n : ℕ) ^ D : ℕ)
  let I := Finset.Icc (-R) R
  let J := ({0, (N : ℤ)} : Finset ℤ) ×ˢ (I ×ˢ I)
  let E (p : ℤ × ℤ × ℤ) : Set (Config 1) :=
    {ω | (passageTime ω (o + vtx p.1 p.2.1) (o + vtx p.1 p.2.2) : ℝ) <
      (μ.val (pt2 0 1) - κ) * |(p.2.2 : ℝ) - p.2.1| - B * v}
  have hR : (R : ℝ) = X ^ D :=
    (Int.cast_natCast (R := ℝ) ((2 + n) ^ D)).trans (by simp [X])
  have hmem {i : ℤ} (hi : |(i : ℝ)| ≤ X ^ D) : i ∈ I := by
    rw [← hR, abs_le] at hi
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2⟩
  refine ((measure_mono ?_).trans ((measure_biUnion_finset_le J E).trans
    (Finset.sum_le_sum (fun p _ => hpair o p.1 p.2.1 p.2.2 v hv)))).trans ?_
  · rintro ω ⟨k, i, j, hk, hi, hj, hω⟩
    refine mem_iUnion₂.mpr ⟨(k, i, j), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨by simpa only [Finset.mem_insert, Finset.mem_singleton] using
    hk,
        Finset.mem_product.mpr ⟨hmem hi, hmem hj⟩⟩
    · exact hω.trans_le (sub_le_sub_left hallow _)
  · rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast]
    refine (mul_le_mul_left (ENNReal.ofReal_le_ofReal (sc_trim_face_card_le n D N hn)) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    change X ^ (2 * D + 3) * Real.exp (-v) ≤ X⁻¹
    rw [Real.exp_neg, show v = (L : ℝ) * Real.log X from rfl, Real.exp_natCast_mul,
      Real.exp_log hX₀, show L = (2 * D + 3) + 1 by dsimp [L], pow_succ X (2 * D + 3), mul_inv, ←
      mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hX₀.ne'), one_mul]

end FPPLattice
