/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Strip.Defs
import LeanPool.FPPFluctuations.Top.LatticeCount
import LeanPool.FPPFluctuations.Tube.Geometry
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Labels.Geometry
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.Ring

/-! # Lattice counts and summable bounds uniform in the source height -/

public section

open IsotropicVariance IsotropicVariance.Paper Set Filter
open scoped ENNReal

namespace FPPFluctuations.BoundJ

open Strip Tube

private theorem floor_height_dist_le (a : ℝ) :
    dist (pt 0 a) (label (0, ⌊a⌋)) ≤ 1 := by
  simp only [label, Int.cast_zero]
  rw [tube_dist_same_lon, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le a))]
  linarith only [Int.lt_floor_add_one a]

/-- A disk about the initial source has at most quadratically many labels. -/
theorem boundary_ncard_near_le (a r : ℝ) (hr : 0 ≤ r) :
    {p : ℤ × ℤ | dist (label p) (pt 0 a) ≤ r}.Finite ∧
      (({p : ℤ × ℤ | dist (label p) (pt 0 a) ≤ r}).ncard : ℝ) ≤ (2 * r + 5) ^ 2 := by
  convert top_ncard_le_of_dist_label_le (p := (0, ⌊a⌋)) (R := r + 1)
    (S := {p | dist (label p) (pt 0 a) ≤ r}) (by positivity) (fun p hp =>
      (dist_triangle _ (pt 0 a) _).trans (add_le_add hp (floor_height_dist_le a))) using 1
  ring_nf

private theorem boundary_sum_exp_decay (c σ : ℝ) (hc : 0 < c) (hσ : 0 < σ) :
    ∃ R : ℝ, ∀ d : ℝ, R ≤ d → 1 ≤ d →
      Real.exp (-(c * d ^ σ)) ≤ 1 / d ^ (4 : ℕ) := by
  have hpower : Tendsto (fun d : ℝ => d ^ σ) atTop atTop := tendsto_rpow_atTop hσ
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (4 / σ) c hc).comp hpower
  obtain ⟨R, hR⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨R, fun d hd h1 => ?_⟩
  have hpos : 0 < d := zero_lt_one.trans_le h1
  have h := hR d hd
  change (d ^ σ) ^ (4 / σ) * Real.exp (-c * d ^ σ) < 1 at h
  rw [← Real.rpow_mul hpos.le, show σ * (4 / σ) = 4 by field_simp,
    show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, neg_mul] at h
  exact (le_div_iff₀ (pow_pos hpos 4)).2 (by simpa only [mul_comm] using h.le)

private noncomputable def boundaryWeight (k : ℤ) : ℝ := 1 / |(k : ℝ) + 1 / 2| ^ (2 : ℕ)

private theorem boundaryWeight_nonneg (k : ℤ) : 0 ≤ boundaryWeight k := by
  unfold boundaryWeight
  positivity

private theorem boundaryWeight_summable : Summable boundaryWeight := by
  unfold boundaryWeight
  simp_rw [← Real.rpow_natCast]
  exact (Real.summable_one_div_int_add_rpow (1 / 2) 2).2 (by norm_num)

private theorem boundaryWeight_mul_le (a : ℝ) (p : ℤ × ℤ)
    (hd : 1 ≤ dist (label p) (pt 0 a)) :
    1 / dist (label p) (pt 0 a) ^ (4 : ℕ) ≤
      81 * boundaryWeight p.1 * boundaryWeight (p.2 - ⌊a⌋) := by
  let d := dist (label p) (pt 0 a)
  have h1 : |(p.1 : ℝ)| ≤ d := by
    apply (pow_le_pow_iff_left₀ (abs_nonneg _) dist_nonneg two_ne_zero).mp
    rw [sq_abs, Proofs.Labels.dist_sq_eq_lon_tr]
    change (p.1 : ℝ) ^ 2 ≤ ((p.1 : ℝ) - 0) ^ 2 + _
    rw [sub_zero]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have h2 : |(p.2 : ℝ) - a| ≤ d := by
    have ht := Proofs.Labels.abs_tr_sub_le_dist (label p) (pt 0 a) 0
    change |trv (pt p.1 p.2) - trv (pt 0 a)| ≤ d at ht
    simpa only [tube_trv_pt] using ht
  have ht : |a - (⌊a⌋ : ℝ) + 1 / 2| ≤ 3 / 2 := by
    apply abs_le.mpr
    constructor <;> linarith only [Int.floor_le a, Int.lt_floor_add_one a]
  have hbound (k : ℤ) (hx : |(k : ℝ) + 1 / 2| ≤ 3 * d) :
      1 / (3 * d) ^ (2 : ℕ) ≤ boundaryWeight k := by
    have hk : (k : ℝ) + 1 / 2 ≠ 0 := by
      intro he
      have h : (2 : ℝ) * (k : ℝ) = -1 := by linarith only [he]
      have h' : (2 : ℤ) * k = -1 := by exact_mod_cast h
      omega
    exact one_div_le_one_div_of_le (pow_pos (abs_pos.mpr hk) _)
      (pow_le_pow_left₀ (abs_nonneg _) hx _)
  have hA : |(p.1 : ℝ) + 1 / 2| ≤ 3 * d :=
    (abs_add_le ..).trans (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith only [h1,
      hd])
  have hB : |((p.2 - ⌊a⌋ : ℤ) : ℝ) + 1 / 2| ≤ 3 * d := by
    rw [Int.cast_sub, show (p.2 : ℝ) - (⌊a⌋ : ℝ) + 1 / 2 =
      ((p.2 : ℝ) - a) + (a - (⌊a⌋ : ℝ) + 1 / 2) by ring]
    exact (abs_add_le ..).trans (by linarith only [h2, ht, hd])
  have hmul := mul_le_mul (hbound _ hA) (hbound _ hB) (by positivity)
    (boundaryWeight_nonneg p.1)
  change 1 / (3 * d) ^ 2 * (1 / (3 * d) ^ 2) ≤ _ at hmul
  calc
    1 / d ^ (4 : ℕ) = 81 * (1 / (3 * d) ^ 2 * (1 / (3 * d) ^ 2)) := by ring
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hmul (by norm_num)

/-- A stretched exponential, summed over labels beyond a fixed radius, has a
bound independent of the height of the initial source. -/
theorem boundary_tsum_exp_le (c σ C : ℝ) (hc : 0 < c) (hσ : 0 < σ) (hC : 0 ≤ C) :
    ∃ R K : ℝ, 1 ≤ R ∧ 0 ≤ K ∧ ∀ (a : ℝ) (f : ℤ × ℤ → ℝ≥0∞),
      (∀ p, f p ≠ 0 → R ≤ dist (label p) (pt 0 a)) →
      (∀ p, f p ≠ 0 → f p ≤ ENNReal.ofReal (C * Real.exp (-(c * dist (label p) (pt 0 a) ^ σ)))) →
      ∑' p, f p ≤ ENNReal.ofReal K := by
  obtain ⟨R, hR⟩ := boundary_sum_exp_decay c σ hc hσ
  let T : ℝ≥0∞ := ∑' k : ℤ, ENNReal.ofReal (boundaryWeight k)
  have hT : T ≠ ⊤ := boundaryWeight_summable.tsum_ofReal_ne_top
  let B := ENNReal.ofReal (81 * C) * T * T
  have hB : B ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hT) hT
  refine ⟨max 1 R, B.toReal, le_max_left .., ENNReal.toReal_nonneg, fun a f hfR hf => ?_⟩
  rw [ENNReal.ofReal_toReal hB]
  calc
    ∑' p, f p ≤ ∑' p : ℤ × ℤ, ENNReal.ofReal (81 * C) *
        (ENNReal.ofReal (boundaryWeight p.1) * ENNReal.ofReal (boundaryWeight (p.2 - ⌊a⌋))) := by
      apply tsum_le_tsum
      intro p
      by_cases hp : f p = 0
      · rw [hp]
        exact zero_le
      · dsimp only
        rw [← ENNReal.ofReal_mul (boundaryWeight_nonneg _),
            ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) hC)]
        apply (hf p hp).trans
        apply ENNReal.ofReal_le_ofReal
        have h1 := (le_max_left 1 R).trans (hfR p hp)
        have hdecay := hR _ ((le_max_right 1 R).trans (hfR p hp)) h1
        calc
          _ ≤ C * (1 / dist (label p) (pt 0 a) ^ (4 : ℕ)) :=
            mul_le_mul_of_nonneg_left hdecay hC
          _ ≤ _ := by
            convert mul_le_mul_of_nonneg_left (boundaryWeight_mul_le a p h1) hC using 1
            ring
    _ = B := by
      rw [ENNReal.tsum_mul_left, tsum_prod']
      have hs : (∑' j : ℤ, ENNReal.ofReal (boundaryWeight (j - ⌊a⌋))) = T :=
        (Equiv.subRight (⌊a⌋ : ℤ)).tsum_eq (fun k : ℤ => ENNReal.ofReal (boundaryWeight k))
      simp_rw [ENNReal.tsum_mul_left, hs]
      rw [ENNReal.tsum_mul_right, ← mul_assoc]

end FPPFluctuations.BoundJ
