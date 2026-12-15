/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Fast.Cuts
public import LeanPool.FPPFluctuations.Fast.Tubes
import LeanPool.FPPFluctuations.IsotropicVariance.Infra.TimeConstant.Mean
import Mathlib.Analysis.Normed.Affine.AddTorsor

/-! # Passage-time estimates with finitely many crossing cells removed -/

public section

open IsotropicVariance IsotropicVariance.Paper Set Metric
open scoped ENNReal BigOperators

namespace FPPFluctuations.Fast

universe u

private theorem fast_route_cell_geometry {N : ℕ} (hN : 0 < N) (j : Fin N)
    {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2) {r : ℝ} (hr : 0 ≤ r) (a d : Pt 1) :
    let p : ℝ → Pt 1 := fun t => r • AffineMap.lineMap a d t
    let l := r * dist a d / N
    dist (p ((j : ℝ) / N)) (p (((j : ℝ) + 1) / N)) = l ∧
    dist (p ((j : ℝ) / N)) (p (fastCellLeft N j ε)) = ε * l ∧
    dist (p (fastCellLeft N j ε)) (p (fastCellRight N j ε)) ≤ l ∧
    dist (p (fastCellRight N j ε)) (p (((j : ℝ) + 1) / N)) = ε * l := by
  dsimp only [fastCellLeft, fastCellRight]
  simp only [fast_dist_smul hr, dist_lineMap_lineMap, Real.dist_eq, ← sub_div]
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have ha : (j : ℝ) - ((j : ℝ) + 1) = -1 := by ring
  have hb : (j : ℝ) - ((j : ℝ) + ε) = -ε := by ring
  have hc : (j : ℝ) + ε - ((j : ℝ) + 1 - ε) = -(1 - 2 * ε) := by ring
  have hd : (j : ℝ) + 1 - ε - ((j : ℝ) + 1) = -ε := by ring
  rw [ha, hb, hc, hd]
  have he : 0 ≤ 1 - 2 * ε := by linarith only [hε']
  simp only [abs_div, abs_neg, abs_one, abs_of_nonneg hε, abs_of_pos hN', abs_of_nonneg he]
  refine ⟨by ring, by ring, ?_, by ring⟩
  have hcoeff : (1 - 2 * ε) / (N : ℝ) ≤ 1 / (N : ℝ) :=
    div_le_div_of_nonneg_right (by linarith only [hε]) hN'.le
  calc
    r * ((1 - 2 * ε) / (N : ℝ) * dist a d) ≤ r * (1 / (N : ℝ) * dist a d) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoeff dist_nonneg) hr
    _ = r * dist a d / N := by ring

/-- Summing the fast cells, the trimmed gaps, and one ordinary crossing cost per lost cell. -/
theorem fast_route_cost {ι : Type} [Fintype ι] (X : Setting.{u} 1)
    {M s k : ℝ} (hM : X.IsUpperBound M) (hM0 : 0 ≤ M) (hs : 0 ≤ s) (hk : k ≤ 1)
    (a d : ι → Pt 1) (had : ∀ i, a i ≠ d i)
    (hline : Function.Injective fun i => line[ℝ, a i, d i])
    {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    (hcard : (Fintype.card ι : ℝ) / N ≤ ε) {r : ℝ} (hr : 0 ≤ r)
    (ω : X.Ω) (i : ι)
    (hc : ∀ j : Fin N, FastCellClear a d N ε i j →
      let u := r • AffineMap.lineMap (a i) (d i) (fastCellLeft N j ε)
      let v := r • AffineMap.lineMap (a i) (d i) (fastCellRight N j ε)
      X.passTime ω u v ≤ (1 - k) * dist u v + M * s) :
    X.passTime ω (r • a i) (r • d i) ≤
      (1 - k) * (r * dist (a i) (d i)) +
        3 * ε * M * (r * dist (a i) (d i)) + (N : ℝ) * M * s := by
  classical
  let L := r * dist (a i) (d i)
  let l := L / (N : ℝ)
  let base := (1 - k) * l + 2 * M * (ε * l) + M * s
  let p (j : ℕ) := r • AffineMap.lineMap (a i) (d i) ((j : ℝ) / N)
  let bad (j : Fin N) : Prop := ¬FastCellClear a d N ε i j
  let B (j : Fin N) := base + if bad j then M * l else 0
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hL : 0 ≤ L := mul_nonneg hr dist_nonneg
  have hl : 0 ≤ l := div_nonneg hL hN'.le
  have hbase : 0 ≤ base := by dsimp [base]; positivity
  have hstep (j : Fin N) : X.passTime ω (p j) (p (j + 1)) ≤ B j := by
    obtain ⟨hwhole, hleft, hmid, hright⟩ := fast_route_cell_geometry hN j hε.le hε' hr (a i) (d i)
    let u := r • AffineMap.lineMap (a i) (d i) (fastCellLeft N j ε)
    let v := r • AffineMap.lineMap (a i) (d i) (fastCellRight N j ε)
    have hsucc : ((↑(j.val + 1) : ℝ) / N) = ((j : ℝ) + 1) / N := by
      rw [Nat.cast_add, Nat.cast_one]
    have hwhole' : dist (p j) (p (j + 1)) = l := by simpa only [p, hsucc] using hwhole
    by_cases hj : FastCellClear a d N ε i j
    · have hleft' : dist (p j) u = ε * l := hleft
      have hright' : dist v (p (j + 1)) = ε * l := by simpa only [p, hsucc] using hright
      have hleftCost := fast_passTime_le_dist X hM ω (p j) u
      have hrightCost := fast_passTime_le_dist X hM ω v (p (j + 1))
      have hmidCost := (hc j hj).trans (add_le_add
        (mul_le_mul_of_nonneg_left hmid (sub_nonneg.mpr hk)) le_rfl)
      have h₁ := Infra.TimeConstant.setting_passTime_triangle X ω (p j) u (p (j + 1))
      have h₂ := Infra.TimeConstant.setting_passTime_triangle X ω u v (p (j + 1))
      rw [hleft'] at hleftCost
      rw [hright'] at hrightCost
      simp only [B, bad, not_not.mpr hj, ite_false, add_zero]
      dsimp only [base]
      linarith only [hleftCost, hrightCost, hmidCost, h₁, h₂]
    · have h := fast_passTime_le_dist X hM ω (p j) (p (j + 1))
      rw [hwhole'] at h
      simpa only [B, bad, ite_eq_left hj] using h.trans (le_add_of_nonneg_left hbase)
  have hsum : X.passTime ω (p 0) (p N) ≤ ∑ j : Fin N, B j := by
    let U (j : ℕ) := if hj : j < N then B ⟨j, hj⟩ else 0
    refine (fast_passTime_chain X ω p N U fun j hj => ?_).trans_eq ?_
    · simpa only [U, dite_eq_left hj] using hstep ⟨j, hj⟩
    · exact (Fin.sum_univ_eq_sum_range U N).symm.trans (Finset.sum_congr rfl fun j _ => by
        simp only [U, dite_eq_left j.isLt])
  have hbad : ((Finset.univ.filter bad).card : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast fast_bad_cell_card a d had hline hN hε i
  have hcard' : ((Finset.univ.filter bad).card : ℝ) / N ≤ ε :=
    (div_le_div_of_nonneg_right hbad hN'.le).trans hcard
  have hsum' : (∑ j : Fin N, B j) =
      (N : ℝ) * base + ((Finset.univ.filter bad).card : ℝ) * (M * l) := by
    have hf := Finset.sum_filter (s := Finset.univ) bad (fun _ => M * l)
    rw [Finset.sum_const, nsmul_eq_mul] at hf
    simp only [B, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      Fintype.card_fin, ← hf]
  have hbadCost : ((Finset.univ.filter bad).card : ℝ) * (M * l) ≤ ε * (M * L) := by
    calc
      _ = (((Finset.univ.filter bad).card : ℝ) / N) * (M * L) := by dsimp only [l]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard' (mul_nonneg hM0 hL)
  have hmul : (N : ℝ) * l = L := by
    dsimp only [l]
    rw [mul_comm, div_mul_cancel₀ _ hN'.ne']
  have hbaseEq : (N : ℝ) * base = (1 - k) * L + 2 * ε * M * L + (N : ℝ) * M * s := by
    calc
      _ = (1 - k) * ((N : ℝ) * l) + 2 * ε * M * ((N : ℝ) * l) + (N : ℝ) * M * s := by
        dsimp only [base]
        ring
      _ = _ := by rw [hmul]
  have hp0 : p 0 = r • a i := by simp only [p, Nat.cast_zero, zero_div,
    AffineMap.lineMap_apply_zero]
  have hpN : p N = r • d i := by simp only [p, div_self hN'.ne', AffineMap.lineMap_apply_one]
  rw [hsum', hp0, hpN, hbaseEq] at hsum
  change _ ≤ (1 - k) * L + 3 * ε * M * L + (N : ℝ) * M * s
  linarith only [hsum, hbadCost]

end FPPFluctuations.Fast
