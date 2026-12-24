/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Ascent.FitLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pulling an upper row to the shorter block -/

@[expose] public section
noncomputable section

/-! ## Refinement of predictions after a fixed dilation -/

section

open Finset Filter Chowla.Law
open scoped Topology
namespace Chowla.Ascent

variable {H t d : ℕ} {W : ℕ → ℝ} {f g : Obs} (u : Cut)

private theorem abs_sq_diff {x y z : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    |(x - z) ^ 2 - (y - z) ^ 2| ≤ 4*|x - y| := by
  rw [sq_sub_sq, sub_sub_sub_cancel_right, abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply (abs_add_le _ _).trans
  linarith [(abs_sub _ _).trans (add_le_add hx hz),
    (abs_sub _ _).trans (add_le_add hy hz)]

theorem I_shiftSum (t H : ℕ) (hf : Bdd f) :
    I u t (fun X n => ∑ i : Fin H, f X (n + i)) = (H : ℝ) * I u t f := by
  rw [I_sum u t univ (fun i : Fin H => fun X n => f X (n + i))
    (fun i _ => hf.comp (· + i.val))]
  simp only [I_shift u t hf, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem abs_err_sub (t : ℕ) (a : Code H) {C : ℝ} (hW : ∀ z, |W z| ≤ C)
    (hf : UnitBound f) (hg : UnitBound g) :
    |err u t f W a - err u t g W a| ≤
      (4 * C * H / (t * (H : ℝ))) * I u t (fun X n => |f X n - g X n|) := by
  have hw : Bdd (fun _ n => W n) := ⟨C, fun _ n => hW n⟩
  have hC := (abs_nonneg _).trans (hW 0)
  have hfb := blockLoss_bdd a hf.bdd hw
  have hgb := blockLoss_bdd a hg.bdd hw
  let e : Obs := fun X n => |f X n - g X n|
  have he : Bdd e := (hf.bdd.sub hg.bdd).abs
  have hsum : Bdd (fun X n => ∑ i : Fin H, e X (n + i)) :=
    bdd_sum univ (fun i : Fin H => fun X n => e X (n + i))
      (fun i _ => he.comp (· + i.val))
  unfold err
  rw [← sub_div, abs_div, abs_of_nonneg (show 0 ≤ t * (H : ℝ) by positivity),
    div_mul_eq_mul_div, ← I_sub u t hfb hgb, mul_assoc (4 * C), ← I_shiftSum u t H he,
    ← I_const_mul u t _ hsum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (abs_I_le u t (hfb.sub hgb)).trans ?_
  apply I_mono u t (hfb.sub hgb).abs ((bdd_const _).mul hsum)
  intro X n
  rw [blockLoss, blockLoss, ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← mul_sub, abs_mul]
  refine le_trans (mul_le_mul (hW _) (abs_sq_diff (hf _ _) (hg _ _)
    (a.abs_le X n i)) (abs_nonneg _) hC) ?_
  unfold e
  exact le_of_eq (by ring)

/-- Pullback along multiplication by `d` with the sign correction `λ(d)`. -/
def pull (d : ℕ) (f : Obs) : Obs := fun X n => L d * f X (d * n)

theorem pull_unit (d : ℕ) (hf : UnitBound f) : UnitBound (pull d f) := by
  intro X n
  rw [pull, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hf _ _)).trans (abs_L d)

theorem tendsto_pull_dist (t : ℕ) (hd : 0 < d) :
    Tendsto (fun f => I u t (fun X n => |pull d f X n - f X n|))
      (fits u : Filter Obs) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := (ε / 2) ^ 2 / (4 * ((t : ℝ) + 1))
  have hδ : 0 < δ := by unfold δ; positivity
  have he : 4 * t * δ ≤ (ε / 2) ^ 2 := by
    rw [mul_comm _ δ, show δ = (ε / 2) ^ 2 / (4 * ((t : ℝ) + 1)) from rfl, div_mul_eq_mul_div]
    exact div_le_of_le_mul₀ (by positivity) (sq_nonneg _)
      (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))
  filter_upwards [eventually_fit u (d * t) hδ, eventually_fit u t hδ] with f hf hg
  have h := hf.dilate hd
  have hn := I_nonneg u t (h.bound.bdd.sub hg.bound.bdd).abs (fun _ _ => abs_nonneg _)
  unfold pull
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hn]
  exact (h.dist_le hg (half_pos hε).le he).trans_lt (half_lt_self hε)

/-- The same limiting error is obtained after pulling the target down
by any fixed positive divisor. No uniformity in the divisor is required. -/
theorem tendsto_err_pull (t : ℕ) (hd : 0 < d) (hW : Bdd (fun _ n => W n))
    (a : Code H) : Tendsto (fun f => err u t (pull d f) W a)
      (fits u : Filter Obs) (𝓝 (risk u t W a)) := by
  have h := tendsto_err u t hW a
  obtain ⟨C, hC⟩ := hW
  have he : Tendsto (fun f => err u t (pull d f) W a - err u t f W a)
      (fits u : Filter Obs) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hb := (tendsto_pull_dist u t hd).const_mul (4 * C * H / (t * (H : ℝ)))
    rw [mul_zero] at hb
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
    filter_upwards [eventually_unit u] with f hf
    rw [Real.norm_eq_abs]
    exact abs_err_sub u t a (fun n => hC 0 n) (pull_unit d hf) hf
  simpa only [sub_add_cancel, zero_add] using he.add h

end Chowla.Ascent

end

open Finset Chowla.Law Chowla.Erase
namespace Chowla.Ascent

variable {H N d D : ℕ} {W : ℕ → ℝ} {f : Obs}

/-- Loss on a single row with the divisibility mark included. -/
def rowLoss (hd : 0 < d) (hsize : N ≤ d * H)
    (W : ℕ → ℝ) (a : Code H) (f : Obs) : Obs :=
  fun X n => ∑ v : Fin N, W (n + v) * mark d (n + v) *
    (f X (n + v) - L d * a.read X (base d n) (index hd hsize v)) ^ 2

theorem rowLoss_bdd (hd : 0 < d) (hsize : N ≤ d * H)
    (hw : Bdd (fun _ n => W n)) (a : Code H) (hf : Bdd f) :
    Bdd (rowLoss hd hsize W a f) :=
  bdd_sum univ (fun v : Fin N => fun X n => W (n + v) * mark d (n + v) *
    (f X (n + v) - L d * a.read X (base d n) (index hd hsize v)) ^ 2)
    (fun v _ => ((hw.comp (·+v.val)).mul (bdd_mark d v.val)).mul
      (((hf.comp (·+v.val)).sub ((bdd_const _).mul
        ((a.bdd (index hd hsize v)).comp (base d)))).sq))

theorem rowLoss_le (hd : 0 < d) (hsize : N ≤ d * H)
    (hw : ∀ z, 0 ≤ W z) (hinv : ∀ z, W (d * z) = W z)
    (a : Code H) (f : Obs) (X n : ℕ) (hn : 0 < n) :
    rowLoss hd hsize W a f X n ≤ d * blockLoss (pull d f) W a X (base d n) := by
  rw [rowLoss, blockLoss, mul_sum]
  refine sum_hits_le hd hn hsize _ _ (fun v h => ?_) (fun v h => ?_) (fun i => ?_)
  · simp [mark, h]
  · have he : n + v.val = d * (base d n + (index hd hsize v).val) := hit_position hd hn h
    have hs (x y : ℝ) : (x - L d * y) ^ 2 = (L d * x - y) ^ 2 := by
      rw [← show L d * (L d * x - y) = x - L d * y by
        rw [mul_sub, ← mul_assoc, ← sq, L_sq hd, one_mul], mul_pow, L_sq hd, one_mul]
    have hm : mark d (n + v.val) = d := ite_eq_left h
    simp only [hm]
    simp only [he, hinv, pull, hs]
    ring
  · exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hw _) (sq_nonneg _))

theorem I_rowLoss (u : Cut) (t : ℕ) (hd : 0 < d) (hD : D ≤ d)
    (hsize : N ≤ d * H) (hw : ∀ z, 0 ≤ W z) (hb : Bdd (fun _ n => W n))
    (hinv : ∀ z, W (d * z) = W z) (a : Code H) (hf : UnitBound f) :
    I u (D * t) (rowLoss hd hsize W a f) ≤
      (d : ℝ) ^ 2 * I u t (blockLoss (pull d f) W a) := by
  have hF := blockLoss_bdd a (pull_unit d hf).bdd hb
  have hG := hF.comp (base d)
  have hbd := (bdd_const (d : ℝ)).mul hG
  refine le_trans (I_le u (D * t) (rowLoss_bdd hd hsize hb a hf.bdd)
    hbd (fun X n hn _ => rowLoss_le hd hsize hw hinv a f X n hn)) ?_
  refine le_trans (I_prefix u (Nat.mul_le_mul_right t hD) hbd fun X n =>
    mul_nonneg (Nat.cast_nonneg _) (blockLoss_nonneg a _ hw X (base d n))) ?_
  rw [I_const_mul u _ _ hG, I_base u t hd hF, sq, mul_assoc]

theorem norm_rowLoss (u : Cut) {t : ℕ}
    (ht : 0 < t) (hH : 0 < H) (hD : 0 < D) (hd : 0 < d) (hDd : D ≤ d)
    (hsize : D * H ≤ d * H) {K : ℝ} (hk : (d : ℝ) ≤ K * D)
    (hw : ∀ z, 0 ≤ W z) (hb : Bdd (fun _ n => W n)) (hinv : ∀ z, W (d * z) = W z)
    (a : Code H) (hf : UnitBound f) :
    I u (D * t) (rowLoss hd hsize W a f) / ((↑(D * t) : ℝ) * ↑(D * H)) ≤
      K ^ 2 * err u t (pull d f) W a := by
  refine le_trans (div_le_div_of_nonneg_right
    (I_rowLoss u t hd hDd hsize hw hb hinv a hf) (by positivity)) ?_
  have hn := I_nonneg u t (blockLoss_bdd a (pull_unit d hf).bdd hb)
    (blockLoss_nonneg a _ hw)
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hk 2) hn)
      (by positivity)) ?_
  exact le_of_eq (by unfold err; push_cast; field_simp)

end Chowla.Ascent
