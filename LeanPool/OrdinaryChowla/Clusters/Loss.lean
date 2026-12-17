/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Clusters.Propagate

/-! # The numerical losses in four strong and seven weak moves -/

@[expose] public section
noncomputable section
open Finset
namespace Chowla.Clusters.Frame.Ready

variable {α : Type*} {F : Frame α} {C σ θ : ℝ} {i j : ℕ}

lemma pos (h : F.Ready C σ θ) : 0 < F.N := zero_lt_one.trans_le h.hN

lemma weak_pos (h : F.Ready C σ θ) : 0 < F.weak := Real.rpow_pos_of_pos h.pos _

lemma weak_one (h : F.Ready C σ θ) : F.weak ≤ 1 := h.hθ.trans h.upper

lemma theta_pos (h : F.Ready C σ θ) : 0 < θ := h.weak_pos.trans_le h.hθ

lemma nonneg (h : F.Ready C σ θ) : 0 ≤ C := (by norm_num : (0 : ℝ) ≤ 1 / 10).trans h.hC

lemma radius (h : F.Ready C σ θ) (i : ℕ) : 1 / 10 ≤ F.radii C i :=
  h.hC.trans (F.radii_ge h.nonneg i)

lemma small (h : F.Ready C σ θ) (hi : i ≤ 11) :
    F.Small (F.grow (F.outer (F.radii C i))) :=
  F.small_mono (F.grow_mono (F.outer_mono (F.radii_mono h.nonneg hi))) h.hsmall

lemma width_lt (h : F.Ready C σ θ) (hi : i ≤ 11) :
    (2 : ℝ) * width (F.outer (F.radii C i)) < F.N ^ ((989 : ℝ) / 1000) :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (width_mono (F.outer_mono (F.radii_mono h.nonneg hi)))) (by norm_num))
    h.hwidth

lemma big (h : F.Ready C σ θ) : 8 ≤ F.N ^ ((28 : ℝ) / 1000) := by
  have he := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h.hbig 3
  rw [← Real.rpow_mul_natCast h.pos.le] at he
  calc
    _ = (2 : ℝ) ^ 3 := by norm_num
    _ ≤ _ := he
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h.hN (by norm_num)

lemma weak_half (h : F.Ready C σ θ) : F.N ^ ((-4 : ℝ) / 10000) ≤ F.weak / 2 := by
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  refine (mul_le_mul_of_nonneg_left h.hbig (Real.rpow_nonneg h.pos.le _)).trans ?_
  rw [← Real.rpow_add h.pos, show (-4 : ℝ) / 10000 + 3 / 10000 = -1 / 10000 by norm_num]
  exact le_rfl

lemma lower (h : F.Ready C σ θ) (hi : i ≤ 4) (hj : j ≤ 7) :
    F.N ^ ((995 : ℝ) / 1000) ≤ F.size σ θ i j := by
  have hN := h.pos
  let z := F.N ^ ((-4 : ℝ) / 10000)
  have hz : 0 ≤ z := Real.rpow_nonneg h.pos.le _
  have hz' : z ≤ θ / 2 := h.weak_half.trans (div_le_div_of_nonneg_right h.hθ (by norm_num))
  have hθ := h.theta_pos
  have hσ := h.weak_pos.trans_le h.hσ
  have hw := h.weak_pos
  have hi' : (i : ℝ) ≤ 4 := by exact_mod_cast hi
  have hj' : (j : ℝ) ≤ 7 := by exact_mod_cast hj
  calc
    _ ≤ F.weak * F.N * z ^ i * z ^ j := by
      unfold weak z
      rw [← Real.rpow_mul_natCast hN.le, ← Real.rpow_mul_natCast hN.le,
        show F.N ^ ((-1 : ℝ) / 10000) * F.N = F.N ^ ((-1 : ℝ) / 10000 + 1) by
          rw [Real.rpow_add hN, Real.rpow_one],
        ← Real.rpow_add hN, ← Real.rpow_add hN]
      exact Real.rpow_le_rpow_of_exponent_le h.hN (by linarith only [hi', hj'])
    _ ≤ _ := by
      unfold size
      apply mul_le_mul _ (pow_le_pow_left₀ hz h.weak_half j) (by positivity) (by positivity)
      apply mul_le_mul _ (pow_le_pow_left₀ hz hz' i) (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right h.hσ hN.le

lemma large (h : F.Ready C σ θ) (hi : i ≤ 4) (hj : j ≤ 7) :
    F.N ^ ((99 : ℝ) / 100) ≤ F.size σ θ i j :=
  (Real.rpow_le_rpow_of_exponent_le h.hN (by norm_num : (99 : ℝ) / 100 ≤ 995 / 1000)).trans
    (h.lower hi hj)

lemma sufficient (h : F.Ready C σ θ) (hi : i ≤ 4) (hj : j ≤ 7) :
    F.N ^ ((989 : ℝ) / 1000) ≤ F.size σ θ i j :=
  (Real.rpow_le_rpow_of_exponent_le h.hN (by norm_num : (989 : ℝ) / 1000 ≤ 99 / 100)).trans
    (h.large hi hj)

lemma size_pos (h : F.Ready C σ θ) (i j : ℕ) : 0 < F.size σ θ i j := by
  have hθ := h.theta_pos
  have hσ := h.weak_pos.trans_le h.hσ
  have hw := h.weak_pos
  have hn := h.pos
  unfold size
  positivity

lemma width_threshold (h : F.Ready C σ θ) : 2 * width (F.radii C 11) ≤ F.threshold := by
  have hc := h.nonneg.trans (F.radii_ge h.nonneg 11)
  have ht := Real.rpow_le_rpow_of_exponent_le h.hN (by norm_num : (989 : ℝ) / 1000 ≤ 99 / 100)
  have hk : (2 : ℝ) * width (F.radii C 11) ≤ F.threshold :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (width_mono (F.le_outer hc))) (by norm_num)).trans
      (h.hwidth.le.trans (ht.trans (Nat.le_ceil _)))
  exact_mod_cast hk

end Chowla.Clusters.Frame.Ready
