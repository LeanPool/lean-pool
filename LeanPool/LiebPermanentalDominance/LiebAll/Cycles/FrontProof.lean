/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.FrontTest
import Mathlib.Tactic.FieldSimp

/-! # Soundness of the tests through degree 110 -/

public section

namespace LiebAll.Cycles.Mesh

open Lieb Bands Finset Real

variable {n : ℕ} {μ : Nat.Partition n} {t : Tier} {z : Cell} {u : Targets} {d : Band}

theorem envelope_anti {m : ℕ} (hn : n ≤ m) (x : ℝ) : envelope m x ≤ envelope n x := by
  unfold envelope
  gcongr

private theorem linear_cost {S E k : ℕ} {f : ℝ} (hS : 0 < S)
    (hf : S * f ≤ E) (he : 20 * E * 5000000 ^ k ≤ 19 * S * 279849 ^ k) :
    f ≤ 19/20 * (279849/5000000:ℝ)^k := by
  have hu : 20 * (E:ℝ) * 5000000^k ≤ 19 * S * (279849:ℝ)^k := by exact_mod_cast he
  rw [div_pow]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hS : (0:ℝ) < S)
  apply hf.trans
  field_simp
  linarith only [hu]

private theorem poly_cost {S E v : ℕ} {f : ℝ} (hS : 0 < S)
    (hf : S * f ≤ E) (he : 20 * E ≤ 19 * v) :
    f ≤ 19/20 * (v / (S:ℝ)) := by
  have hu : 20 * (E:ℝ) ≤ 19 * v := by exact_mod_cast he
  field_simp
  linarith only [hu,hf]

private theorem series_le (h : FrontData μ t z u)
    (f : ℕ → ℝ) (hf : ∀ j < 110, front μ (matchCap n (j + 1)) (j + 1) ≤ 19 / 20 * f (j + 1))
    {x : ℝ} (hx : 0 ≤ x)
    (he : (∑ j ∈ range 110, f (j + 1) * x ^ (j + 1) / (j + 1).factorial) ≤
      exp (envelope n x) - 1) :
    (∑ j ∈ range (n/2), front μ (matchCap n (j+1)) (j+1) *
      x^(j+1) / (j+1).factorial) ≤ 19/20 * (exp (envelope n x)-1) := by
  have hn := h.ht.hn
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by norm_num))
  rw [mul_sum, ← sum_subset (range_mono (by omega : 110 ≤ n/2))]
  · apply sum_le_sum
    intro j hj
    rw [← mul_div_assoc, ← mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hf j (mem_range.mp hj)) (pow_nonneg hx _)) (Nat.cast_nonneg _)
  · intro j _ hj
    rw [front_zero _ _ (by simp only [mem_range] at hj; omega), zero_mul, zero_div]

theorem Checked.front_le (hc : Checked t z u d) (h : FrontData μ t z u)
    {x : ℝ} (hx : 0 ≤ x) :
    (∑ j ∈ range (n/2), front μ (matchCap n (j+1)) (j+1) *
      x^(j+1) / (j+1).factorial) ≤ 19/20 * (exp (envelope n x)-1) := by
  have hn := h.ht.hn
  have hf (j : ℕ) (hj : j < 110) := h.budget hc.mass (Nat.succ_pos j) (by omega)
  by_cases hd : d.top = 0
  · apply series_le h (fun k => (279849/5000000:ℝ)^k) _ hx
    · simp_rw [← mul_pow]
      apply (exp_sum_succ_le _ (by positivity)).trans
      exact sub_le_sub_right (exp_le_exp.mpr (le_max_of_le_left (le_max_left _ _))) _
    intro j hj
    have ht := hc.cost j hj
    rw [costCheck, ite_eq_left hd] at ht
    exact linear_cost factorScale_pos (hf j hj) (of_decide_eq_true ht)
  have ht := hc.poly
  rw [polyCheck, ite_eq_right hd, Bool.and_eq_true, decide_eq_true_eq] at ht
  obtain ⟨⟨hhi,hm,hlen⟩,hv⟩ := ht
  let f (i : ℕ) := (d.coeffs[i-1]?.getD 0 : ℕ) / (factorScale:ℝ)
  apply series_le h f _ hx
  · have he := series_le_of_verify hv factorScale_pos f hx
      (fun j _ => by simp only [f, Nat.add_sub_cancel, le_refl])
    rw [hlen, add_comm, ← le_sub_iff_add_le] at he
    exact he.trans (sub_le_sub_right (exp_le_exp.mpr (envelope_anti ((h.hhi hhi).trans hm) x)) _)
  intro j hj
  have hb := hc.cost j hj
  rw [costCheck, ite_eq_right hd] at hb
  simp only [f, Nat.add_sub_cancel]
  exact poly_cost factorScale_pos (hf j hj) (of_decide_eq_true hb)

end LiebAll.Cycles.Mesh
