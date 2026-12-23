/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Prelim.Centered
public import LeanPool.SolaUnique.Library.Common.CoordinateGeometry
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # No Excessp: Extended Field -/

public section

open MeasureTheory

namespace PLaplace.Paper.no_excessp

private theorem next_power {x p : ℝ} (hx : 0 ≤ x) (hp : 2 ≤ p) :
    x ^ (p - 2) * x = x ^ (p - 1) := by
  rw [show p - 1 = p - 2 + 1 by ring, Real.rpow_add_of_nonneg hx (by linarith) zero_le_one,
    Real.rpow_one]

private theorem midpoint_bound {p a b : ℝ} (hp : 2 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((a + b) / 2) ^ (p - 2) * (a + b) ≤ a ^ (p - 2) * a + b ^ (p - 2) * b := by
  have h := (convexOn_rpow (by linarith : 1 ≤ p - 1)).2
    (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr hb)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h
  rw [show 1 / 2 * a + 1 / 2 * b = (a + b) / 2 by ring,
    ← next_power (by positivity) hp, ← next_power ha hp, ← next_power hb hp] at h
  linarith

private theorem sharp_monotonicity {n : ℕ} (p : ℝ) (hp : 2 ≤ p) (x y : Fin n → ℝ) :
    (2 : ℝ) ^ (2 - p) * len (x - y) ^ p ≤
      dot (len x ^ (p - 2) • x - len y ^ (p - 2) • y) (x - y) := by
  have ha := len_nonneg x
  have hb := len_nonneg y
  have hd := len_nonneg (x - y)
  have ht : len (x - y) ≤ len x + len y := by
    simpa only [sub_eq_add_neg, len_neg] using len_add_le x (-y)
  have hs (u : Fin n → ℝ) : dot u u = len u ^ 2 := (Real.sq_sqrt (dot_self_nonneg u)).symm
  have hxy : dot y x = dot x y := by simp only [dot, mul_comm]
  have hsm (t : ℝ) (u v : Fin n → ℝ) : dot (t • u) v = t * dot u v := by
    simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  rcases (add_nonneg ha hb).eq_or_lt with hz | hz
  · have he := norm_le_zero_iff.mp ((norm_le_len (x - y)).trans (ht.trans_eq hz.symm))
    rw [he, dot_zero, len_zero, Real.zero_rpow (by linarith), mul_zero]
  have hm : 0 ≤ (len x - len y) * (len x ^ (p - 2) - len y ^ (p - 2)) := by
    rcases le_total (len x) (len y) with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
        (sub_nonpos.mpr (Real.rpow_le_rpow ha h (by linarith)))
    · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (Real.rpow_le_rpow hb h (by linarith)))
  have ht' : 0 ≤ len x * len y + dot x y := by linarith [(abs_le.mp (abs_dot_le x y)).1]
  have hs' : len (x - y) ^ 2 = len x ^ 2 - dot x y - dot x y + len y ^ 2 := by
    rw [← hs, dot_sub_sub, hs x, hs y, hxy]
  have he : (2 : ℝ) ^ (2 - p) * len (x - y) ^ p =
      (len (x - y) / 2) ^ (p - 2) * len (x - y) ^ 2 := by
    rw [Real.div_rpow hd (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      neg_sub, mul_comm (len (x - y) ^ (p - 2)), mul_assoc, ← Real.rpow_two,
      ← Real.rpow_add_of_nonneg hd (by linarith) (by norm_num), sub_add_cancel]
  rw [he]
  apply le_of_mul_le_mul_right _ hz
  calc
    _ = ((len (x - y) / 2) ^ (p - 2) * (len x + len y)) * len (x - y) ^ 2 := by ring
    _ ≤ (len x ^ (p - 2) * len x + len y ^ (p - 2) * len y) * len (x - y) ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      refine le_trans ?_ (midpoint_bound hp ha hb)
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)) hz.le
    _ ≤ _ := by
      rw [hs', dot_sub_sub, hsm, hsm, hsm, hsm, hs x, hs y, hxy]
      linarith only [mul_nonneg hm ht']

open Classical in
/-- `no-excessp#extended-field`. Extending a centered field by the
p-Laplacian preserves the upper constant and gives the sharp exterior lower constant. -/
theorem extended_field {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (p : ℝ) (hp : 2 < p) (hpn : p < n) (ν₁ Λ₁ : ℝ)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hb : SatisfiesCenteredStructure Ω p hp hpn ν₁ Λ₁ b) :
    SatisfiesCenteredStructure ⊤ p hp hpn (min ν₁ (2 ^ (2 - p))) Λ₁
      (fun x z => if x ∈ (Ω : Set (Fin n → ℝ)) then b x z else len z ^ (p - 2) • z) := by
  obtain ⟨⟨hm, hc⟩, hν, hν', hΛ, hstr⟩ := hb
  have ho := Ω.isOpen.measurableSet
  have he := (ae_restrict_iff' ho).mp (hc.and hstr)
  refine ⟨⟨?_, ?_⟩, lt_min hν (by positivity), (min_le_left _ _).trans hν', hΛ, ?_⟩
  · intro z
    have hmz := hm z
    have hg : Measurable ((Ω : Set (Fin n → ℝ)).piecewise (hmz.mk _)
        (fun _ => len z ^ (p - 2) • z)) := hmz.measurable_mk.piecewise ho measurable_const
    refine hg.aemeasurable.restrict.congr ?_
    filter_upwards [ae_restrict_of_ae hmz.ae_mem_imp_eq_mk] with x hx
    by_cases h : x ∈ (Ω : Set (Fin n → ℝ))
    · simp only [Set.piecewise, ite_eq_left h, hx h]
    · simp only [Set.piecewise, ite_eq_right h]
  · filter_upwards [ae_restrict_of_ae he] with x hx
    by_cases h : x ∈ (Ω : Set (Fin n → ℝ))
    · simpa only [ite_eq_left h] using (hx h).1
    · simp only [ite_eq_right h]
      exact ((Real.continuous_rpow_const (by linarith : 0 ≤ p - 2)).comp continuous_len).smul
        continuous_id
  · filter_upwards [ae_restrict_of_ae he] with x hx z u v
    have hn := Real.rpow_nonneg (len_nonneg (u - v)) p
    by_cases h : x ∈ (Ω : Set (Fin n → ℝ))
    · simp only [ite_eq_left h]
      exact ⟨((hx h).2 z u v).1, (mul_le_mul_of_nonneg_right (min_le_left _ _) hn).trans
        ((hx h).2 z u v).2⟩
    · simp only [ite_eq_right h]
      refine ⟨?_, (mul_le_mul_of_nonneg_right (min_le_right _ _) hn).trans
        (sharp_monotonicity p hp.le u v)⟩
      rw [len_smul_of_nonneg (Real.rpow_nonneg (len_nonneg z) _), next_power (len_nonneg z) hp.le]
      exact le_mul_of_one_le_left (Real.rpow_nonneg (len_nonneg z) _) hΛ

end PLaplace.Paper.no_excessp

end
