/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Field.GeomSum

/-! # Normalized coordinates for the information estimate -/

@[expose] public section

namespace Halving.MutualInfo

open Finset Real

/-- The dsc given by `a / 2 ^ h`. -/
noncomputable def Dsc (a : ℝ) (h : ℕ) : ℝ := a / 2 ^ h

/-- The sum over `h ∈ range R` of `1 / Dsc a h`. -/
noncomputable def Zsc (a : ℝ) (R : ℕ) : ℝ := ∑ h ∈ range R, 1 / Dsc a h

/-- The pi sc given by `1 / (Zsc a R * Dsc a h)`. -/
noncomputable def piSc (a : ℝ) (R : ℕ) (h : ℕ) : ℝ := 1 / (Zsc a R * Dsc a h)

theorem Zsc_eq {a : ℝ} (ha : 0 < a) (R : ℕ) : Zsc a R = (2 ^ R - 1) / a := by
  have h1 : ∀ h ∈ range R, 1 / Dsc a h = (1 / a) * 2 ^ h := by
    intro h _
    unfold Dsc
    field_simp
  unfold Zsc
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, geom_sum_eq (by norm_num : (2:ℝ) ≠ 1) R]
  field_simp
  norm_num

theorem Zsc_pos {a : ℝ} (ha : 0 < a) {R : ℕ} (hR : 0 < R) : 0 < Zsc a R := by
  rw [Zsc_eq ha]
  have : (1:ℝ) < 2 ^ R := one_lt_pow₀ (by norm_num) hR.ne'
  exact div_pos (by linarith) ha

theorem origin_density {a : ℝ} (ha : 0 < a) {R : ℕ} (hR : 0 < R) {C u : ℝ} (hC : 0 < C)
    (hu : 0 ≤ u) (cnt : ℕ → Prop) [DecidablePred cnt]
    (hcnt : ∀ h, cnt h → u ≤ C * Dsc a h) :
    ∑ h ∈ range R, piSc a R h * (if cnt h then u else 0) ≤ 2 * C / Zsc a R := by
  have hZ := Zsc_pos ha hR
  have hpi : ∀ h, piSc a R h = 2 ^ h / (Zsc a R * a) := by
    intro h
    have := hZ.ne'
    have := ha.ne'
    unfold piSc Dsc
    field_simp
  have hsum : ∑ h ∈ range R, piSc a R h * (if cnt h then u else 0)
      = ∑ h ∈ (range R).filter cnt, piSc a R h * u := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun h _ => ?_
    split_ifs <;> simp
  rw [hsum]
  rcases ((range R).filter cnt).eq_empty_or_nonempty with hE | hne
  · rw [hE, Finset.sum_empty]
    positivity
  · obtain ⟨x, hxS, hx⟩ := Finset.exists_max_image ((range R).filter cnt) id hne
    have hxcnt : cnt x := (Finset.mem_filter.1 hxS).2
    have hux : u * 2 ^ x ≤ C * a := by
      have h3 := hcnt x hxcnt
      unfold Dsc at h3
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at h3
      exact h3
    have hgeo : ∑ h ∈ (range R).filter cnt, (2:ℝ) ^ h ≤ 2 * 2 ^ x := by
      calc ∑ h ∈ (range R).filter cnt, (2:ℝ) ^ h ≤ ∑ h ∈ range (x + 1), (2:ℝ) ^ h := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro h hh
              have := hx h hh
              simp only [id] at this
              simp only [Finset.mem_range]
              omega
            · intros
              positivity
        _ = 2 ^ (x + 1) - 1 := by
            rw [geom_sum_eq (by norm_num : (2:ℝ) ≠ 1)]
            norm_num
        _ ≤ 2 * 2 ^ x := by
            rw [pow_succ]
            linarith
    calc ∑ h ∈ (range R).filter cnt, piSc a R h * u
        = (u / (Zsc a R * a)) * ∑ h ∈ (range R).filter cnt, (2:ℝ) ^ h := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [hpi]
          ring
      _ ≤ (u / (Zsc a R * a)) * (2 * 2 ^ x) :=
          mul_le_mul_of_nonneg_left hgeo (by positivity)
      _ = 2 * (u * 2 ^ x) / (Zsc a R * a) := by ring
      _ ≤ 2 * (C * a) / (Zsc a R * a) := by gcongr
      _ = 2 * C / Zsc a R := by
          have := hZ.ne'
          have := ha.ne'
          field_simp

end Halving.MutualInfo
