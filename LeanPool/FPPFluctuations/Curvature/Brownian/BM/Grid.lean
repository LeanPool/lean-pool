/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Rounding a finite height window to an integer grid. -/

public section

namespace FPPCurvature

theorem bm_finite_height_window (T : ℝ) : Finite {i : ℤ // |(i : ℝ)| ≤ T} := by
  let J := Finset.Icc (-⌈T⌉) ⌈T⌉
  have hJ (i : {i : ℤ // |(i : ℝ)| ≤ T}) : i.val ∈ J := by
    have hu := i.property.trans (Int.le_ceil T)
    exact Finset.mem_Icc.mpr
      ⟨by exact_mod_cast (abs_le.mp hu).1, by exact_mod_cast (abs_le.mp hu).2⟩
  exact Finite.of_injective (fun i => (⟨i.val, hJ i⟩ : ↥J))
    (fun _ _ h => Subtype.ext (congrArg (fun x : ↥J => x.val) h))

private theorem bm_floor_spacing (i d : ℤ) (hd : 0 < d) :
    0 ≤ i - (i / d) * d ∧ i - (i / d) * d < d := by
  have h := Int.emod_add_mul_ediv i d
  rw [mul_comm d] at h
  have hlo := Int.emod_nonneg i hd.ne'
  have hhi := Int.emod_lt_of_pos i hd
  omega

/-- An ordered enumeration of occupied grid sites, with a surjective assignment of fine sites. -/
theorem bm_round_height_window {T : ℝ} (hT : 0 ≤ T) {d : ℤ} (hd : 0 < d) :
    ∃ (j : ℕ) (y : Fin j → ℤ) (r : {i : ℤ // |(i : ℝ)| ≤ T} → Fin j),
      0 < j ∧ (j : ℝ) ≤ 2 * T / d + 3 ∧ Function.Surjective r ∧
      (∀ l, |(y l : ℝ)| ≤ T + d) ∧
      (∀ l l', l < l' → (d : ℝ) ≤ (y l' : ℝ) - y l) ∧
      (∀ i : {i : ℤ // |(i : ℝ)| ≤ T}, |((i : ℤ) : ℝ) - y (r i)| ≤ d) := by
  classical
  let I := {i : ℤ // |(i : ℝ)| ≤ T}
  let : Finite I := bm_finite_height_window T
  let : Fintype I := Fintype.ofFinite I
  let S := (Finset.univ : Finset I).image (fun i => i.val / d)
  let e := S.orderEmbOfFin rfl
  have he (l : Fin S.card) : ∃ i : I, i.val / d = e l := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (S.orderEmbOfFin_mem rfl l)
    exact ⟨i, hi⟩
  have hsite (i : I) : ∃ l : Fin S.card, e l = i.val / d := by
    apply (show i.val / d ∈ Set.range e from (S.range_orderEmbOfFin rfl).symm ▸ ?_)
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  choose r hr using hsite
  have hsurj : Function.Surjective r := by
    intro l
    obtain ⟨i, hi⟩ := he l
    exact ⟨i, e.injective ((hr i).trans hi)⟩
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hf (i : I) : |((i.val / d : ℤ) : ℝ)| ≤ T / d + 1 := by
    have hlo : (0 : ℝ) ≤ (i.val : ℝ) - (i.val / d : ℤ) * (d : ℝ) := by
      exact_mod_cast (bm_floor_spacing i.val d hd).1
    have hhi : (i.val : ℝ) - (i.val / d : ℤ) * (d : ℝ) < d := by
      exact_mod_cast (bm_floor_spacing i.val d hd).2
    have hb := abs_le.mp i.property
    apply abs_le.mpr
    constructor
    · have h' : (-(T / d + 1)) * (d : ℝ) ≤ (i.val / d : ℤ) * (d : ℝ) := by
        rw [show -(T / d + 1) * (d : ℝ) = -T - d by field_simp; ring]
        linarith only [hb.1, hhi]
      exact le_of_mul_le_mul_right h' hdR
    · apply (le_div_iff₀ hdR).mpr (show (i.val / d : ℤ) * (d : ℝ) ≤ T by
        linarith only [hb.2, hlo]) |>.trans
      linarith
  let b := ⌊T / (d : ℝ) + 1⌋
  have hb₀ : 0 ≤ b := Int.floor_nonneg.mpr (by positivity)
  have hc : S ⊆ Finset.Icc (-b) b := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    have hh := abs_le.mp (hf i)
    have hlo : -(i.val / d) ≤ b := by
      apply Int.le_floor.mpr
      rw [Int.cast_neg]
      linarith only [hh.1]
    exact Finset.mem_Icc.mpr ⟨by omega, Int.le_floor.mpr hh.2⟩
  have hcard : (S.card : ℝ) ≤ 2 * T / (d : ℝ) + 3 := by
    have h := Finset.card_le_card hc
    rw [Int.card_Icc] at h
    have hnn : 0 ≤ b + 1 - -b := by omega
    have hi : (S.card : ℤ) ≤ b + 1 - -b := by
      rw [← Int.toNat_of_nonneg hnn]
      exact_mod_cast h
    have hh : (S.card : ℝ) ≤ (b : ℝ) + 1 - -(b : ℝ) := by exact_mod_cast hi
    have hfloor : (b : ℝ) ≤ T / (d : ℝ) + 1 := Int.floor_le _
    linarith only [hh, hfloor, show 2 * T / (d : ℝ) = 2 * (T / d) by ring]
  refine ⟨S.card, fun l => e l * d, r, ?_, hcard, hsurj, ?_, ?_, ?_⟩
  · have i₀ : I := ⟨0, by simpa only [Int.cast_zero, abs_zero] using hT⟩
    exact Nat.zero_lt_of_lt (r i₀).isLt
  · intro l
    obtain ⟨i, hi⟩ := he l
    change |((e l * d : ℤ) : ℝ)| ≤ T + d
    rw [← hi, Int.cast_mul, abs_mul, abs_of_pos hdR]
    exact (mul_le_mul_of_nonneg_right (hf i) hdR.le).trans_eq (by field_simp)
  · intro l l' hll
    have he' : (1 : ℤ) ≤ e l' - e l := by have := e.strictMono hll; omega
    have heR : (1 : ℝ) ≤ (e l' : ℤ) - (e l : ℤ) := by exact_mod_cast he'
    simpa only [Int.cast_mul, sub_mul, one_mul] using mul_le_mul_of_nonneg_right heR hdR.le
  · intro i
    change |(i.val : ℝ) - ((e (r i) * d : ℤ) : ℝ)| ≤ d
    rw [hr, Int.cast_mul]
    have hlo : (0 : ℝ) ≤ (i.val : ℝ) - (i.val / d : ℤ) * (d : ℝ) := by
      exact_mod_cast (bm_floor_spacing i.val d hd).1
    have hhi : (i.val : ℝ) - (i.val / d : ℤ) * (d : ℝ) < d := by
      exact_mod_cast (bm_floor_spacing i.val d hd).2
    exact (abs_of_nonneg hlo).trans_le hhi.le

end FPPCurvature
