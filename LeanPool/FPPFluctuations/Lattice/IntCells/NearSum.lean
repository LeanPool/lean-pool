/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntCoordinates.Frame
public import Mathlib.MeasureTheory.Measure.Restrict
import LeanPool.FPPFluctuations.Lattice.ScTightGlobal.Sum
import Mathlib.Tactic.Linarith

/-! Summing nearby cells at a tail parameter depending on the deficit and cell separation. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory Set
open scoped ENNReal

theorem intCell_near_sum (P : Measure (Config 1)) (B C : ℝ) (hB : 0 < B) (hC : 0 < C) :
    ∃ A β L : ℝ, 0 < A ∧ 0 < β ∧ 1 ≤ L ∧
      ∀ (i : ℤ) (Y : Vertex 1 → ℝ) (Q : Vertex 1 → Vertex 1 → Prop)
        (cost : Config 1 → Vertex 1 → Vertex 1 → ℝ),
      (∀ j : ℤ, ∀ u : ℝ, 1 ≤ u →
        P {ω | ∃ x y : Vertex 1, Q x y ∧ Y x ∈ Icc (i : ℝ) (i + 1) ∧
          Y y ∈ Icc (j : ℝ) (j + 1) ∧
          cost ω x y < |Y y - Y x| - C - C * u ^ 2 * (1 + Real.sqrt |(j : ℝ) - i|)} ≤
          ENNReal.ofReal (B * Real.exp (-u))) →
      ∀ v : ℝ, L ≤ v →
        P {ω | ∃ x y : Vertex 1, Q x y ∧ Y x ∈ Icc (i : ℝ) (i + 1) ∧
          cost ω x y < |Y y - Y x| / 2 - v} ≤
          ENNReal.ofReal (A * Real.exp (-(β * v ^ (1 / 4 : ℝ)))) := by
  let δ := min 1 (1 / (16 * C))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδC : 16 * (C * δ) ≤ 1 := by
    have hh := (le_div_iff₀ (show 0 < 16 * C by positivity)).1 (min_le_right 1 (1 / (16 * C)))
    linarith only [hh, show δ * (16 * C) = 16 * (C * δ) by ring]
  have hδ₂ : C * δ ^ 2 ≤ 1 / 16 := by
    have hh := mul_le_mul_of_nonneg_left hδ₁ (show 0 ≤ C * δ by positivity)
    nlinarith only [hδC, hh]
  obtain ⟨A, hA, hsum⟩ := sc_tight_exists_sum_bound P hB hδ
  let L := δ⁻¹ ^ (4 : ℕ) + 2 * C + 4
  have hL : 1 ≤ L := by dsimp [L]; linarith only [hC, show 0 ≤ δ⁻¹ ^ (4 : ℕ) by positivity]
  refine ⟨A, δ / 3, L, hA, by positivity, hL, ?_⟩
  intro i Y Q cost htail v hv
  have hv₁ := hL.trans hv
  have hv₀ := zero_le_one.trans hv₁
  let f (k : ℤ) := 1 + v + |(k : ℝ)|
  let u (k : ℤ) := δ * f k ^ (1 / 4 : ℝ)
  let E (k l : ℤ) : Set (Config 1) :=
    if l = 0 then {ω | ∃ x y : Vertex 1, Q x y ∧ Y x ∈ Icc (i : ℝ) (i + 1) ∧
      Y y ∈ Icc ((i + k : ℤ) : ℝ) (((i + k : ℤ) : ℝ) + 1) ∧
      cost ω x y < |Y y - Y x| - C - C * u k ^ 2 * (1 + Real.sqrt |(k : ℝ)|)}
    else ∅
  have hf (k : ℤ) : 1 ≤ f k := by dsimp [f]; linarith only [hv₀, abs_nonneg (k : ℝ)]
  have hu (k : ℤ) : 1 ≤ u k := by
    have hbase : δ⁻¹ ^ (4 : ℕ) ≤ f k := by
      dsimp [L] at hv
      dsimp [f]
      linarith only [hv, hC, abs_nonneg (k : ℝ)]
    have hh := Real.rpow_le_rpow (by positivity : 0 ≤ δ⁻¹ ^ (4 : ℕ)) hbase
      (show 0 ≤ (1 / 4 : ℝ) by norm_num)
    rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ δ⁻¹)] at hh
    norm_num at hh
    dsimp only [u]
    calc
      1 = δ * δ⁻¹ := (mul_inv_cancel₀ hδ.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hh hδ.le
  have hE (k l : ℤ) : P (E k l) ≤ ENNReal.ofReal
      (B * Real.exp (-(δ * (1 + v + |(k : ℝ)| + |(l : ℝ)|) ^ (1 / 4 : ℝ)))) := by
    by_cases hl : l = 0
    · subst l
      have hh := htail (i + k) (u k) (hu k)
      rw [Int.cast_add, add_sub_cancel_left] at hh
      simpa only [E, ite_eq_left rfl, Int.cast_add, Int.cast_zero, abs_zero, add_zero, u,
        f] using hh
    · simp [E, hl]
  refine (measure_mono (t := ⋃ k, ⋃ l, E k l) ?_).trans ((hsum v hv₀ E hE).trans ?_)
  · rintro ω ⟨x, y, hQ, hx, hbad⟩
    let j := ⌊Y y⌋
    let k := j - i
    have hy : Y y ∈ Icc (j : ℝ) (j + 1) := ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩
    have hk : |(k : ℝ)| ≤ |Y y - Y x| + 1 := by
      rw [Int.cast_sub]
      have hxy : |((j : ℝ) - i) - (Y y - Y x)| ≤ 1 :=
        abs_le.mpr ⟨by linarith only [hy.2, hx.1], by linarith only [hy.1, hx.2]⟩
      have hh := abs_add_le (((j : ℝ) - i) - (Y y - Y x)) (Y y - Y x)
      rw [sub_add_cancel] at hh
      linarith only [hh, hxy]
    have hroot : 1 + Real.sqrt |(k : ℝ)| ≤ 2 * Real.sqrt (f k) := by
      have ha := Real.sqrt_le_sqrt (hf k)
      rw [Real.sqrt_one] at ha
      have hb := Real.sqrt_le_sqrt (show |(k : ℝ)| ≤ f k by dsimp [f]; linarith only [hv₀])
      linarith only [ha, hb]
    have hu₂ : u k ^ 2 = δ ^ 2 * Real.sqrt (f k) := by
      dsimp only [u]
      rw [mul_pow, ← Real.rpow_mul_natCast (zero_le_one.trans (hf k)), Real.sqrt_eq_rpow]
      norm_num
    have herr : C * u k ^ 2 * (1 + Real.sqrt |(k : ℝ)|) ≤ f k / 8 := calc
      _ ≤ C * u k ^ 2 * (2 * Real.sqrt (f k)) :=
        mul_le_mul_of_nonneg_left hroot (by positivity)
      _ = 2 * (C * δ ^ 2) * f k := by
        rw [hu₂]
        calc
          _ = 2 * (C * δ ^ 2) * (Real.sqrt (f k) ^ 2) := by ring
          _ = _ := by rw [Real.sq_sqrt (zero_le_one.trans (hf k))]
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_right hδ₂ (zero_le_one.trans (hf k))
        linarith only [hh]
    have hL' : 2 * C + 4 ≤ v := by
      dsimp [L] at hv
      linarith only [hv, show 0 ≤ δ⁻¹ ^ (4 : ℕ) by positivity]
    have hfinal : cost ω x y < |Y y - Y x| - C - C * u k ^ 2 * (1 + Real.sqrt |(k : ℝ)|) := by
      dsimp only [f] at herr
      linarith only [hbad, herr, hk, hL', hC, abs_nonneg (Y y - Y x)]
    have hjk : i + k = j := by dsimp [k]; omega
    refine mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨0, ?_⟩⟩
    dsimp only [E]
    rw [ite_eq_left rfl]
    exact ⟨x, y, hQ, hx, hjk.symm ▸ hy, hfinal⟩
  · apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ hA.le
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hv₀ (by linarith) (by norm_num)) (by positivity))

end FPPLattice
