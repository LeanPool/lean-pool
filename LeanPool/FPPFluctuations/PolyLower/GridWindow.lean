/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.PolyLower.Grid
public import LeanPool.FPPFluctuations.PolyLower.ChangeSum
import LeanPool.FPPFluctuations.Tube.Geometry

/-! # The resampling window and residue classes -/

@[expose] public section

noncomputable section

open IsotropicVariance IsotropicVariance.Paper Set Metric
open FPPFluctuations.Strip FPPFluctuations.Tube

namespace FPPFluctuations.PolyLower

/-- Grid indices in the longitudinal and transverse windows, with one extra
mesh unit in the transverse coordinate for rounding. -/
def polyWindow (h n : ℝ) : Finset GridIndex :=
  gridBox 0 ⌈n / h⌉₊ ⌈n ^ ((9 : ℝ) / 10) / h + 1⌉₊

theorem polyWindow_card_le {h n : ℝ} (hh : 0 < h) (hn : 1 ≤ n) :
    ((polyWindow h n).card : ℝ) ≤
      (2 / h + 3) * (2 / h + 5) * n ^ ((19 : ℝ) / 10) := by
  have hn0 := zero_lt_one.trans_le hn
  let v := n ^ ((9 : ℝ) / 10)
  have hv : 1 ≤ v := Real.one_le_rpow hn (by norm_num)
  have h1 := (Nat.ceil_lt_add_one (div_nonneg hn0.le hh.le)).le
  have h2 := (Nat.ceil_lt_add_one (show 0 ≤ v / h + 1 by positivity)).le
  have hL : 2 * (⌈n / h⌉₊ : ℝ) + 1 ≤ (2 / h + 3) * n := by
    have hId : 2 / h * n = 2 * (n / h) := by ring
    rw [add_mul, hId]
    linarith only [h1, hn]
  have hW : 2 * (⌈v / h + 1⌉₊ : ℝ) + 1 ≤ (2 / h + 5) * v := by
    have hId : 2 / h * v = 2 * (v / h) := by ring
    rw [add_mul, hId]
    linarith only [h2, hv]
  rw [polyWindow, card_gridBox]
  push_cast
  calc
    _ ≤ ((2 / h + 3) * n) * ((2 / h + 5) * v) :=
      mul_le_mul hL hW (by positivity) (by positivity)
    _ = _ := by
      have hPow : n * v = n ^ ((19 : ℝ) / 10) := by
        dsimp only [v]
        conv_lhs => congr; rw [← Real.rpow_one n]
        rw [← Real.rpow_add hn0]
        norm_num
      rw [← hPow]
      ring

private theorem poly_abs_floor_le {x B : ℝ} (h : |x| ≤ B) :
    |(⌊x⌋ : ℝ)| ≤ B + 1 := by
  rcases abs_le.mp h with ⟨hl, hu⟩
  rw [abs_le]
  constructor
  · linarith only [hl, Int.lt_floor_add_one x]
  · linarith only [hu, Int.floor_le x]

open scoped Classical in
/-- Every longitudinal cut at a positive multiple of `4r` up to `n` provides
a distinct close passage in the window of a confined route. -/
theorem card_closePassage_ge {r n : ℝ} (hr : 2 ≤ r) (hn : 0 ≤ n)
    (γ : RectifiableCurve (Pt 1)) (hStart : γ.toFun 0 = 0)
    (hEnd : Pt.lon (γ.toFun 1) = n)
    (hConf : ∀ t ∈ Icc (0 : ℝ) 1, |trv (γ.toFun t)| ≤ n ^ ((9 : ℝ) / 10)) :
    ⌊n / (4 * r)⌋₊ ≤ ((polyWindow (r / 10) n).filter
      (fun i => closePassage γ (gridPoint (r / 10) i) r)).card := by
  let h := r / 10
  have hr0 : 0 < r := by linarith only [hr]
  have hh : 0 < h := by dsimp only [h]; positivity
  let k := ⌊n / (4 * r)⌋₊
  let row (j : Fin k) : ℤ := 40 * ((j.val : ℤ) + 1)
  have hHit (j : Fin k) : ∃ t ∈ Icc (0 : ℝ) 1, Pt.lon (γ.toFun t) = h * row j := by
    have hc : ContinuousOn (fun s => Pt.lon (γ.toFun s)) (Icc 0 1) :=
      Pt.continuous_lon.comp_continuousOn γ.continuousOn
    apply intermediate_value_Icc zero_le_one hc
    change h * row j ∈ Icc (Pt.lon (γ.toFun 0)) (Pt.lon (γ.toFun 1))
    rw [hStart, hEnd, Pt.lon_zero]
    have hj : (j.val : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast j.isLt
    have hk := (le_div_iff₀ (show 0 < 4 * r by positivity)).mp
      (Nat.floor_le (div_nonneg hn (by positivity) : 0 ≤ n / (4 * r)))
    have he : h * row j = (4 * r) * ((j.val : ℝ) + 1) := by
      dsimp only [row, h]
      push_cast
      ring
    rw [he]
    exact ⟨by positivity, (mul_le_mul_of_nonneg_left hj (by positivity)).trans (by rwa [mul_comm])⟩
  choose t ht hlon using hHit
  let i := fun j : Fin k => gridFloor h (γ.toFun (t j))
  have hi1 (j : Fin k) : (i j).1 = row j := by
    change ⌊Pt.lon (γ.toFun (t j)) / h⌋ = _
    rw [hlon, mul_div_cancel_left₀ _ hh.ne', Int.floor_intCast]
  have hinj : Function.Injective i := by
    intro j j' he
    have hh := congrArg Prod.fst he
    rw [hi1, hi1] at hh
    apply Fin.ext
    dsimp only [row] at hh
    omega
  have hmem (j : Fin k) : i j ∈ (polyWindow h n).filter
      (fun i => closePassage γ (gridPoint h i) r) := by
    have hrow : 0 ≤ (row j : ℝ) := by dsimp only [row]; push_cast; positivity
    have hrow' : h * row j ≤ n := by
      have hj : (j.val : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast j.isLt
      have hk := (le_div_iff₀ (show 0 < 4 * r by positivity)).mp
        (Nat.floor_le (div_nonneg hn (by positivity) : 0 ≤ n / (4 * r)))
      have he : h * row j = (4 * r) * ((j.val : ℝ) + 1) := by
        dsimp only [row, h]
        push_cast
        ring
      rw [he]
      exact (mul_le_mul_of_nonneg_left hj (by positivity)).trans (by rwa [mul_comm])
    apply Finset.mem_filter.mpr
    constructor
    · rw [polyWindow, mem_gridBox_iff]
      simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, hi1]
      constructor
      · exact_mod_cast (by
          rw [abs_of_nonneg hrow]
          exact ((le_div_iff₀ hh).mpr (by rwa [mul_comm])).trans (Nat.le_ceil _) :
            |(row j : ℝ)| ≤ (⌈n / h⌉₊ : ℝ))
      · have hv : |trv (γ.toFun (t j)) / h| ≤ n ^ ((9 : ℝ) / 10) / h := by
          rw [abs_div, abs_of_pos hh]
          exact div_le_div_of_nonneg_right (hConf _ (ht j)) hh.le
        exact_mod_cast (poly_abs_floor_le hv).trans (Nat.le_ceil _)
    · refine ⟨?_, t j, ht j, ?_⟩
      · intro hz
        have hdist := (tube_dist_bounds (gridPoint h (i j)) (0 : Pt 1)).1
        have hdist' : h * row j ≤ dist (gridPoint h (i j)) 0 := by
          simpa only [show Pt.lon (gridPoint h (i j)) = h * row j by rw [gridPoint, tube_lon_pt,
          hi1],
            Pt.lon_zero, sub_zero, abs_of_nonneg (mul_nonneg hh.le hrow)] using hdist
        rw [hStart, mem_closedBall, dist_comm] at hz
        have hR : 4 * r ≤ h * row j := by
          have hrowInt : (40 : ℤ) ≤ row j := by dsimp only [row]; omega
          convert mul_le_mul_of_nonneg_left (Int.cast_le.mpr hrowInt : (40 : ℝ) ≤ row j) hh.le using
          1
          dsimp only [h]
          ring
        linarith only [hR, hdist', hz, hr]
      · have he := dist_gridPoint_gridFloor_lt h hh (γ.toFun (t j))
        exact he.le.trans (by dsimp only [h]; linarith only [hr])
  have hsub : Finset.univ.image i ⊆ (polyWindow h n).filter
      (fun i => closePassage γ (gridPoint h i) r) := by
    rintro a ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
    exact hmem j
  simpa only [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] using
    Finset.card_le_card hsub

/-- Coordinatewise residues modulo the separation parameter. -/
def gridResidue {b : ℕ} (hb : 0 < b) (i : GridIndex) : Fin b × Fin b :=
  let f (z : ℤ) : Fin b := ⟨(z % b).toNat, by
    have hb' : (0 : ℤ) < b := by exact_mod_cast hb
    have h := Int.emod_lt_of_pos z hb'
    have h0 := Int.emod_nonneg z hb'.ne'
    omega⟩
  (f i.1, f i.2)

private theorem abs_sub_ge_modulus {b : ℕ} (hb : 0 < b) {i j : ℤ} (hne : i ≠ j)
    (he : i % (b : ℤ) = j % (b : ℤ)) : (b : ℤ) ≤ |i - j| := by
  have hId : i - j = (b : ℤ) * (i / (b : ℤ) - j / (b : ℤ)) := by
    have hi := Int.emod_add_mul_ediv i (b : ℤ)
    have hj := Int.emod_add_mul_ediv j (b : ℤ)
    calc
      _ = (i % (b : ℤ) + (b : ℤ) * (i / (b : ℤ))) -
          (j % (b : ℤ) + (b : ℤ) * (j / (b : ℤ))) := congrArg₂ (· - ·) hi.symm hj.symm
      _ = _ := by rw [he]; ring
  have hn : i / (b : ℤ) - j / (b : ℤ) ≠ 0 := by
    intro hz
    exact hne (sub_eq_zero.mp (by rw [hId, hz, mul_zero]))
  have h₁ : (1 : ℤ) ≤ |i / (b : ℤ) - j / (b : ℤ)| :=
    Int.add_one_le_iff.mpr (abs_pos.mpr hn)
  have hb' : (0 : ℤ) ≤ b := by exact_mod_cast hb.le
  rw [hId, abs_mul, abs_of_nonneg hb']
  exact le_mul_of_one_le_right hb' h₁

/-- Distinct centers in the same residue class are separated by at least the
modulus times the grid spacing. -/
theorem gridPoint_dist_ge_of_residue {b : ℕ} (hb : 0 < b) {h : ℝ} (hh : 0 < h)
    {i j : GridIndex} (hij : i ≠ j) (he : gridResidue hb i = gridResidue hb j) :
    h * b ≤ dist (gridPoint h i) (gridPoint h j) := by
  have hcast (a a' : ℤ) (he : (a % (b : ℤ)).toNat = (a' % (b : ℤ)).toNat) :
      a % (b : ℤ) = a' % (b : ℤ) := by
    have hb' : (b : ℤ) ≠ 0 := by exact_mod_cast hb.ne'
    have ha := Int.emod_nonneg a hb'
    have ha' := Int.emod_nonneg a' hb'
    omega
  have h1 := hcast i.1 j.1 (congrArg (fun x : Fin b × Fin b => x.1.val) he)
  have h2 := hcast i.2 j.2 (congrArg (fun x : Fin b × Fin b => x.2.val) he)
  have hscale {a a' : ℤ} (hne : a ≠ a') (he : a % (b : ℤ) = a' % (b : ℤ)) :
      h * b ≤ |h * a - h * a'| := by
    rw [← mul_sub, abs_mul, abs_of_pos hh]
    apply mul_le_mul_of_nonneg_left _ hh.le
    exact_mod_cast abs_sub_ge_modulus hb hne he
  by_cases hi : i.1 = j.1
  · have hj : i.2 ≠ j.2 := fun hh => hij (Prod.ext hi hh)
    exact (hscale hj h2).trans (by simpa only [gridPoint, tube_trv_pt] using
      (tube_dist_bounds (gridPoint h i) (gridPoint h j)).2.1)
  · exact (hscale hi h1).trans (by simpa only [gridPoint, tube_lon_pt] using
      (tube_dist_bounds (gridPoint h i) (gridPoint h j)).1)

end FPPFluctuations.PolyLower
