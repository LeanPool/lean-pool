/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ScPen.Defs
import LeanPool.FPPFluctuations.Lattice.ScUpper.Join
import LeanPool.FPPFluctuations.Lattice.ScCell.Estimate
import Mathlib.Algebra.Order.Round

/-! The integer cuts and common rounding offset in the middle-strip regime. -/

public section

namespace FPPLattice

open CurvatureVariance Filter
open scoped Topology

theorem sc_upper_middle_cut_limits (c : ℕ → ScStripFrame)
    (hn : Tendsto (fun j => (c j).n) atTop atTop) {τ : ℝ} (hτ : 0 < τ) (hτ' : τ < 1 / 4) :
    let s (j : ℕ) := ⌊τ * (c j).n⌋₊
    let N (j : ℕ) := (c j).n - 2 * s j
    (∀ j, s j + N j + s j = (c j).n) ∧
    (∀ᶠ j in atTop, τ / 2 ≤ (s j : ℝ) / (c j).n ∧ (s j : ℝ) / (c j).n ≤ τ) ∧
    Tendsto (fun j => (N j : ℝ) / (c j).n) atTop (𝓝 (1 - 2 * τ)) := by
  dsimp only
  let s (j : ℕ) := ⌊τ * (c j).n⌋₊
  let N (j : ℕ) := (c j).n - 2 * s j
  have hn₀ (j : ℕ) : 0 < ((c j).n : ℝ) :=
    Nat.cast_pos.mpr (zero_lt_one.trans_le (c j).hn)
  have hlo (j : ℕ) : τ * (c j).n - 1 ≤ s j := by
    have h := Nat.lt_floor_add_one (τ * (c j).n)
    linarith only [h]
  have hhi (j : ℕ) : (s j : ℝ) ≤ τ * (c j).n :=
    Nat.floor_le (mul_nonneg hτ.le (hn₀ j).le)
  have hsum (j : ℕ) : s j + N j + s j = (c j).n := by
    have h2 : (2 : ℝ) * s j ≤ (c j).n := by nlinarith only [hhi j, hτ', hn₀ j]
    have h2' : 2 * s j ≤ (c j).n := by exact_mod_cast h2
    dsimp only [N]
    omega
  have hreal (j : ℕ) : (N j : ℝ) = (c j).n - 2 * s j := by
    have h := congrArg (fun m : ℕ => (m : ℝ)) (hsum j)
    push_cast at h
    linarith only [h]
  have hnt : Tendsto (fun j => ((c j).n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  refine ⟨hsum, ?_, ?_⟩
  · filter_upwards [hnt.eventually_ge_atTop (2 / τ)] with j hj
    have hj' := (div_le_iff₀ hτ).1 hj
    exact ⟨(le_div_iff₀ (hn₀ j)).2 (by nlinarith only [hj', hlo j]),
      (div_le_iff₀ (hn₀ j)).2 (hhi j)⟩
  · have hinv := hnt.inv_tendsto_atTop
    have hl : Tendsto (fun j => (s j : ℝ) / (c j).n) atTop (𝓝 τ) := by
      have hh : Tendsto (fun j => τ - ((c j).n : ℝ)⁻¹) atTop (𝓝 τ) := by
        simpa only [sub_zero, Pi.inv_apply] using tendsto_const_nhds.sub hinv
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hh tendsto_const_nhds ?_ ?_
      · intro j
        apply (le_div_iff₀ (hn₀ j)).mpr
        rw [sub_mul, inv_mul_cancel₀ (hn₀ j).ne']
        exact hlo j
      · exact fun j => (div_le_iff₀ (hn₀ j)).2 (hhi j)
    have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_nhds.mul hl :
      Tendsto (fun j => 2 * ((s j : ℝ) / (c j).n)) atTop (𝓝 (2 * τ)))
    refine hlim.congr fun j => ?_
    rw [hreal, sub_div, div_self (hn₀ j).ne', mul_div_assoc]

theorem sc_upper_middle_coordinates (c : ScStripFrame) (μ : PtNorm 1)
    (s N : ℕ) (hs : s + N + s = c.n) (y i k : ℤ)
    (ht : c.t = (y : ℝ) / c.n) :
    let l := round (c.t * s)
    let o := vtx s l
    let p := o + vtx 0 i
    let q := o + vtx N k
    let r := vtx c.n y
    let shift := ((l : ℝ) - c.t * s) / c.width μ
    scCoordR c.n p = (s : ℝ) / c.n ∧ -scCoordR c.n (q - r) = (s : ℝ) / c.n ∧
    scCoordY c.t (c.width μ) p = c.startHeight μ i + shift ∧
    scCoordY c.t (c.width μ) (q - r) = c.endHeight μ N k + shift := by
  dsimp only
  have hn : (c.n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (zero_lt_one.trans_le c.hn))
  have hy : c.t * (c.n : ℝ) = y := by rw [ht, div_mul_cancel₀ _ hn]
  have hsI : (s : ℤ) + N + s = c.n := by exact_mod_cast hs
  have hsR : (s : ℝ) + N + s = c.n := by exact_mod_cast hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [scCoordR, vtx]
  · simp only [scCoordR, vtx, Prod.fst_sub, Prod.fst_add, Int.cast_sub, Int.cast_add,
    Int.cast_natCast]
    rw [← neg_div]
    congr 1
    linarith only [hsR]
  · simp only [scCoordY, vtx, Prod.fst_add, Prod.snd_add, Pi.add_apply, Int.cast_add,
      Int.cast_natCast, add_zero, ScStripFrame.startHeight, ← add_div]
    congr 1
    ring
  · simp only [scCoordY, vtx, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Prod.fst_add,
      Prod.snd_add, Pi.add_apply, Int.cast_sub, Int.cast_add, Int.cast_natCast,
      ScStripFrame.endHeight, ← add_div]
    congr 1
    nlinarith only [hy]

theorem sc_upper_middle_shift_le (c : ScStripFrame) (μ : PtNorm 1) (s : ℕ)
    (hw : 0 < c.width μ) :
    |((round (c.t * s) : ℤ) - c.t * s) / c.width μ| ≤ (1 / 2 : ℝ) / c.width μ := by
  rw [abs_div, abs_of_pos hw, abs_sub_comm]
  exact div_le_div_of_nonneg_right (abs_sub_round _) hw.le

end FPPLattice
