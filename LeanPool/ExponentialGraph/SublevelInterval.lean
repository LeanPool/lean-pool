/-
Copyright (c) 2026 Quanyu Tang, Lei Wu, and Shenhao Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang, Lei Wu, and Shenhao Xu
-/

/- Modified by Lean Pool for its pinned Lean and Mathlib versions. -/

module

public import LeanPool.ExponentialGraph.SublevelComplex
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Basic
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
import Mathlib.Tactic.Inclusion.Extension.Interval.BinarySplit
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Echelon.Zsqrtd

/-! # The one-dimensional complex sublevel bound -/

public section
namespace ExponentialGraph
open Set MeasureTheory

/-- Cover `[-R,R]` by clipped intervals of length at most `lam/(4L)` and
sum the short-interval bound. The last interval can be a singleton. -/
theorem volume_complex_sublevel_interval {f f' f'' : ℝ → ℂ} {R L lam η : ℝ}
    (hR : 0 ≤ R) (hL₀ : 0 < L) (hlam : 0 < lam) (hη : 0 ≤ η)
    (hd : ∀ t ∈ Icc (-R) R, HasDerivAt f (f' t) t)
    (hdd : ∀ t ∈ Icc (-R) R, HasDerivAt f' (f'' t) t)
    (hL : ∀ t ∈ Icc (-R) R, ‖f'' t‖ ≤ L) :
    volume {t ∈ Icc (-R) R | ‖f t‖ ≤ η ∧ lam ≤ ‖f' t‖} ≤
      ENNReal.ofReal (8 * (1 + 8 * R * L / lam) * η / lam) := by
  classical
  let δ := lam / (4 * L)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let p := ⌊2 * R / δ⌋₊
  let a := fun j : Fin (p + 1) ↦ -R + (j : ℝ) * δ
  let b := fun j : Fin (p + 1) ↦ min R (-R + ((j : ℝ) + 1) * δ)
  let S := fun j ↦ {t ∈ Icc (a j) (b j) | ‖f t‖ ≤ η ∧ lam ≤ ‖f' t‖}
  have hshort (j : Fin (p + 1)) : volume (S j) ≤ ENNReal.ofReal (8 * η / lam) := by
    have hab : Icc (a j) (b j) ⊆ Icc (-R) R := by
      apply Icc_subset_Icc
      · dsimp [a]; exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hδ.le)
      · exact min_le_left _ _
    apply volume_complex_sublevel_short (fun t ht ↦ hd t (hab ht))
      (fun t ht ↦ hdd t (hab ht)) (fun t ht ↦ hL t (hab ht)) hL₀ hlam hη
    have hb := min_le_right R (-R + ((j : ℝ) + 1) * δ)
    change min R (-R + ((j : ℝ) + 1) * δ) - (-R + (j : ℝ) * δ) ≤ δ
    linarith only [hb]
  have hcover : {t ∈ Icc (-R) R | ‖f t‖ ≤ η ∧ lam ≤ ‖f' t‖} ⊆ ⋃ j, S j := by
    intro t ht
    have htI : t ∈ Icc (-R) R := ht.1
    let q := (t + R) / δ
    have hq : 0 ≤ q := (div_nonneg (by linarith only [htI.1]) hδ.le)
    have hqp : q ≤ 2 * R / δ := by
      apply div_le_div_of_nonneg_right _ hδ.le
      linarith only [htI.2]
    let j : Fin (p + 1) := ⟨⌊q⌋₊, Nat.lt_succ_of_le (Nat.floor_mono hqp)⟩
    apply Set.mem_iUnion.mpr
    refine ⟨j, ?_, ht.2⟩
    have hj₁ : (j : ℝ) ≤ q := Nat.floor_le hq
    have hj₂ : q < (j : ℝ) + 1 := Nat.lt_floor_add_one _
    have h₁ := (le_div_iff₀ hδ).1 hj₁
    have h₂ := (div_lt_iff₀ hδ).1 hj₂
    exact ⟨by dsimp [a]; linarith only [h₁], le_min htI.2 (by linarith only [h₂])⟩
  have hp : (p : ℝ) ≤ 8 * R * L / lam := by
    refine (Nat.floor_le (show 0 ≤ 2 * R / δ by positivity)).trans ?_
    dsimp [δ]
    rw [div_div_eq_mul_div]
    ring_nf
    rfl
  calc
    _ ≤ volume (⋃ j, S j) := measure_mono hcover
    _ ≤ ∑' j, volume (S j) := measure_iUnion_le _
    _ ≤ ∑' _j : Fin (p + 1), ENNReal.ofReal (8 * η / lam) := tsum_le_tsum hshort
    _ = ENNReal.ofReal ((p + 1 : ℝ) * (8 * η / lam)) := by
      rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      push_cast
      rfl
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have h := mul_le_mul_of_nonneg_right (add_le_add_left hp 1)
        (show 0 ≤ 8 * η / lam by positivity)
      exact h.trans_eq (by ring)

end ExponentialGraph
