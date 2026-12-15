/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowWidth.Envelope
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Iterating an envelope bound over a finite interval

A bound for the shrink factor and the delay on an interval yields a fixed grid
on that interval. Both cases in `power.tex`, lines 640–658, use the same grid
estimate.
-/

public section

namespace FPPLattice

open CurvatureVariance Set Filter

/-- A window shrink bound at an intermediate time controls the envelope one unit later.
The source time can be moved earlier and the target time later by monotonicity. -/
theorem pow_widthEnvelope_le_exp_mul_of_shrink (μ : PtNorm 1) (t : Icc (-1 : ℝ) 1) (l₀ : ℝ)
    {x s l y : Ici l₀} (hxs : x ≤ s) (hsl : s ≤ l)
    (hly : (l : ℝ) + 1 ≤ (y : ℝ)) {k q : ℝ} (hk : k ≤ 1) (hq : q ≤ Real.exp (-k))
    (hshrink : powWidth μ t l ≤ q * powWidthEnvelope μ t l₀ s) :
    powWidthEnvelope μ t l₀ y ≤ Real.exp (-k) * powWidthEnvelope μ t l₀ x := by
  have hl : (l : ℝ) ≤ (l : ℝ) + 1 := by linarith
  let m : Ici l₀ := ⟨(l : ℝ) + 1, l.property.trans hl⟩
  have hxm := pow_widthEnvelope_antitone μ t l₀ hxs
  have hxl := pow_widthEnvelope_antitone μ t l₀ (hxs.trans hsl)
  calc
    _ ≤ powWidthEnvelope μ t l₀ m := pow_widthEnvelope_antitone μ t l₀ hly
    _ ≤ max (Real.exp (-1) * powWidthEnvelope μ t l₀ l) (powWidth μ t l) :=
      pow_widthEnvelope_add_one_le μ t l₀ l m.property
    _ ≤ _ := max_le
      (mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg hk)) hxl
        (pow_widthEnvelope_nonneg μ t l₀ l) (Real.exp_pos _).le)
      (hshrink.trans (mul_le_mul hq hxm (pow_widthEnvelope_nonneg μ t l₀ s) (Real.exp_pos _).le))

/-- Iteration along a mesh of spacing `D` loses at most one step to rounding. -/
theorem pow_width_le_of_envelope_grid (μ : PtNorm 1) (t : Icc (-1 : ℝ) 1)
    {l₀ a b D k : ℝ} (ha : l₀ ≤ a) (hab : a ≤ b) (hD : 0 < D) (hk : 0 ≤ k)
    (hstep : ∀ (x : Ici l₀), a ≤ (x : ℝ) → (x : ℝ) + D ≤ b →
      ∀ hx : l₀ ≤ (x : ℝ) + D,
        powWidthEnvelope μ t l₀ ⟨(x : ℝ) + D, hx⟩ ≤ Real.exp (-k) * powWidthEnvelope μ t l₀ x) :
    powWidth μ t b ≤ 4 * Real.exp (-k * ((b - a) / D - 1)) := by
  have hgrid : ∀ n : ℕ, a + (n : ℝ) * D ≤ b → ∀ hn : l₀ ≤ a + (n : ℝ) * D,
      powWidthEnvelope μ t l₀ ⟨a + (n : ℝ) * D, hn⟩ ≤ 4 * Real.exp (-k * (n : ℝ)) := by
    intro n
    induction n with
    | zero =>
      intro _ hn
      simpa only [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] using
        pow_widthEnvelope_le_four μ t l₀ ⟨a + ((0 : ℕ) : ℝ) * D, hn⟩
    | succ n ih =>
      intro hbound hn
      have hnext : a + ((n + 1 : ℕ) : ℝ) * D = (a + (n : ℝ) * D) + D := by
        push_cast
        ring
      have hna : a ≤ a + (n : ℝ) * D := le_add_of_nonneg_right (by positivity)
      rw [hnext] at hbound
      have hbase := ih ((le_add_of_nonneg_right hD.le).trans hbound) (ha.trans hna)
      have hcontract := hstep ⟨a + (n : ℝ) * D, ha.trans hna⟩ hna hbound
        ((ha.trans hna).trans (le_add_of_nonneg_right hD.le))
      calc
        _ ≤ Real.exp (-k) * powWidthEnvelope μ t l₀ ⟨a + (n : ℝ) * D, ha.trans hna⟩ := by
          simpa only [Subtype.mk.injEq, hnext] using hcontract
        _ ≤ Real.exp (-k) * (4 * Real.exp (-k * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hbase (Real.exp_pos _).le
        _ = _ := by
          rw [show -k * ((n + 1 : ℕ) : ℝ) = -k + (-k * (n : ℝ)) by push_cast; ring, Real.exp_add]
          ring
  let n := ⌊(b - a) / D⌋₊
  have hfloor : (n : ℝ) ≤ (b - a) / D := Nat.floor_le (div_nonneg (sub_nonneg.mpr hab) hD.le)
  have hbound : a + (n : ℝ) * D ≤ b := by
    have := (le_div_iff₀ hD).mp hfloor
    linarith only [this]
  have hna : a ≤ a + (n : ℝ) * D := le_add_of_nonneg_right (by positivity)
  have hround : (b - a) / D - 1 ≤ (n : ℝ) := by
    have := Nat.lt_floor_add_one ((b - a) / D)
    dsimp [n]
    linarith only [this]
  let B : Ici l₀ := ⟨b, ha.trans hab⟩
  calc
    _ ≤ powWidthEnvelope μ t l₀ B := pow_width_le_envelope μ t l₀ B
    _ ≤ powWidthEnvelope μ t l₀ ⟨a + (n : ℝ) * D, ha.trans hna⟩ :=
      pow_widthEnvelope_antitone μ t l₀ hbound
    _ ≤ 4 * Real.exp (-k * (n : ℝ)) := hgrid n hbound (ha.trans hna)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hround (neg_nonpos.mpr hk))) (by norm_num)

theorem pow_width_le_exp_of_shrink
    (μ : PtNorm 1) (l₀ L ε : ℝ) (hL : 0 < L) (hε : 0 < ε)
    (hshrink : ∀ᶠ l : ℝ in atTop, ∀ t : Set.Icc (-1 : ℝ) 1,
      ∃ (hl : l₀ ≤ l - L), powWidth μ t l ≤ (1 - ε) * powWidthEnvelope μ t l₀ ⟨l - L, hl⟩) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ α ≤ 1 ∧
      ∀ᶠ l : ℝ in atTop, ∀ t : Set.Icc (-1 : ℝ) 1, powWidth μ t l ≤ C * Real.exp (-α * l) := by
  obtain ⟨A, hA⟩ := eventually_atTop.1 hshrink
  let a := max l₀ A
  let D := L + 1
  let k := min 1 ε
  have ha : l₀ ≤ a := le_max_left _ _
  have hD : 0 < D := add_pos hL zero_lt_one
  have hk : 0 < k := lt_min zero_lt_one hε
  have hk₁ : k ≤ 1 := min_le_left _ _
  have hq : 1 - ε ≤ Real.exp (-k) := calc
    _ ≤ -k + 1 := by linarith only [min_le_right (1 : ℝ) ε]
    _ ≤ _ := Real.add_one_le_exp _
  refine ⟨4 * Real.exp (k * (a / D + 1)), k / D, by positivity, div_pos hk hD, ?_,
    eventually_atTop.2 ⟨a, fun b hb t => ?_⟩⟩
  · exact (div_le_one hD).mpr (hk₁.trans (le_add_of_nonneg_left hL.le))
  · have hgrid := pow_width_le_of_envelope_grid μ t ha hb hD hk.le
        (fun x hx _ hy => ?_)
    · refine hgrid.trans_eq ?_
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    · let l : Ici l₀ := ⟨(x : ℝ) + L, x.property.trans (le_add_of_nonneg_right hL.le)⟩
      have hlA : A ≤ (l : ℝ) :=
        ((le_max_right _ _).trans hx).trans (le_add_of_nonneg_right hL.le)
      obtain ⟨hs, hsh⟩ := hA l hlA t
      have hxs : (x : ℝ) ≤ (l : ℝ) - L := by dsimp [l]; linarith
      have hsl : (l : ℝ) - L ≤ (l : ℝ) := sub_le_self _ hL.le
      have hly : (l : ℝ) + 1 ≤ (x : ℝ) + D := by dsimp [l, D]; linarith
      exact pow_widthEnvelope_le_exp_mul_of_shrink μ t l₀
        (x := x) (s := ⟨(l : ℝ) - L, hs⟩) (l := l) (y := ⟨(x : ℝ) + D, hy⟩)
        hxs hsl hly hk₁ hq hsh

end FPPLattice
