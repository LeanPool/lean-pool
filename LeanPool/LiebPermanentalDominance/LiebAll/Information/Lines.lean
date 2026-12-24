/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Information.Rate
public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.GainCheck
import Mathlib.Tactic.FieldSimp

/-! # Two affine minorants of the reciprocal moments on each interval

Use a depth-24 continued fraction on the first three moments. A
single tangent of the reciprocal function covers every higher moment.
-/

public section
namespace Lieb.Information
open Gaussian Scalar

/-- The denominator of the uniform parameter grid in the information estimate. -/
@[expose] def grid : ℕ := 640
/-- The rational parameter at the specified grid index. -/
@[expose] def point (i : ℕ) : Frac := ⟨i,grid,by decide⟩
/-- The grid value computed by a finite rational pivot search. -/
@[expose] def digit (i k : ℕ) : Frac :=
  ⟨pivot k (grid-i) (i+1) (10^11) 24 0 * grid, 10^11*(i+1), by positivity⟩

/-- The interior indices where a full adjacent grid interval is available. -/
@[expose] def OnGrid (i : ℕ) := 0 < i ∧ i+1 < grid

variable {i : ℕ} {t : ℝ}

theorem endpoints (hi : OnGrid i) :
    0 < (point i).val ∧ (point i).val < (point (i + 1)).val ∧ (point (i + 1)).val < 1 := by
  have hl := hi.1
  have hr := hi.2
  simp only [point, Frac.val_mk]
  have hg : 0 < (grid : ℝ) := by unfold grid; positivity
  exact ⟨by positivity, div_lt_div_of_pos_right (by norm_cast; omega) hg,
    (div_lt_one hg).mpr (by exact_mod_cast hr)⟩

theorem digit_le (hi : OnGrid i) (hl : (point i).val ≤ t) (hh : t ≤ (point (i + 1)).val)
    (k : ℕ) : k.factorial * (digit i k).val ≤ inverseMass k t := by
  obtain ⟨h₁,h₂,h₃⟩ := endpoints hi
  let u := (1-(point i).val)/(point (i + 1)).val
  have hu : 0 < u := div_pos (sub_pos.mpr (h₂.trans h₃)) (h₁.trans h₂)
  have hg : 0 < (grid:ℝ) := by unfold grid; positivity
  have he : ((i+1:ℕ):ℝ) * u = (↑(grid-i : ℕ) : ℝ) := by
    simp only [u, point, Frac.val_mk, Nat.cast_sub (show i ≤ grid by have := hi.2; omega)]
    field_simp
  have h := reciprocal_bound k (grid-i) (i+1) (10^11) 24 hu (by omega) (by decide) he
  refine le_trans ?_ (inverse_lower k (h₁.trans_le hl) (hh.trans_lt h₃) hl hh)
  refine le_trans ?_ (div_le_div_of_nonneg_right h (h₁.trans h₂).le)
  apply le_of_eq
  simp only [digit, Frac.val_mk, point, Nat.cast_mul]
  field_simp

/-- The intercept and slope parameters of one bound in the information estimate. -/
structure Line where
  /-- The additive parameter of the line. -/
  m : Frac
  /-- The slope parameter of the line. -/
  v : Frac

/-- The rational tail parameter chosen from the grid location and line slope. -/
@[expose] def tailPoint (l v : Frac) :=
  let a := 1 / (1+3*l)
  if (a*a).le v then a else v.min 1

/-- Builds the bound from its grid location, slope and chosen tail parameter. -/
@[expose] def makeLine (i : ℕ) (v : Frac) : Line :=
  let l := point i
  let a := tailPoint l v
  let tail := 2*a - a*a + 3*l*(v-a*a)
  ⟨((digit i 0).min (digit i 1 + v*l)).min ((digit i 2 + 2*v*l).min tail),v⟩

/-- The line obtained by taking the difference of consecutive grid digits. -/
@[expose] def candidate (i j : ℕ) :=
  makeLine i ((digit i j - digit i (j+1)) / point i)

theorem three : (3 : Frac).val = 3 := by simpa using Frac.val_lit 3

theorem tailPoint_spec (l v : Frac) :
    (tailPoint l v).val ≤ 1 ∧ (tailPoint l v).val^2 ≤ v.val := by
  have h : 0 < (1 + 3 * l).val := by
    rw [Frac.val_add, Frac.one]
    exact add_pos_of_pos_of_nonneg one_pos (Frac.nonneg _)
  simp only [tailPoint]
  split
  · rename_i ha
    rw [Frac.le_iff, Frac.val_mul, ← sq] at ha
    refine ⟨?_,ha⟩
    rw [Frac.val_div _ h, Frac.one]
    apply div_le_one_of_le₀ _ h.le
    rw [Frac.val_add, Frac.one]; exact le_add_of_nonneg_right (Frac.nonneg _)
  · rw [Frac.val_min, Frac.one]
    have hn := le_min v.nonneg (zero_le_one' ℝ)
    have hu := min_le_right v.val (1:ℝ)
    exact ⟨hu, by nlinarith [min_le_left v.val (1:ℝ)]⟩

theorem makeLine_sound (hi : OnGrid i) (v : Frac) (hl : (point i).val ≤ t)
    (hh : t ≤ (point (i + 1)).val) :
    Radial (test t (makeLine i v).m.val (makeLine i v).v.val) := by
  obtain ⟨h₁,h₂,h₃⟩ := endpoints hi
  have ht := h₁.trans_le hl
  have hu := hh.trans_lt h₃
  let a := tailPoint (point i) v
  have ha := tailPoint_spec (point i) v
  have ha' : (a*a).val ≤ (2*a).val := by
    rw [Frac.val_mul, Frac.val_mul, Frac.two]
    have := a.nonneg
    nlinarith [show a.val ≤ 1 from ha.1]
  have hb : (a*a).val ≤ v.val := by rw [Frac.val_mul, ← sq]; exact ha.2
  apply test_radial ht hu
  intro k
  have hv := v.nonneg
  have hvt := mul_le_mul_of_nonneg_left hl hv
  by_cases hk : k < 3
  · refine le_trans ?_ (digit_le hi hl hh k)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp only [makeLine, Frac.val_min, Frac.val_add, Frac.val_mul, Frac.two]
    rw [sub_le_iff_le_add]
    interval_cases k
    · exact (min_le_of_left_le (min_le_left _ _)).trans (by simp)
    · exact min_le_of_left_le (min_le_of_right_le (by push_cast; linarith))
    · exact min_le_of_right_le (min_le_of_left_le (by push_cast; linarith))
  · refine le_trans ?_ (inverse_tangent k ht hu a.val)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [sub_le_iff_le_add]
    simp only [makeLine, Frac.val_min]
    refine min_le_of_right_le (min_le_of_right_le ?_)
    rw [Frac.val_add, Frac.val_sub ha', Frac.val_mul, Frac.val_mul, Frac.val_mul, Frac.two,
      Frac.val_mul, Frac.val_sub hb, Frac.val_mul]
    have hk' : (3:ℝ) ≤ k := by exact_mod_cast Nat.le_of_not_lt hk
    have hw := mul_le_mul (show 3 * (point i).val ≤ (k:ℝ)*t by gcongr)
      (le_refl (v.val-a.val^2)) (sub_nonneg.mpr (show a.val^2 ≤ v.val from ha.2))
      (by positivity)
    change 2*a.val - a.val*a.val + (3:Frac).val*(point i).val*(v.val-a.val*a.val) ≤ _
    rw [three]
    linarith

end Lieb.Information
