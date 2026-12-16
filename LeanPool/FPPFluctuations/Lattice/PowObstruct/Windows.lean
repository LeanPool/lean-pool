/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integer windows for the progression of starts and the average over pin centers
(power.tex, line 540). -/

public section

namespace FPPLattice

/-- The progression starts at the greatest integer at most (-w/32). -/
@[expose] noncomputable def powObstructStart (w : ℝ) (m r : ℕ) : ℤ :=
  -⌈w / 32⌉ - (r : ℤ) * m

/-- Number of moves reserved for the progression of starts. -/
@[expose] noncomputable def powObstructSteps (w : ℝ) (m : ℕ) : ℕ :=
  ⌊w / (64 * m)⌋₊

/-- Left endpoint for the average over pin centers. -/
@[expose] noncomputable def powObstructLeft (x w : ℝ) : ℤ :=
  ⌈x - w / 32⌉

/-- Number of consecutive pin centers in the average. -/
@[expose] noncomputable def powObstructPins (w : ℝ) : ℕ :=
  ⌊w / 16⌋₊

theorem pow_obstruct_start_succ (w : ℝ) (m r : ℕ) :
    powObstructStart w m (r + 1) = powObstructStart w m r - (m : ℤ) := by
  simp only [powObstructStart, Nat.cast_add, Nat.cast_one, add_mul, one_mul, sub_sub]

theorem pow_obstruct_start_bounds {w : ℝ} {m r : ℕ} (hm : 1 ≤ m)
    (hw : 400 * (m : ℝ) ≤ w) (hr : r ≤ powObstructSteps w m) :
    |(powObstructStart w m r : ℝ)| ≤ w / 8 ∧
      w / 100 ≤ -(powObstructStart w m r : ℝ) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ : (0 : ℝ) < m := by linarith only [hm']
  have hw₀ : 0 ≤ w := (by positivity : 0 ≤ 400 * (m : ℝ)).trans hw
  have hr' : (r : ℝ) ≤ w / (64 * m) :=
    (Nat.cast_le.mpr hr).trans (Nat.floor_le (show 0 ≤ w / (64 * (m : ℝ)) by positivity))
  have hrm : (r : ℝ) * m ≤ w / 64 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 64 * (m : ℝ))).mp hr'
    linarith only [show (r : ℝ) * (64 * m) = 64 * ((r : ℝ) * m) by ring, hh]
  have hceil := Int.le_ceil (w / 32)
  have hc := Int.ceil_lt_add_one (w / 32)
  change |((-(⌈w / 32⌉ : ℤ) - (r : ℤ) * m : ℤ) : ℝ)| ≤ w / 8 ∧
    w / 100 ≤ -((-(⌈w / 32⌉ : ℤ) - (r : ℤ) * m : ℤ) : ℝ)
  push_cast
  have hnon : 0 ≤ (r : ℝ) * m := by positivity
  constructor
  · exact abs_le.mpr ⟨by linarith only [hc, hrm, hw, hm'],
      by linarith only [hceil, hnon, hw₀]⟩
  · linarith only [hceil, hnon, hw₀]

theorem pow_obstruct_steps_lower {w : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hw : 400 * (m : ℝ) ≤ w) :
    w / (128 * m) ≤ (powObstructSteps w m : ℝ) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hbig : 2 ≤ w / (64 * m) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith only [hw, hm'])
  have hf := Nat.lt_floor_add_one (w / (64 * (m : ℝ)))
  change _ ≤ (⌊w / (64 * (m : ℝ))⌋₊ : ℝ)
  have he : w / (64 * (m : ℝ)) = 2 * (w / (128 * (m : ℝ))) := by ring
  linarith only [he, hf, hbig]

theorem pow_obstruct_pins_lower {w : ℝ} (hw : 32 ≤ w) :
    w / 32 ≤ (powObstructPins w : ℝ) := by
  have hf := Nat.lt_floor_add_one (w / 16)
  change _ ≤ (⌊w / 16⌋₊ : ℝ)
  linarith only [hw, hf]

theorem pow_obstruct_pin_bounds (x : ℝ) {w : ℝ} {m : ℕ}
    (hw : 400 * (m : ℝ) ≤ w) {y : ℤ}
    (hy₁ : powObstructLeft x w - (m : ℤ) ≤ y)
    (hy₂ : y < powObstructLeft x w + (powObstructPins w : ℤ)) :
    |(y : ℝ) - x| ≤ w / 8 := by
  have hw₀ : 0 ≤ w := (by positivity : 0 ≤ 400 * (m : ℝ)).trans hw
  have hl := Int.le_ceil (x - w / 32)
  have hu := Int.ceil_lt_add_one (x - w / 32)
  have hf := Nat.floor_le (show 0 ≤ w / 16 by positivity)
  have h₁ : (⌈x - w / 32⌉ : ℝ) - m ≤ (y : ℝ) := by
    exact_mod_cast hy₁
  have h₂ : (y : ℝ) + 1 ≤ (⌈x - w / 32⌉ : ℝ) + (⌊w / 16⌋₊ : ℝ) := by
    exact_mod_cast (show y + 1 ≤ ⌈x - w / 32⌉ + (⌊w / 16⌋₊ : ℕ) from by
      unfold powObstructLeft powObstructPins at hy₂
      omega)
  exact abs_le.mpr ⟨by linarith only [hl, h₁, hw, hw₀], by linarith only [hu, hf, h₂, hw₀]⟩

end FPPLattice
