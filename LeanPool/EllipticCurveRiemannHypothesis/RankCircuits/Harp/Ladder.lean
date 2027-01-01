/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Harp.Octave

/-! # Peaks of the octave ladder -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp

open NSA Growth EC Igneous

variable {E : Env} {q b : ℝˢ}

/-- Rung transposition. -/
@[internal] def up (s : Rod E) (i : ℕˢ) : Rod E := octave E i • s

theorem smul_up (s : Rod E) (i j) :
    octave E j • up s i = up s (i+j) := by
  standardize; rw [pow_add,mul_comm,mul_smul]

open scoped Classical in
/-- Highest emitted rung. -/
@[internal] def peak (E : Env) (q b : ℝˢ) : ℕˢ :=
  ★[d := depthN E, ℓ := radix E, g := gravel](
    Nat.findGreatest
      (fun i => i = 0 ∨ q * ((ℓ ^ i : ℕ) : ℝ)^2 ≤ min (max b g) 1) d)

open scoped Classical in
theorem peak_le (E : Env) (q b) : peak E q b ≤ depthN E := by
  standardize; exact Nat.findGreatest_le _

open scoped Classical in
theorem emit_peak (E : Env) (q b) : EmitAt E q b (peak E q b) := by
  have z := emit_zero E q b
  standardize with z
  rename_i r
  let p := fun i : ℕ => i = 0 ∨ q * ((E.ℓ ^ i : ℕ) : ℝ)^2 ≤ min (max b r⁻¹) 1
  exact Nat.findGreatest_spec (Nat.zero_le _) (show p 0 from z)

open scoped Classical in
theorem le_peak {i} (hi : EmitAt E q b i) (hd : i ≤ depthN E) :
    i ≤ peak E q b := by
  standardize with hi hd; exact Nat.le_findGreatest hd hi

open scoped Classical in
theorem peak_reach (E : Env) (hq : (master E)⁻¹ ^ 2 ≤ q) (b) :
    min (max b gravel) 1 < octaveRate E q (peak E q b) * primeBase E ^ 2 := by
  rcases (peak_le E q b).eq_or_lt with e | h
  · rw [e,octaveRate,octave_depth,master_cast]
    have : 1 ≤ q * master E ^ 2 := (div_le_iff₀ (by trop)).mp (by rwa [one_div,← inv_pow])
    exact (min_le_right _ _).trans_lt (one_lt_mul_of_le_of_lt this
      (one_lt_pow₀ (by trop) (by decide)))
  by_contra! bad
  have e : EmitAt E q b (peak E q b + 1) := by right; rwa [rate_up,octave_unit]
  exact (lt_add_one _).not_ge (le_peak e (by standardize with h; omega))

open scoped Classical in
theorem peak_rate_lower (E : Env) (hq : 0 ≤ q) (b) :
    q ≤ octaveRate E q (peak E q b) :=
  le_mul_of_one_le_right hq (one_le_pow₀ (octave_pos ..))

open scoped Classical in
theorem asRung (E : Env) {i} (h : i ≤ depthN E) :
    ∃ j : Rung E, i = hval j := by
  standardize with h; exact ⟨⟨i,Nat.lt_succ_of_le h⟩, rfl⟩

open scoped Classical in
theorem peak_rate_le (E : Env) (hq : 0 ≤ q) (b) :
    octaveRate E q (peak E q b) ≤ octaveTotal E q b := by
  obtain ⟨j,h⟩ := asRung E (peak_le E q b)
  rw [h]
  exact le_octaveTotal E hq (by rw [← h]; exact emit_peak ..)

open scoped Classical in
theorem literal_peak (E : Env) (hq : (master E)⁻¹ ^ 2 ≤ q) (b) :
    Literal E (octaveRate E q (peak E q b)) :=
  (le_min (le_max_right _ _) (by trop)).trans_lt (peak_reach E hq b)

open scoped Classical in
theorem Literal.mono {q'} (h : Literal E q) (e : q ≤ q') : Literal E q' :=
  lt_of_lt_of_le h (mul_le_mul_of_nonneg_right e (sq_nonneg _))

open scoped Classical in
theorem literal_total (E : Env) (hq : (master E)⁻¹ ^ 2 ≤ q) (b) :
    Literal E (octaveTotal E q b) :=
  (literal_peak E hq b).mono (peak_rate_le E (by trop) b)

open scoped Classical in
theorem Literal.peak_zero (h : Literal E q) : peak E q 0 = 0 :=
  (h.emit _).mp (emit_peak ..)

end OAI.NumberTheory.RankCircuits.Harp
