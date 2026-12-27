/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.CriticalAngleInterface.Evolution

/-! # Critical angle interface: attainment

Some width attains every transmitted-sine tolerance
and every critical-sine bound (existence, not
uniqueness), exact ramp arrival at the critical sine
is characterized, and a driven width target below
the sharp sine is attained by a unique positive
width. For ratio and sine the driven statement is
conditional uniqueness only: any two values attaining
the same target are equal; no existence is claimed
for them.

Candidate model only. Claims only what Lean proves.
No added numbers: declared inputs only.
Greg D. Partin's C19 foundation is credited
distinctly; Partin is not a coauthor and no C19
result is used. Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source. Exact `Rat` throughout.
-/

namespace LeanPool.CriticalAngleInterface

public section

theorem exists_width_trans_lt {r H s eps : Rat}
    (_hr : 0 < r) (hH : 0 < H) (_hsin : 0 < s)
    (he : 0 < eps) :
    ∃ sigma : Rat, 0 ≤ sigma
      ∧ transSine r H sigma s < eps := by
  obtain ⟨n, hn⟩ := exists_nat_gt (r * H * s / eps)
  refine ⟨(n : Rat), nat_cast_nonneg n, ?_⟩
  rw [transSine_eq,
    div_lt_iff_of_pos (by
      have hcast := nat_cast_nonneg n
      grind : (0:Rat) < H + n)]
  rw [div_lt_iff_of_pos he] at hn
  have hprod : 0 < eps * H := Rat.mul_pos he hH
  grind

theorem exists_width_margin_gt {r H s eps : Rat}
    (hr : 0 < r) (hH : 0 < H) (hsin : 0 < s)
    (he : 0 < eps) :
    ∃ sigma : Rat, 0 ≤ sigma
      ∧ 1 - eps < margin r H sigma s := by
  obtain ⟨sigma, hs, hlt⟩ :=
    exists_width_trans_lt hr hH hsin he
  exact ⟨sigma, hs, by simp only [margin]; grind⟩

theorem exists_width_crit_gt {r H Y : Rat} (hr : 0 < r)
    (hH : 0 < H) :
    ∃ sigma : Rat, 0 ≤ sigma ∧ Y < critSine r H sigma := by
  obtain ⟨n, hn⟩ := exists_nat_gt (Y * (r * H))
  refine ⟨(n : Rat), nat_cast_nonneg n, ?_⟩
  simp only [critSine]
  rw [Rat.lt_div_iff (Rat.mul_pos hr hH)]
  have hcast := nat_cast_nonneg n
  grind

theorem tolerance_attainment {r H s eps Y : Rat}
    (hr : 0 < r) (hH : 0 < H) (hsin : 0 < s)
    (he : 0 < eps) :
    (∃ sigma : Rat, 0 ≤ sigma
        ∧ transSine r H sigma s < eps)
      ∧ (∃ sigma : Rat, 0 ≤ sigma
          ∧ 1 - eps < margin r H sigma s)
      ∧ (∃ sigma : Rat, 0 ≤ sigma
          ∧ Y < critSine r H sigma)
      ∧ (∀ s1 s2 : Rat, 0 ≤ s1 → s1 < s2
          → transSine r H s2 s < transSine r H s1 s) := by
  refine ⟨exists_width_trans_lt hr hH hsin he,
    exists_width_margin_gt hr hH hsin he,
    exists_width_crit_gt hr hH,
    fun s1 s2 h1 h12 =>
      transSine_anti_width hr hH h1 h12 hsin⟩

theorem finite_arrival_obstruction {r H sigma s0 delta : Rat}
    (hr : 0 < r) (hH : 0 < H) (hs : 0 ≤ sigma)
    (hd : 0 < delta) (hstart : critSine r H sigma < s0) :
    (∀ n : Nat, ramp s0 delta n = critSine r H sigma
        ↔ (n : Rat) * delta = critSine r H sigma - s0)
      ∧ (∀ n : Nat, ramp s0 delta n ≠ critSine r H sigma)
      ∧ ramp s0 delta 0 = s0
      ∧ (∀ n : Nat, ramp s0 delta n < ramp s0 delta (n + 1))
      ∧ (∀ n : Nat, margin r H sigma (ramp s0 delta n) < 0) := by
  refine ⟨fun n => by rw [ramp_closed]; constructor <;> intro h <;> grind,
    ?_, ramp_zero s0 delta, ramp_mono_step hd, ?_⟩
  · intro n heq
    rw [ramp_closed] at heq
    have hcast := nat_cast_nonneg n
    have hprod : 0 ≤ (n : Rat) * delta :=
      Rat.mul_nonneg hcast (by grind)
    grind
  · intro n
    have hsign := (ramp_margin_sign hr hH hs (s0 := s0)
      (delta := delta) n).2
    rw [hsign, ramp_closed]
    have hcast := nat_cast_nonneg n
    have hprod : 0 ≤ (n : Rat) * delta :=
      Rat.mul_nonneg hcast (by grind)
    grind

theorem driven_attainment {r H sigma s Y : Rat}
    (hr : 0 < r) (hH : 0 < H) (hs : 0 ≤ sigma)
    (hsin : 0 < s) (hY : 0 < Y) (hY2 : Y < r * s) :
    0 < recoveredWidth r H s Y
      ∧ transSine r H (recoveredWidth r H s Y) s = Y
      ∧ (∀ x y : Rat, 0 ≤ x → 0 ≤ y
          → transSine r H x s = Y
          → transSine r H y s = Y → x = y)
      ∧ (∀ a b : Rat, transSine a H sigma s = Y
          → transSine b H sigma s = Y → a = b)
      ∧ (∀ a b : Rat, transSine r H sigma a = Y
          → transSine r H sigma b = Y → a = b) := by
  have hrecpos : 0 < recoveredWidth r H s Y := by
    simp only [recoveredWidth]
    have hdiv : 1 < r * s / Y := by
      rw [Rat.lt_div_iff hY]
      grind
    have h2 := Rat.mul_lt_mul_of_pos_left
      (show (0:Rat) < r * s / Y - 1 by grind) hH
    grind
  refine ⟨hrecpos, ?_, ?_, ?_, ?_⟩
  · have h := (transSine_eq_iff_width hr hH
      (by grind : (0:Rat) ≤ recoveredWidth r H s Y)
      hsin hY).mpr rfl
    exact h
  · intro x y hx hy hxY hyY
    exact width_unique_of_readout hr hH hx hy hsin
      (by rw [hxY, hyY])
  · intro a b ha hb
    exact transSine_eq_ratio hH hs hsin (by rw [ha, hb])
  · intro a b ha hb
    exact transSine_eq_sine hr hH hs (by rw [ha, hb])
