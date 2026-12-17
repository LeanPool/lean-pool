/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Checker
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! # Checking a schedule of intervals

A schedule assigns one of the four slopes of the permanent bound to each block.
The slopes need never be compared to locate their crossings. Each block
only needs to be below its own exponential, and the last ray uses the
steepest slope. All input and all executable arithmetic are natural numbers.
-/

public section

namespace LiebAll.Cycles

open Real

/-- The four permanent estimates for the cap 3.75. -/
inductive Line
  | base
  | low
  | mid
  | high
  deriving DecidableEq, Repr

/-- The common denominator of the affine comparison lines. -/
@[expose] def denominator : ℕ := 5000000

/-- The numerator of the slope of a comparison line. -/
@[expose] def Line.slope : Line → ℕ
  | .base => 279849
  | .low => 500000
  | .mid => 600000
  | .high => 700000

/-- The numerator of the order-dependent deduction in a comparison line. -/
@[expose] def Line.cost : Line → ℕ
  | .base => 0
  | .low => 85000
  | .mid => 125000
  | .high => 260000

/-- Evaluates the line at x with the deduction appropriate to order m. -/
@[expose] noncomputable def Line.value (l : Line) (m : ℕ) (x : ℝ) : ℝ :=
  (l.slope : ℝ) / denominator * x - (l.cost : ℝ) * m / denominator

/-- The maximum of the affine bounds used in the exponential comparison. -/
@[expose] noncomputable def envelope (m : ℕ) (x : ℝ) : ℝ :=
  max (max (279849 / 5000000 * x) (1/10 * x - 17/1000 * m))
    (max (3/25 * x - 1/40 * m) (7/50 * x - 13/250 * m))

theorem Line.le_envelope (l : Line) (m : ℕ) (x : ℝ) : l.value m x ≤ envelope m x := by
  unfold envelope
  cases l
  · apply le_max_of_le_left
    apply le_max_of_le_left
    norm_num [value, slope, cost, denominator]
  · apply le_max_of_le_left
    apply le_max_of_le_right
    exact le_of_eq (by norm_num [value, slope, cost, denominator]; ring)
  · apply le_max_of_le_right
    apply le_max_of_le_left
    exact le_of_eq (by norm_num [value, slope, cost, denominator]; ring)
  · apply le_max_of_le_right
    apply le_max_of_le_right
    exact le_of_eq (by norm_num [value, slope, cost, denominator]; ring)

private theorem den_pos : 0 < denominator := by decide +kernel

/-- Test a single endpoint. The allowance is `slack / (r * denominator)`. -/
@[expose] def endpointTest (S : ℕ) (p : List ℕ) (m : ℕ) (l : Line) (t r slack : ℕ) : Bool :=
  let a := l.slope*t*r
  let b := l.cost*m*r + slack
  decide (0 < r ∧ b ≤ a) && test S p t 1 (a-b) (r*denominator)

theorem endpointTest_sound {S : ℕ} {p : List ℕ} {m : ℕ} {l : Line} {t r slack : ℕ}
    (h : endpointTest S p m l t r slack = true) :
    egf p t ≤ S * exp (l.value m t - (slack : ℝ)/(r*(denominator:ℝ))) := by
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hr,hle⟩ := of_decide_eq_true h₁
  apply test_sound h₂ (by rw [Nat.cast_one, div_one])
  have hden : (0:ℝ) < denominator := by exact_mod_cast den_pos
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  rw [Nat.cast_sub hle]
  simp only [Nat.cast_add, Nat.cast_mul, Line.value]
  exact le_of_eq (by field_simp; ring)

/-- On `[u,v]`, the two exponents are reduced by the same allowance. -/
@[expose] def blockTest (S : ℕ) (p : List ℕ) (m : ℕ) (l : Line) (u v : ℕ) : Bool :=
  let slack := l.slope*(v-u)^2
  decide (0 < u ∧ u ≤ v) &&
    endpointTest S p m l u (8*u) slack && endpointTest S p m l v (8*u) slack

theorem blockTest_sound {S : ℕ} {p : List ℕ} {m : ℕ} {l : Line} {u v : ℕ}
    (h : blockTest S p m l u v = true) {x : ℝ} (hx : (u : ℝ) ≤ x) (hx' : x ≤ v) :
    egf p x ≤ S * exp (envelope m x) := by
  obtain ⟨h',hr⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h₁,hl⟩ := Bool.and_eq_true_iff.mp h'
  obtain ⟨hu,huv⟩ := of_decide_eq_true h₁
  apply le_trans _ (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (l.le_envelope m x))
    (Nat.cast_nonneg S))
  have hu' : (0:ℝ) < u := by exact_mod_cast hu
  have hden : (0:ℝ) < denominator := by exact_mod_cast den_pos
  refine egf_interval S p hu' (by positivity) ?_ (endpointTest_sound hl)
    (endpointTest_sound hr) hx hx'
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub huv, Nat.cast_mul, Nat.cast_ofNat]
  exact le_of_eq (by field_simp)

/-- Checks the endpoint comparison and slope condition on the final unbounded ray. -/
@[expose] def rayTest (S : ℕ) (p : List ℕ) (m u : ℕ) : Bool :=
  decide (0 < u ∧ p.length * denominator ≤ Line.high.slope * u) &&
    endpointTest S p m .high u 1 0

theorem rayTest_sound {S : ℕ} {p : List ℕ} {m u : ℕ}
    (h : rayTest S p m u = true) {x : ℝ} (hx : (u : ℝ) ≤ x) :
    egf p x ≤ S * exp (envelope m x) := by
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hu,hn⟩ := of_decide_eq_true h₁
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (Line.high.le_envelope m x)) (Nat.cast_nonneg S))
  have hu' : (0:ℝ) < u := by exact_mod_cast hu
  have hden : (0:ℝ) < denominator := by exact_mod_cast den_pos
  have he := endpointTest_sound h₂
  rw [Nat.cast_zero, zero_div, sub_zero] at he
  refine egf_tail S p hu' ?_ he hx
  rw [div_mul_eq_mul_div, le_div_iff₀ hden]
  exact_mod_cast hn

/-- Each pair supplies a line and the right endpoint of its interval. -/
@[expose] def scheduleTest (S : ℕ) (p : List ℕ) (m u : ℕ) (blocks : List (Line × ℕ)) :
    Bool :=
  match blocks with
  | [] => rayTest S p m u
  | (l,v) :: bs => blockTest S p m l u v && scheduleTest S p m v bs

theorem scheduleTest_sound {S : ℕ} {p : List ℕ} {m u : ℕ} {bs : List (Line × ℕ)}
    (h : scheduleTest S p m u bs = true) {x : ℝ} (hx : (u : ℝ) ≤ x) :
    egf p x ≤ S * exp (envelope m x) := by
  induction bs generalizing u with
  | nil => exact rayTest_sound h hx
  | cons lv bs ih =>
    obtain ⟨l,v⟩ := lv
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
    rcases le_total x v with hle | hge
    · exact blockTest_sound hl hx hle
    · exact ih hr hge

/-- Check the initial tangent line, the bounded intervals and the final ray.
The input list omits the constant coefficient, which equals `S`. -/
@[expose] def verify (S : ℕ) (p : List ℕ) (m u : ℕ) (bs : List (Line × ℕ)) : Bool :=
  decide (0 < u ∧ horner (S :: p) u 1 * denominator ≤
    S * (Line.base.slope * u + denominator)) &&
    scheduleTest S (S :: p) m u bs

theorem verify_sound {S : ℕ} {p : List ℕ} {m u : ℕ} {bs : List (Line × ℕ)}
    (h : verify S p m u bs = true) {x : ℝ} (hx : 0 ≤ x) :
    egf (S :: p) x ≤ S * exp (envelope m x) := by
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hu,ht⟩ := of_decide_eq_true h₁
  rcases le_total x u with hle | hge
  · have he := Line.base.le_envelope m x
    simp only [Line.value, Line.cost, Nat.cast_zero, zero_mul, zero_div, sub_zero] at he
    apply le_trans _ (mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) (Nat.cast_nonneg S))
    have hu' : (0:ℝ) < u := by exact_mod_cast hu
    have hden : (0:ℝ) < denominator := by exact_mod_cast den_pos
    apply egf_initial S p hu' _ hx hle
    have hpoly := egf_le_horner (S :: p) u 1 0 (by decide)
    rw [Nat.cast_one, div_one] at hpoly
    apply hpoly.trans
    apply le_of_mul_le_mul_right _ hden
    have hreal : (horner (S :: p) u 1 : ℝ) * denominator ≤
        S * ((Line.base.slope : ℝ) * u + denominator) := by exact_mod_cast ht
    exact hreal.trans_eq (by field_simp)
  · exact scheduleTest_sound h₂ hge

end LiebAll.Cycles
