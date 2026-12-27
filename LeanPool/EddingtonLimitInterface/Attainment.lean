/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.EddingtonLimitInterface.Basic
public import LeanPool.EddingtonLimitInterface.Evolution

/-! # Eddington limit interface: attainment

Stable gains attain every declared tolerance for luminosity and margin at a common step; exact finite arrival only from the target or unit gain; driven gain, width, and luminosity targets are attained uniquely.

Candidate model only. Claims only what Lean proves.
No added numbers: every quantity is a declared
input variable or falls out of the known Eddington
relations and the specified dynamics.
No values are assigned and no data is invented.
Greg D. Partin's C19 foundation is credited
distinctly in the card and formalization; Partin
is not a coauthor and no C19 result is used.
Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source. Exact `Rat` throughout;
no root or floating point.
-/

namespace LeanPool.EddingtonLimitInterface

public section
theorem stable_factor_abs_lt_one {gain : Rat}
    (h0 : 0 < gain) (h2 : gain < 2) :
    absR (1 - gain) < 1 := by
  by_cases h : (0 : Rat) ≤ 1 - gain
  · rw [absR_of_nonneg h]; grind
  · rw [absR_of_nonpos (by grind)]; grind

theorem deviation_tolerance {target gain x eps : Rat}
    (h0 : 0 < gain) (h2 : gain < 2) (heps : 0 < eps) :
    ∃ n : Nat,
      absR (lumIter target gain x n - target)
        < eps := by
  obtain ⟨n, hn⟩ := powR_mul_lt_of_tendsto
    (absR_nonneg (1 - gain))
    (stable_factor_abs_lt_one h0 h2)
    (absR_nonneg (x - target)) heps
  exact ⟨n, by rw [deviation_abs]; exact hn⟩

theorem deviation_tolerance_later
    {target gain x eps : Rat}
    (h0 : 0 < gain) (h2 : gain < 2) {n : Nat}
    (hn : absR (lumIter target gain x n - target)
      < eps) (m : Nat) :
    absR (lumIter target gain x (n + m) - target)
      < eps := by
  rw [deviation_abs] at hn ⊢
  have hr0 : (0 : Rat) ≤ absR (1 - gain) :=
    absR_nonneg _
  have hr1 : absR (1 - gain) ≤ 1 := by
    have h := stable_factor_abs_lt_one h0 h2
    grind
  have hle := powR_le_of_le_add hr0 hr1 n m
  have hC : (0 : Rat) ≤ absR (x - target) :=
    absR_nonneg _
  have hmul := Rat.mul_le_mul_of_nonneg_right hle hC
  grind



theorem driven_gain_unique {target x y : Rat}
    (hx : x ≠ target) :
    ∃ g : Rat, x + g * (target - x) = y
      ∧ ∀ g' : Rat, x + g' * (target - x) = y →
        g' = g := by
  refine ⟨(y - x) / (target - x), ?_, ?_⟩
  · have hne : target - x ≠ 0 := by grind
    grind
  · intro g' hg'
    have hne : target - x ≠ 0 := by grind
    grind



theorem margin_deviation_abs
    {k M op H sigma target gain x : Rat} (n : Nat) :
    absR (margin (lumIter target gain x n) k M op H sigma
        - margin target k M op H sigma)
      = absR (lumIter target gain x n - target) := by
  rw [margin_iter_exact]
  have hdev : lumIter target gain x n - target
      = powR (1 - gain) n * (x - target) :=
    lumIter_deviation target gain x n
  rw [← hdev]
  have e : margin target k M op H sigma
        - (lumIter target gain x n - target)
        - margin target k M op H sigma
      = -(lumIter target gain x n - target) := by
    grind
  rw [e, absR_neg]

/-- Main: stable gains attain every tolerance for luminosity and margin at one common step and stay within tolerance later. -/
theorem tolerance_attainment
    {k M op H sigma target gain x eps : Rat}
    (h0 : 0 < gain) (h1 : gain ≤ 1)
    (heps : 0 < eps) :
    ∃ n : Nat, absR (lumIter target gain x n - target) < eps
      ∧ absR (margin (lumIter target gain x n) k M op H sigma
          - margin target k M op H sigma) < eps
      ∧ ∀ m : Nat,
          absR (lumIter target gain x (n + m) - target)
            < eps := by
  obtain ⟨n, hn⟩ := deviation_tolerance h0
    (by grind : gain < 2) heps
  refine ⟨n, hn, ?_, fun m =>
    deviation_tolerance_later h0 (by grind : gain < 2) hn m⟩
  rw [margin_deviation_abs]
  exact hn

/-- Main: exact arrival after positive steps iff unit gain or target start; unit gain arrives in one step. -/
theorem finite_arrival_obstruction {target gain x : Rat}
    {n : Nat} (hn : 0 < n) :
    (lumIter target gain x n = target
      ↔ gain = 1 ∨ x = target)
    ∧ lumIter target 1 x 1 = target
    ∧ lumIter target gain target n = target := by
  refine ⟨?_, lumIter_gain_one target x,
    lumIter_target_fixed target gain n⟩
  constructor
  · intro h
    by_cases hg : gain = 1
    · exact Or.inl hg
    · right
      have hdev := lumIter_deviation target gain x n
      rw [h] at hdev
      have hpow : powR (1 - gain) n ≠ 0 := by
        rw [Ne, powR_eq_zero_iff hn]
        grind
      have hprod : powR (1 - gain) n * (x - target) = 0 := by
        grind
      cases Rat.mul_eq_zero.mp hprod with
      | inl h1 => exact absurd h1 hpow
      | inr h1 => grind
  · intro h
    cases h with
    | inl hg =>
      rw [hg]
      have hdev := lumIter_deviation target 1 x n
      have e : powR (1 - 1 : Rat) n = 0 := by
        rw [powR_eq_zero_iff hn]; grind
      rw [e] at hdev; grind
    | inr hx =>
      rw [hx]
      exact lumIter_target_fixed target gain n

/-- A prescribed readout determines the driving gain, width, or luminosity in
the corresponding algebraic equation. The width and gain here are signed rationals. -/
theorem driven_attainment {lum k M H target x y : Rat}
    (hlum : 0 < lum) (hk : 0 < k) (hM : 0 < M)
    (hH : 0 < H) (hx : x ≠ target) (hy : 0 < y) :
    (∃ gain : Rat, x + gain * (target - x) = y
      ∧ ∀ gain2 : Rat, x + gain2 * (target - x) = y
        → gain2 = gain)
    ∧ (∃ sigma : Rat, critOpacity lum k M H sigma = y
      ∧ ∀ sigma2 : Rat, critOpacity lum k M H sigma2 = y
        → sigma2 = sigma)
    ∧ (∃ lum2 : Rat, critOpacity lum2 k M H 0 = y
      ∧ ∀ lum3 : Rat, critOpacity lum3 k M H 0 = y
        → lum3 = lum2) := by
  refine ⟨driven_gain_unique hx, ?_, ?_⟩
  · refine ⟨recoveredSigma lum k M H y,
      crit_recoveredSigma hlum hk hM hH (by grind), ?_⟩
    intro sigma2 h2
    have e1 : H + sigma2 ≠ 0 := by
      intro hc
      unfold critOpacity effMass soft at h2
      rw [hc] at h2
      grind
    unfold recoveredSigma
    rw [← h2]
    unfold critOpacity effMass soft
    have e2 : lum ≠ 0 := by grind
    have e3 : k ≠ 0 := by grind
    have e4 : M ≠ 0 := by grind
    have e5 : H ≠ 0 := by grind
    have e6 : y ≠ 0 := by grind
    grind
  · refine ⟨k * M / y, ?_, ?_⟩
    · unfold critOpacity
      rw [effMass_zero_width hH]
      have e : k * M ≠ 0 := by
        have := Rat.mul_pos hk hM; grind
      have ey : y ≠ 0 := by grind
      grind
    · intro lum3 h3
      unfold critOpacity at h3
      rw [effMass_zero_width hH] at h3
      have e : k * M ≠ 0 := by
        have := Rat.mul_pos hk hM; grind
      have ey : y ≠ 0 := by grind
      have e3 : lum3 ≠ 0 := by
        intro hc; rw [hc] at h3; grind
      grind

end

end LeanPool.EddingtonLimitInterface
