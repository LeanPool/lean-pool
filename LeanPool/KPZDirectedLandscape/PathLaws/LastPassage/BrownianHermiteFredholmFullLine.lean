/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianHermiteFredholmAssembly

/-! # Brownian hermite fredholm full line -/

@[expose] public section

open MeasureTheory Filter ProbabilityTheory

namespace PathLaws

/-- A common positive square-integrable envelope bounds all modes and positive
clock propagators in a finite family, by `hermite_mode_gaussian_envelope`. -/
theorem hermite_clock_common_envelope {I : Type*} [Fintype I]
    (N : ℕ) (d : I → ℝ) :
    ∃ (W : ℝ → ℝ) (C : ℝ), Measurable W ∧ (∀ x, 0 < W x) ∧
      Integrable (fun x => W x ^ 2) ∧ 0 ≤ C ∧
      (∀ m : Fin N, ∀ x, |hermiteMode m x| ≤ W x) ∧
      ∀ i (hd : 0 < d i) x y,
        0 ≤ symmetricGaussianTransitionClock (d i) hd x y ∧
        |symmetricGaussianTransitionClock (d i) hd x y| ≤ C * W x * W y := by
  -- Retain positivity while converting the checked upper bound to an absolute bound.
  obtain ⟨W, C, hm, hp, hi, hC, hmode, hG⟩ := hermite_mode_gaussian_envelope N d
  refine ⟨W, C, hm, hp, hi, hC, hmode, ?_⟩
  intro i hd x y
  have hnonneg := symmetricGaussianTransitionClock_nonneg (d i) hd x y
  exact ⟨hnonneg, (abs_of_nonneg hnonneg).le.trans (hG i hd x y)⟩

/-- A normalized Hermite mode propagates from one clock to the next, by
`integral_hermiteMode_clock_factor`. -/
theorem hermite_clock_normalized_mode_step (a b c x : ℝ) (hab : a < b) (m : ℕ) :
    Integrable (fun z => symmetricGaussianTransitionClock (b - a) (sub_pos.mpr hab) x z *
      (Real.exp ((m : ℝ) * (c - a)) * hermiteMode m z)) ∧
    (∫ z, symmetricGaussianTransitionClock (b - a) (sub_pos.mpr hab) x z *
      (Real.exp ((m : ℝ) * (c - a)) * hermiteMode m z)) =
      Real.exp ((m : ℝ) * (c - b)) * hermiteMode m x := by
  -- The eigenvalue subtracts the elapsed clock gap from the scalar exponent.
  have h := integral_hermiteMode_clock_factor (b - a) ((m : ℝ) * (c - a)) x
    (sub_pos.mpr hab) m
  have he : (m : ℝ) * (c - a) - (m : ℝ) * (b - a) = (m : ℝ) * (c - b) := by ring
  rw [he] at h
  exact h

/-- The terminal Hermite factor propagates backwards over a positive clock gap,
by `integral_hermiteMode_clock_factor`. -/
theorem hermite_clock_terminal_mode_step (a b c x : ℝ) (hab : a < b) (m : ℕ) :
    Integrable (fun z => symmetricGaussianTransitionClock (b - a) (sub_pos.mpr hab) x z *
      (Real.exp (-(m : ℝ) * (c - b)) * hermiteMode m z)) ∧
    (∫ z, symmetricGaussianTransitionClock (b - a) (sub_pos.mpr hab) x z *
      (Real.exp (-(m : ℝ) * (c - b)) * hermiteMode m z)) =
      Real.exp (-(m : ℝ) * (c - a)) * hermiteMode m x := by
  -- The eigenvalue adds the elapsed gap to the distance from the terminal clock.
  have h := integral_hermiteMode_clock_factor (b - a) (-(m : ℝ) * (c - b)) x
    (sub_pos.mpr hab) m
  have he : -(m : ℝ) * (c - b) - (m : ℝ) * (b - a) =
      -(m : ℝ) * (c - a) := by ring
  rw [he] at h
  exact h

/-- Compact unmasked forward mode propagation tends to the scalar Hermite mode
at each clock, by `compact_mode_propagation_limit` and
`hermite_clock_normalized_mode_step`. -/
theorem compact_normalized_hermite_mode_limit (k : ℕ) (s : ℕ → ℝ)
    (hs : ∀ j < k, s j < s (j + 1)) (m : ℕ) (c : ℝ)
    (W : ℝ → ℝ) (hW : ∀ x, 0 ≤ W x) (hWi : Integrable (fun x => W x ^ 2))
    (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hG : ∀ j (hj : j < k) x y,
      |symmetricGaussianTransitionClock (s (j + 1) - s j) (sub_pos.mpr (hs j hj)) x y| ≤
        C * W x * W y)
    (Fn : ℕ → ℕ → ℝ → ℝ) (hFn : ∀ n j, Measurable (Fn n j))
    (h₀ : ∀ n x, x ∈ fredholmBox n → Fn n 0 x =
      Real.exp ((m : ℝ) * (c - s 0)) * hermiteMode m x)
    (hbound : ∀ x, |Real.exp ((m : ℝ) * (c - s 0)) * hermiteMode m x| ≤ D * W x)
    (hstep : ∀ j (hj : j < k) n x, x ∈ fredholmBox n →
      IntegrableOn (fun z => symmetricGaussianTransitionClock (s (j + 1) - s j)
        (sub_pos.mpr (hs j hj)) x z * Fn n j z) (fredholmBox n) ∧
      Fn n (j + 1) x = ∫ z in fredholmBox n,
        symmetricGaussianTransitionClock (s (j + 1) - s j)
          (sub_pos.mpr (hs j hj)) x z * Fn n j z) :
    ∀ j ≤ k,
      (∀ n x, x ∈ fredholmBox n → |Fn n j x| ≤
        (C * ∫ z, W z ^ 2) ^ j * D * W x) ∧
      ∀ x, Tendsto (fun n => Fn n j x) atTop
        (nhds (Real.exp ((m : ℝ) * (c - s j)) * hermiteMode m x)) := by
  classical
  -- Outside the finite clock interval the auxiliary kernel vanishes.
  let P (j : ℕ) (x y : ℝ) := if hj : j < k then
    symmetricGaussianTransitionClock (s (j + 1) - s j) (sub_pos.mpr (hs j hj)) x y else 0
  let F (j : ℕ) (x : ℝ) := Real.exp ((m : ℝ) * (c - s j)) * hermiteMode m x
  have hPm (j : ℕ) (x : ℝ) : Measurable (P j x) := by
    by_cases hj : j < k
    · simp only [P, dite_eq_left hj]
      unfold symmetricGaussianTransitionClock symmetricGaussianTransition gaussianPDFReal
      fun_prop
    · simp [P, hj]
  have hPb (j : ℕ) (x y : ℝ) : |P j x y| ≤ C * W x * W y := by
    by_cases hj : j < k
    · simpa only [P, dite_eq_left hj] using hG j hj x y
    · simp only [P, dite_eq_right hj, abs_zero]
      exact mul_nonneg (mul_nonneg hC (hW x)) (hW y)
  have hFm (j : ℕ) : Measurable (F j) := by
    unfold F hermiteMode gaussianPDFReal
    fun_prop
  -- The full-line recurrence follows from the Gaussian eigenfunction identity.
  have hfull (j : ℕ) (hj : j < k) (x : ℝ) :
      Integrable (fun z => P j x z * (1 : ℝ) * F j z) ∧
      F (j + 1) x = ∫ z, P j x z * (1 : ℝ) * F j z := by
    have h := hermite_clock_normalized_mode_step (s j) (s (j + 1)) c x (hs j hj) m
    simpa only [P, dite_eq_left hj, F, mul_one] using ⟨h.1, h.2.symm⟩
  -- Apply the accepted propagation limit to the compact recurrences.
  apply compact_mode_propagation_limit k P hPm W hW hWi C D hC hD hPb
    (fun _ _ => 1) (fun _ => measurable_const) (fun _ _ => zero_le_one) (fun _ _ => le_rfl)
    Fn F hFn hFm h₀ hbound
  · intro j hj n x hx
    simpa only [P, dite_eq_left hj, mul_one] using hstep j hj n x hx
  · exact hfull

/-- Compact free propagation converges to the Gaussian at the accumulated clock
 gap, by `compact_gaussian_free_limit`. -/
theorem compact_clock_free_propagation_limit (k : ℕ) (s : ℕ → ℝ)
    (hs : ∀ i j, i < j → j ≤ k → s i < s j)
    (P : ℕ → ℝ → ℝ → ℝ)
    (hP : ∀ i (hi : i + 1 ≤ k) x y,
      P i x y = symmetricGaussianTransitionClock (s (i + 1) - s i)
        (sub_pos.mpr (hs i (i + 1) (by omega) hi)) x y)
    (R : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ)
    (hm : ∀ n h i, Measurable (fun z : ℝ × ℝ => R n h i z.1 z.2))
    (h₀ : ∀ n i x y, x ∈ fredholmBox n → y ∈ fredholmBox n → R n 0 i x y = P i x y)
    (hstep : ∀ n h i x y, x ∈ fredholmBox n → y ∈ fredholmBox n →
      IntegrableOn (fun z => P i x z * R n h (i + 1) z y) (fredholmBox n) ∧
      R n (h + 1) i x y = ∫ z in fredholmBox n, P i x z * R n h (i + 1) z y) :
    ∀ h i (hi : i + h + 1 ≤ k) x y,
      (∀ n, x ∈ fredholmBox n → y ∈ fredholmBox n →
        0 ≤ R n h i x y ∧ R n h i x y ≤
          symmetricGaussianTransitionClock (s (i + h + 1) - s i)
            (sub_pos.mpr (hs i (i + h + 1) (by omega) hi)) x y) ∧
      Tendsto (fun n => R n h i x y) atTop
        (nhds (symmetricGaussianTransitionClock (s (i + h + 1) - s i)
          (sub_pos.mpr (hs i (i + h + 1) (by omega) hi)) x y)) := by
  -- Substitute the actual adjacent clock kernels into the checked compact limit.
  apply compact_gaussian_free_limit k s hs R hm
  · intro n i hi x y hx hy
    rw [h₀ n i x y hx hy, hP i hi]
  · intro n h i hi x y hx hy
    simpa only [hP i (show i + 1 ≤ k by omega)] using hstep n h i x y hx hy

/-- Compact backward mode propagation tends to the terminal-normalized Hermite
mode, by `compact_mode_propagation_limit` and `hermite_clock_terminal_mode_step`. -/
theorem compact_terminal_hermite_mode_limit (k : ℕ) (s : ℕ → ℝ)
    (hs : ∀ j < k, s (j + 1) < s j) (m : ℕ) (c : ℝ)
    (W : ℝ → ℝ) (hW : ∀ x, 0 ≤ W x) (hWi : Integrable (fun x => W x ^ 2))
    (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hG : ∀ j (hj : j < k) x y,
      |symmetricGaussianTransitionClock (s j - s (j + 1)) (sub_pos.mpr (hs j hj)) x y| ≤
        C * W x * W y)
    (Fn : ℕ → ℕ → ℝ → ℝ) (hFn : ∀ n j, Measurable (Fn n j))
    (h₀ : ∀ n x, x ∈ fredholmBox n → Fn n 0 x =
      Real.exp (-(m : ℝ) * (c - s 0)) * hermiteMode m x)
    (hbound : ∀ x, |Real.exp (-(m : ℝ) * (c - s 0)) * hermiteMode m x| ≤ D * W x)
    (hstep : ∀ j (hj : j < k) n x, x ∈ fredholmBox n →
      IntegrableOn (fun z => symmetricGaussianTransitionClock (s j - s (j + 1))
        (sub_pos.mpr (hs j hj)) x z * Fn n j z) (fredholmBox n) ∧
      Fn n (j + 1) x = ∫ z in fredholmBox n,
        symmetricGaussianTransitionClock (s j - s (j + 1))
          (sub_pos.mpr (hs j hj)) x z * Fn n j z) :
    ∀ j ≤ k,
      (∀ n x, x ∈ fredholmBox n → |Fn n j x| ≤
        (C * ∫ z, W z ^ 2) ^ j * D * W x) ∧
      ∀ x, Tendsto (fun n => Fn n j x) atTop
        (nhds (Real.exp (-(m : ℝ) * (c - s j)) * hermiteMode m x)) := by
  classical
  -- Extend the finite family by zero outside the clock interval.
  let P (j : ℕ) (x y : ℝ) := if hj : j < k then
    symmetricGaussianTransitionClock (s j - s (j + 1)) (sub_pos.mpr (hs j hj)) x y else 0
  let F (j : ℕ) (x : ℝ) := Real.exp (-(m : ℝ) * (c - s j)) * hermiteMode m x
  have hPm (j : ℕ) (x : ℝ) : Measurable (P j x) := by
    by_cases hj : j < k
    · simp only [P, dite_eq_left hj]
      unfold symmetricGaussianTransitionClock symmetricGaussianTransition gaussianPDFReal
      fun_prop
    · simp [P, hj]
  have hPb (j : ℕ) (x y : ℝ) : |P j x y| ≤ C * W x * W y := by
    by_cases hj : j < k
    · simpa only [P, dite_eq_left hj] using hG j hj x y
    · simp only [P, dite_eq_right hj, abs_zero]
      exact mul_nonneg (mul_nonneg hC (hW x)) (hW y)
  have hFm (j : ℕ) : Measurable (F j) := by
    unfold F hermiteMode gaussianPDFReal
    fun_prop
  -- The Hermite eigenfunction identity gives the full-line backward recurrence.
  have hfull (j : ℕ) (hj : j < k) (x : ℝ) :
      Integrable (fun z => P j x z * (1 : ℝ) * F j z) ∧
      F (j + 1) x = ∫ z, P j x z * (1 : ℝ) * F j z := by
    have h := hermite_clock_terminal_mode_step (s (j + 1)) (s j) c x (hs j hj) m
    simpa only [P, dite_eq_left hj, F, mul_one] using ⟨h.1, h.2.symm⟩
  -- Pass from the compact recurrence to the full-line factors.
  apply compact_mode_propagation_limit k P hPm W hW hWi C D hC hD hPb
    (fun _ _ => 1) (fun _ => measurable_const) (fun _ _ => zero_le_one) (fun _ _ => le_rfl)
    Fn F hFn hFm h₀ hbound
  · intro j hj n x hx
    simpa only [P, dite_eq_left hj, mul_one] using hstep j hj n x hx
  · exact hfull

end PathLaws
