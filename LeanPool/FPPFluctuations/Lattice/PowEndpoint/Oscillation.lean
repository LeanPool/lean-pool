/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowEndpoint.Pin
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Markov's inequality for the oscillation of the ordered strip costs. -/

public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace FPPLattice

open CurvatureVariance

private theorem pow_endpoint_window_inc {A : ℤ → ℝ} {a : ℤ} {b E : ℝ} {m : ℕ}
    (h : ∀ y : ℤ, a ≤ y → y < a + m → |A (y + 1) - A y - b| ≤ E) :
    |A (a + m) - A a - m * b| ≤ m * E := by
  induction m with
  | zero => simp
  | succ k ih =>
    have h₀ := ih (fun y hy hyk => h y hy (by omega))
    have h₁ := h (a + (k : ℤ)) (by omega) (by omega)
    simp only [Nat.cast_succ, ← add_assoc]
    have he : A (a + k + 1) - A a - ((k : ℝ) + 1) * b =
        (A (a + k + 1) - A (a + k) - b) + (A (a + k) - A a - k * b) := by ring
    rw [he]
    calc
      _ ≤ |A (a + k + 1) - A (a + k) - b| + |A (a + k) - A a - k * b| := abs_add_le _ _
      _ ≤ E + k * E := add_le_add h₁ h₀
      _ = _ := by ring

/-- Control the probability that the point-cost difference varies by more than
one inside the terminal window, using a uniform estimate on adjacent mean increments. -/
theorem pow_endpoint_measure_oscillation
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : Integrable (fun x : ℝ≥0 => (x : ℝ)) F)
    (P : Measure (Config 1)) (hP : IsIIDWeights P F)
    {n : ℕ} (hn : 2 ≤ n) {i j : ℤ} (hij : i < j)
    (l : ℤ) (m : ℕ) {b E : ℝ}
    (hincr : ∀ k : ℤ, k = i ∨ k = j → ∀ y : ℤ, l ≤ y → y < l + m →
      |(∫ ω, powEndpointTime n ω 0 (y - k + 1) ∂P) -
        (∫ ω, powEndpointTime n ω 0 (y - k) ∂P) - b| ≤ E) :
    let u := l + (m : ℤ)
    P {ω | 1 < powEndpointTime n ω i u - powEndpointTime n ω j u -
      (powEndpointTime n ω i l - powEndpointTime n ω j l)} ≤
      ENNReal.ofReal (2 * m * E) := by
  let u := l + (m : ℤ)
  let A (k y : ℤ) := ∫ ω, powEndpointTime n ω k y ∂P
  let D (y : ℤ) (ω : Config 1) := powEndpointTime n ω i y - powEndpointTime n ω j y
  let X (ω : Config 1) := D u ω - D l ω
  have hint (k y : ℤ) : Integrable (fun ω => powEndpointTime n ω k y) P :=
    pow_integrable_stripTime_toReal F hF P hP hn k y
  have hD (y : ℤ) : Integrable (D y) P := (hint i y).sub (hint j y)
  have hX : Integrable X P := (hD u).sub (hD l)
  have hX₀ : ∀ ω, 0 ≤ X ω := by
    intro ω
    exact sub_nonneg.mpr (pow_monotone_stripTime_toReal_sub hn ω hij (by dsimp [u]; omega))
  have hwin (k : ℤ) (hk : k = i ∨ k = j) :
      |A k u - A k l - m * b| ≤ m * E := by
    apply pow_endpoint_window_inc
    intro y hyl hyu
    have he (z : ℤ) : A k z = A 0 (z - k) := pow_integral_stripTime_toReal_eq F P hP n k z
    rw [he, he, show y + 1 - k = y - k + 1 by omega]
    exact hincr k hk y hyl hyu
  apply (hX.measure_le_integral (ae_of_all _ hX₀) (fun _ hw => (show 1 < X _ from hw).le)).trans
  apply ENNReal.ofReal_le_ofReal
  dsimp only [X]
  rw [integral_sub (hD u) (hD l)]
  dsimp only [D]
  rw [integral_sub (hint i u) (hint j u), integral_sub (hint i l) (hint j l)]
  change A i u - A j u - (A i l - A j l) ≤ 2 * m * E
  linarith only [(abs_le.mp (hwin i (Or.inl rfl))).2, (abs_le.mp (hwin j (Or.inr rfl))).1]

end FPPLattice
