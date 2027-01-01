/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19FeynmanKac.Semigroup

/-! # Positive finite-periodic killed kernel and its mass balance -/

@[expose] public section

open Matrix

namespace C19FeynmanKac

noncomputable section

/-- The exact finite-volume imaginary-time kernel, not a new native
real-time update. -/
def killedKernel (L : ℕ) [NeZero L] (V : Site L → ℝ) (t : ℝ) :
    Matrix (Site L) (Site L) ℝ :=
  NormedSpace.exp (t • generator L V)

/-- Applying the kernel to a terminal payoff is the existing Feynman--Kac
evaluation, with all coincident periodic destinations retained. -/
theorem killedKernel_payoff (L : ℕ) [NeZero L]
    (V f : Site L → ℝ) (t : ℝ) (x : Site L) :
    (killedKernel L V t *ᵥ f) x =
      ((NormedSpace.exp (t • generator L V) *ᵥ f) x) := rfl

/-- Each matrix entry is nonnegative at nonnegative imaginary time when
uniformization is admissible. -/
theorem killedKernel_nonneg (L : ℕ) [NeZero L]
    (V : Site L → ℝ) {rate t : ℝ}
    (hrate : 0 < rate) (ht : 0 ≤ t)
    (hV0 : ∀ x, 0 ≤ V x)
    (hV : ∀ x, 24 / 19 + V x ≤ rate)
    (x y : Site L) : 0 ≤ killedKernel L V t x y := by
  have h := periodic_payoff_nonneg L V (Pi.single y 1)
    hrate ht hV0 hV (fun z => by
      classical
      simp only [Pi.single_apply]
      split <;> norm_num) x
  simpa only [killedKernel, Matrix.mulVec_single_one, Matrix.col_apply] using h

/-- The kernel has unit row mass exactly when there is no killing. This
includes periodic cells where a C19 neighbor is the same site. -/
theorem freeKernel_row_mass (L : ℕ) [NeZero L]
    {rate t : ℝ} (hrate : rate ≠ 0) (x : Site L) :
    ∑ y, killedKernel L (fun _ => 0) t x y = 1 := by
  have h := constant_potential_exact_survival L 0 hrate t x
  simp only [mul_zero, Real.exp_zero] at h
  simpa [killedKernel, Matrix.mulVec, dotProduct] using h

/-- Nonnegative killing can only remove kernel row mass, never create it. -/
theorem killedKernel_row_mass_le_one (L : ℕ) [NeZero L]
    (V : Site L → ℝ) {rate t : ℝ}
    (hrate : 0 < rate) (ht : 0 ≤ t)
    (hV0 : ∀ x, 0 ≤ V x)
    (hV : ∀ x, 24 / 19 + V x ≤ rate)
    (x : Site L) :
    ∑ y, killedKernel L V t x y ≤ 1 := by
  have h := (periodic_payoff_bounds L V (fun _ => 1)
    hrate ht hV0 hV (by norm_num : (0 : ℝ) ≤ 1)
    (fun _ => ⟨by norm_num, le_rfl⟩) x).2
  simpa [killedKernel, Matrix.mulVec, dotProduct] using h

/-- At any nonnegative time the row mass also stays nonnegative. -/
theorem killedKernel_row_mass_nonneg (L : ℕ) [NeZero L]
    (V : Site L → ℝ) {rate t : ℝ}
    (hrate : 0 < rate) (ht : 0 ≤ t)
    (hV0 : ∀ x, 0 ≤ V x)
    (hV : ∀ x, 24 / 19 + V x ≤ rate)
    (x : Site L) :
    0 ≤ ∑ y, killedKernel L V t x y := by
  exact Finset.sum_nonneg fun y _ =>
    killedKernel_nonneg L V hrate ht hV0 hV x y

/-- The full row mass is controlled by the smallest and largest killing
rates on the same lattice. These are not pointwise kernel estimates. -/
theorem killedKernel_row_mass_sandwich (L : ℕ) [NeZero L]
    (V : Site L → ℝ) {rate t lo hi : ℝ}
    (hrate : 0 < rate) (ht : 0 ≤ t)
    (hlo : ∀ x, lo ≤ V x) (hhi : ∀ x, V x ≤ hi)
    (hV : ∀ x, 24 / 19 + V x ≤ rate)
    (hhiRate : 24 / 19 + hi ≤ rate)
    (x : Site L) :
    Real.exp (-t * hi) ≤ ∑ y, killedKernel L V t x y ∧
      (∑ y, killedKernel L V t x y) ≤ Real.exp (-t * lo) := by
  have h := periodic_survival_sandwich L V hrate ht hlo hhi hV hhiRate x
  simpa [killedKernel, Matrix.mulVec, dotProduct] using h

/-- Raising the killing potential decreases every individual entry of
the positive finite-volume kernel, not only its row total. -/
theorem killedKernel_antitone_potential (L : ℕ) [NeZero L]
    (V U : Site L → ℝ) {rate t : ℝ}
    (hrate : 0 < rate) (ht : 0 ≤ t)
    (hV : ∀ x, 24 / 19 + V x ≤ rate)
    (hU : ∀ x, 24 / 19 + U x ≤ rate)
    (hVU : ∀ x, V x ≤ U x)
    (x y : Site L) :
    killedKernel L U t x y ≤ killedKernel L V t x y := by
  have h := periodic_payoff_antitone_potential L V U (Pi.single y 1)
    hrate ht hV hU hVU (fun z => by
      classical
      simp only [Pi.single_apply]
      split <;> norm_num) x
  simpa only [killedKernel, Matrix.mulVec_single_one, Matrix.col_apply] using h

/-- The mass surviving the same static potential decreases as elapsed
imaginary time grows. This uses both positivity and exact time composition. -/
theorem killedKernel_row_mass_antitone_time (L : ℕ) [NeZero L]
    (V : Site L → ℝ) {rate t u : ℝ}
    (hrate : 0 < rate) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (hV0 : ∀ x, 0 ≤ V x)
    (hV : ∀ x, 24 / 19 + V x ≤ rate)
    (x : Site L) :
    (∑ y, killedKernel L V (t + u) x y) ≤
      (∑ y, killedKernel L V t x y) := by
  have h := periodic_survival_antitone_time L V hrate ht hu hV0 hV x
  simpa [killedKernel, Matrix.mulVec, dotProduct] using h

/-- The exact kernel obeys the finite-dimensional Chapman--Kolmogorov
composition rule for a fixed static potential. -/
theorem killedKernel_composition (L : ℕ) [NeZero L]
    (V : Site L → ℝ) (t u : ℝ) (x y : Site L) :
    killedKernel L V (t + u) x y =
      ∑ z, killedKernel L V t x z * killedKernel L V u z y := by
  change (NormedSpace.exp ((t + u) • generator L V)) x y = _
  rw [periodic_evolution_semigroup]
  rfl

end
end C19FeynmanKac
