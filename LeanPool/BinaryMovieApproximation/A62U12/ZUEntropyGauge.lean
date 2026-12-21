/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZTPhysicalRates

/-! Stationary rate affinities are unchanged under removal of the complete
Doob coboundary, including its boundary restart contribution. -/

@[expose] public section
noncomputable section
namespace A62U12.Physical
open A62U12.Palm A62U12.Stopped
variable {W M L : Type*} [Fintype W] [Fintype M] [DecidableEq M] [Fintype L]
  {X : M → L → Type*} [∀ m l, Fintype (X m l)] [∀ m l, DecidableEq (X m l)]
  (A : Machine W M L X)
/-- Sum an edge observable against stationary physical jump flux. -/
def flux (f : Site A → Site A → ℝ) := ∑ x, rho A x * ∑ y, physical A x y * f x y
/-- Stationary flux of forward/reverse log rate ratios. -/
def sigma := flux A (affinity (physical A))
/-- Raw edge affinity corrected by the log ratio of mark normalizers. -/
def residual (x y : Site A) := affinity (raw A) x y + (Real.log (prob A y)-Real.log (prob A x))
/-- Stationary total rate of internal transitions, excluding branch crossings. -/
def traffic := ∑ x, rho A x * ∑ y, inner A x y

theorem gauge (f : Site A → Site A → ℝ) (v : Site A → ℝ) :
    flux A (fun x y => f x y + (v y-v x)) = flux A f := by
  simp only [flux,mul_add,Finset.sum_add_distrib,stationary_gradient,add_zero]
theorem flux_congr (f g : Site A → Site A → ℝ)
    (e : ∀ x y, 0 < raw A x y → f x y = g x y) : flux A f = flux A g := by
  unfold flux
  apply Finset.sum_congr rfl; intro x _
  congr 1; apply Finset.sum_congr rfl; intro y _
  by_cases h : 0 < raw A x y
  · rw [e x y h]
  · have hz := (le_of_not_gt h).antisymm (raw_nonneg A x y)
    simp only [physical_conjugate,hz,zero_mul,zero_div]

theorem entropy_reduction (rev : ∀ x y, 0 < raw A x y → 0 < raw A y x) :
    sigma A = flux A (residual A) := by
  have h := gauge A (affinity (raw A)) (fun x => 2*Real.log (pot A x))
  have e : sigma A = flux A (fun x y => affinity (raw A) x y +
    (2*Real.log (pot A y)-2*Real.log (pot A x))) := by
    apply flux_congr; intro x y hxy
    rw [affinity,physical_conjugate,physical_conjugate]
    rw [doob_affinity hxy (rev x y hxy) (pot_pos A x) (pot_pos A y)]
    unfold affinity; ring
  exact e.trans (h.trans (gauge A (affinity (raw A)) (fun x => Real.log (prob A x))).symm)

theorem flow_entropy (rev : ∀ x y, 0 < raw A x y → 0 < raw A y x)
    (hρ : ∀ x, 0 < rho A x) :
    flux A (affinity (fun x y => rho A x * physical A x y)) = sigma A := by
  have : flux A (affinity (fun x y => rho A x * physical A x y)) =
      flux A (fun x y => affinity (physical A) x y +
        (-Real.log (rho A y)- -Real.log (rho A x))) := by
    apply flux_congr; intro x y xy
    have pos (x y : Site A) (h : 0 < raw A x y) : 0 < physical A x y := by
      rw [physical_conjugate]; exact div_pos (mul_pos h (pot_pos A _)) (pot_pos A _)
    simp only [affinity,Real.log_div (mul_pos (hρ _) (pos _ _ xy)).ne'
      (mul_pos (hρ _) (pos _ _ (rev _ _ xy))).ne',
      Real.log_mul (hρ _).ne' (pos _ _ xy).ne',Real.log_mul (hρ _).ne' (pos _ _ (rev _ _ xy)).ne',
      Real.log_div (pos _ _ xy).ne' (pos _ _ (rev _ _ xy)).ne']
    ring
  exact this.trans (gauge A _ (fun x => -Real.log (rho A x)))
end A62U12.Physical
