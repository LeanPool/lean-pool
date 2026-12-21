/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanGaugeDerivation at commit
a45d64dff55ceb987c238a5996aa9732f9dd1b28.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.LatticeDiracDerivation.NativeAction
public import LeanPool.LatticeDiracDerivation.Gauge.Frames
public import LeanPool.LatticeDiracDerivation.Gauge.Coupling

/-! # Projected overlaps can have nonzero holonomy -/

@[expose] public section
namespace LeanGauge
open LeanDirac
noncomputable section

open Quaternion
open scoped ComplexConjugate

/-- Project a relative quaternion onto the plane spanned by 1 and K. -/
def readK (q : Q) : ℂ := ⟨q.re, q.imJ⟩
/-- Complex part of the relative frame. -/
def overlap (p q : Q) := readK (star p * q)
/-- Normalize away from zero, with value zero at the origin. -/
def phaseOf (z : ℂ) := z / (‖z‖ : ℂ)
/-- Normalized overlap for transport from the second frame to the first. -/
def projected (p q : Q) := phaseOf (overlap p q)

theorem unit_projected {p q : Q} (h : overlap p q ≠ 0) : ‖projected p q‖ = 1 := by
  simp [projected, phaseOf, div_self (norm_ne_zero_iff.mpr h)]

theorem phase_norm {u : Q} (hu : Phase u) : ‖readK u‖ = 1 := by
  have h := hu.1
  rw [UnitQ, Quaternion.normSq_def', hu.2.1, hu.2.2] at h
  rw [Complex.norm_def]
  have e : Complex.normSq (readK u) = 1 := by
    simpa [Complex.normSq_apply, readK, sq] using h
  rw [e, Real.sqrt_one]

theorem phase_left (x u : Q) (hu : Phase u) :
    readK (star u * x) = conj (readK u) * readK x := by
  apply Complex.ext <;> simp [readK, hu.2.1, hu.2.2, sub_eq_add_neg]

theorem phase_right (x u : Q) (hu : Phase u) :
    readK (x*u) = readK x * readK u := by
  apply Complex.ext <;> simp [readK, hu.2.1, hu.2.2, sub_eq_add_neg]

theorem projected_covariant (p q u v : Q) (hu : Phase u) (hv : Phase v) :
    projected (p*u) (q*v) = conj (readK u) * projected p q * readK v := by
  have eq : overlap (p*u) (q*v) = conj (readK u) * overlap p q * readK v := by
    unfold overlap
    rw [star_mul, mul_assoc, ← mul_assoc (star p), phase_left _ _ hu,
      phase_right _ _ hv, mul_assoc]
  unfold projected phaseOf
  rw [eq, norm_mul, norm_mul, Complex.norm_conj, phase_norm hu, phase_norm hv, one_mul, mul_one]
  ring

/-- Antipodal representatives can have zero overlap. The rule needs a link choice there. -/
theorem exceptional_pair : overlap 1 (⟨0,1,0,0⟩ : Q) = 0 := by
  simp [overlap, readK]
  rfl

/-- First intermediate frame of the nonflat square. -/
def pFrame : Q := ⟨3/5,4/5,0,0⟩
/-- Second intermediate frame of the nonflat square. -/
def qFrame : Q := ⟨3/5,0,0,4/5⟩

theorem example_units : UnitQ pFrame ∧ UnitQ qFrame := by
  norm_num [UnitQ, Quaternion.normSq_def', pFrame, qFrame]

/-- A square with the last two vertices in the same frame. The ordered product
has positive imaginary part. This is conditional on the projection prescription. -/
theorem curved_square :
    (projected 1 pFrame * projected pFrame qFrame * projected qFrame 1 *
      projected 1 1).im > 0 := by
  have a : overlap 1 pFrame = ((3:ℂ)/5) := by
    apply Complex.ext <;> norm_num [overlap, readK, pFrame]
  have b : overlap qFrame 1 = ((3:ℂ)/5) := by
    apply Complex.ext <;> norm_num [overlap, readK, qFrame]
  have c : overlap 1 1 = 1 := by apply Complex.ext <;> norm_num [overlap, readK]
  have d : (overlap pFrame qFrame).im = 16/25 := by
    norm_num [overlap, readK, pFrame, qFrame, Quaternion.imJ_mul]
  have hn : 0 < ‖overlap pFrame qFrame‖ := by
    apply norm_pos_iff.mpr
    intro e
    rw [e] at d
    norm_num at d
  have e : phaseOf (3/5) = 1 := by norm_num [phaseOf, norm_div]
  unfold projected
  rw [a, b, c, e, one_mul, mul_one]
  have one : phaseOf 1 = 1 := by simp [phaseOf]
  rw [one, mul_one, phaseOf, Complex.div_ofReal_im, d]
  exact div_pos (by norm_num) hn

end
end LeanGauge
