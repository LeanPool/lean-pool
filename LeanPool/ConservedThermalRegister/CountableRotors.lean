/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.RateMarginCore
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Countable Rotors -/

@[expose] public section

namespace C200.Physical
open Finset U3
open scoped ENNReal
noncomputable section

/-- The finite-dimensional product mass of the full, untruncated integer site law. -/
def rawIntegerMass (w : ℤ → ℝ≥0∞) {d : ℕ} (x : Fin d → ℤ) : ℝ≥0∞ := ∏ i, w (x i)

/-- Countable pushforward, including every integer preimage of an address. -/
def epush {A B : Type*} (w : A → ℝ≥0∞) (f : A → B) (b : B) : ℝ≥0∞ := by
  classical
  exact ∑' a, if f a = b then w a else 0

/-- Discrete integration after pushforward is integration of the pulled-back
test, including nonsummable tests in the extended nonnegative reals. -/
theorem epush_eval {A B : Type*} (w : A → ℝ≥0∞) (f : A → B) (h : B → ℝ≥0∞) :
    ∑' b, epush w f b * h b = ∑' a, w a * h (f a) := by
  classical
  simp only [epush, ←ENNReal.tsum_mul_right]
  rw [tsum_comm]
  apply tsum_congr; intro a
  simp [ite_mul]

/-- Countable pushforwards compose without finite-support or tail assumptions. -/
theorem epush_comp {A B C : Type*} (w : A → ℝ≥0∞) (f : A → B) (g : B → C) :
    epush (epush w f) g = epush w (g ∘ f) := by
  classical
  funext c
  have h := epush_eval w f (fun b => if g b = c then 1 else 0)
  simpa only [epush, mul_ite, mul_one, mul_zero, Function.comp_apply] using h

/-- The single-site law normalized on ℤ normalizes each full infinite-alphabet product. -/
theorem rawIntegerMass_norm (w : ℤ → ℝ≥0∞) (hw : ∑' n, w n = 1) (d : ℕ) :
    ∑' x : Fin d → ℤ, rawIntegerMass w x = 1 := by
  induction d with
  | zero => simp [rawIntegerMass, tsum_fintype]
  | succ d ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (d + 1) => ℤ)).tsum_eq (rawIntegerMass w), tsum_prod']
    simp only [Fin.consEquiv_apply]
    have split (a : ℤ) (x : Fin d → ℤ) :
        rawIntegerMass w (Fin.cons a x) = w a * rawIntegerMass w x := by
      unfold rawIntegerMass; rw [Fin.prod_univ_succ]; simp
    simp only [split, ENNReal.tsum_mul_left, ih, mul_one, hw]

/-- The *actual* native charge law of d iid integer rotors under the printed address Q. -/
def integerCharge (w : ℤ → ℝ≥0∞) (d : ℕ) : G d → ℝ≥0∞ :=
  epush (rawIntegerMass w) (Q (d := d))

/-- Normalization of the integer charge uses all infinite site preimages. -/
theorem integerCharge_norm (w : ℤ → ℝ≥0∞) (hw : ∑' n, w n = 1) (d : ℕ) :
    ∑ g, integerCharge w d g = 1 := by
  have h := epush_eval (rawIntegerMass w) (Q (d := d)) (fun _ => 1)
  simpa only [integerCharge, mul_one, tsum_fintype, rawIntegerMass_norm w hw] using h

/-- Native deletion removes the oldest independent full integer rotor, not a
chosen low bit or a truncated noise coordinate. -/
theorem integerCharge_drop (w : ℤ → ℝ≥0∞) (hw : ∑' n, w n = 1) (d : ℕ) :
    epush (integerCharge w (d + 1)) (nativeDrop d) = integerCharge w d := by
  classical
  unfold integerCharge
  rw [epush_comp]
  funext y
  unfold epush
  rw [← (Fin.consEquiv (fun _ : Fin (d + 1) => ℤ)).tsum_eq _, tsum_prod']
  simp only [Fin.consEquiv_apply, Function.comp_apply]
  have pt (a : ℤ) (x : Fin d → ℤ) : nativeDrop d (Q (Fin.cons a x)) = Q x := by
    change U3.drop d (Q (Fin.cons a x)) = Q x
    simp [drop_Q]
  have split (a : ℤ) (x : Fin d → ℤ) : rawIntegerMass w (Fin.cons a x) = w a * rawIntegerMass w x
    := by
    unfold rawIntegerMass; rw [Fin.prod_univ_succ]; simp
  have key (a : ℤ) (x : Fin d → ℤ) : (if Q x = y then w a * rawIntegerMass w x else 0) =
      w a * (if Q x = y then rawIntegerMass w x else 0) := by split <;> simp
  simp only [pt, split, key, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, hw, one_mul]
  apply tsum_congr; intro x; by_cases hx : Q x = y <;> simp [hx]
/-- Contribution of the last independent rotor, folded through its native coefficient;
the integer range is unrestricted. -/
def siteContribution (w : ℤ → ℝ≥0∞) (d : ℕ) : G (d + 1) → ℝ≥0∞ :=
  epush w (fun a => ((F (d + 1) * a : ℤ) : G (d + 1)))

/-- Appending the last iid rotor is exactly convolution by its full integer-site
contribution after the old charge's native doubling. -/
theorem integerCharge_append (w : ℤ → ℝ≥0∞) (d : ℕ) (y : G (d + 1)) :
    integerCharge w (d + 1) y = ∑ g, integerCharge w d g * siteContribution w d (y - doubleLift d
      g) := by
  classical
  have h := epush_eval (rawIntegerMass w) (Q (d := d)) (fun g => siteContribution w d (y -
    doubleLift d g))
  rw [tsum_fintype] at h
  change _ = ∑ g, epush (rawIntegerMass w) (Q (d := d)) g * _
  rw [h]
  unfold integerCharge epush siteContribution
  simp only [←ENNReal.tsum_mul_left, epush]
  rw [← (Fin.snocEquiv (fun _ : Fin (d + 1) => ℤ)).tsum_eq _, tsum_prod', tsum_comm]
  simp only [Fin.snocEquiv_apply, Q_snoc]
  apply tsum_congr; intro x
  apply tsum_congr; intro a
  have split : rawIntegerMass w (Fin.snoc x a) = rawIntegerMass w x * w a := by
    unfold rawIntegerMass; rw [Fin.prod_univ_castSucc]; simp
  rw [split]
  have eqv : doubleLift d (Q x) + ((F (d + 1) * a : ℤ) : G (d + 1)) = y ↔
      ((F (d + 1) * a : ℤ) : G (d + 1)) = y - doubleLift d (Q x) := by
    rw [eq_sub_iff_add_eq, add_comm (doubleLift d (Q x))]
  simp only [eqv, mul_ite, mul_zero]

end
end C200.Physical
