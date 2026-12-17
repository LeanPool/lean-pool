/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicSmallGasLocalFill

/-! # Cubic Native Planar Fill -/

@[expose] public section

namespace U1.Chi
open Finset U1.OpenFace
noncomputable section

/-- A chosen occupied root of a native small contour. -/
def torusSmallRoot (N : ℕ) (ell : ℕ) (U : TorusSmallSpec N ell) :
    TypedTorusCheck N :=
  U.property.2.1.1.choose

theorem torusSmallRoot_mem (N : ℕ) (ell : ℕ) (U : TorusSmallSpec N ell) :
    torusSmallRoot N ell U ∈ U.val :=
  U.property.2.1.1.choose_spec

/-- Native localized correction for a species, using its fixed rooted finite fill. -/
def torusSmallFill (N : ℕ) [NeZero N] (ell : ℕ) (hEll : 2 * ell + 1 ≤ N)
    (U : TorusSmallSpec N ell) : TorusSpin N :=
  (nativeSmallSpec_has_local_fill N ell hEll U (torusSmallRoot N ell U)
      (torusSmallRoot_mem N ell U)).choose

theorem torusSmallFill_syndrome (N : ℕ) [NeZero N] (ell : ℕ) (hEll : 2 * ell + 1 ≤ N)
    (U : TorusSmallSpec N ell) :
    torusSyndrome N (torusSmallFill N ell hEll U) = torusTypedBitmap N U.val :=
  (nativeSmallSpec_has_local_fill N ell hEll U (torusSmallRoot N ell U)
        (torusSmallRoot_mem N ell U)).choose_spec.1

theorem torusSmallFill_local (N : ℕ) [NeZero N] (ell : ℕ) (hEll : 2 * ell + 1 ≤ N)
    (U : TorusSmallSpec N ell) (p : TorusSite N) (hp : torusSmallFill N ell hEll U p ≠ 0) :
    ∃ d : Site,
      cubicShort U.val.card d ∧ -p = (torusSmallRoot N ell U).2 + torusProject N d :=
  (nativeSmallSpec_has_local_fill N ell hEll U (torusSmallRoot N ell U)
          (torusSmallRoot_mem N ell U)).choose_spec.2
    p hp

/-- Coordinate on the designated physical torus axis. -/
def torusAxis (N : ℕ) (i : CubicPrime) (p : TorusSite N) : ZMod N :=
  match i with
  | .x => p.1
  | .y => p.2.1
  | .z => p.2.2

theorem torusAxis_project (N : ℕ) (i : CubicPrime) (p : Site) :
    torusAxis N i (torusProject N p) = ((axisCoordinate i p : ℤ) : ZMod N) := by
  cases i <;> rfl

theorem torusAxis_add (N : ℕ) (i : CubicPrime) (a b : TorusSite N) :
    torusAxis N i (a + b) = torusAxis N i a + torusAxis N i b := by cases i <;> rfl

theorem torusAxis_neg (N : ℕ) (i : CubicPrime) (a : TorusSite N) :
    torusAxis N i (-a) = -torusAxis N i a := by cases i <;> rfl

theorem torusAxis_ext (N : ℕ) (axis : CubicPrime) (a b : TorusSite N)
    (h : torusAxis N axis a = torusAxis N axis b)
    (ha : torusAxis N (tangentA axis) a = torusAxis N (tangentA axis) b)
    (hb : torusAxis N (tangentB axis) a = torusAxis N (tangentB axis) b) : a = b :=
  by
  cases axis
  · exact Prod.ext h (Prod.ext ha hb)
  · exact Prod.ext ha (Prod.ext h hb)
  · exact Prod.ext ha (Prod.ext hb h)

/-- Bookkeeping for an integer direction in a radius-s window. -/
def centeredStepIndex (s : ℕ) (z : ℤ) (hz : -(s : ℤ) ≤ z ∧ z ≤ s) : Fin (2 * s + 1) :=
  ⟨(z + s).toNat, by omega⟩

theorem centeredStepIndex_exact (s : ℕ) (z : ℤ) (hz : -(s : ℤ) ≤ z ∧ z ≤ s) :
    (centeredStepIndex s z hz : ℤ) = z + s := by exact Int.toNat_of_nonneg (by omega)

/-- Every filled site in a fixed physical plane is encoded by only two bounded
integer tangent displacements. The count does not multiply by the plane size. -/
theorem torusSmallFill_planar_count (N : ℕ) [NeZero N] (ell : ℕ) (hEll : 2 * ell + 1 ≤ N)
    (U : TorusSmallSpec N ell) (E : Finset (TorusSite N)) (axis : CubicPrime) (b : ZMod N)
    (hPlane : ∀ p ∈ E, torusAxis N axis p = b) :
    (E.filter (fun p => torusSmallFill N ell hEll U p ≠ 0)).card ≤ (3 * U.val.card) ^ 2 := by
  classical
  let S := E.filter (fun p => torusSmallFill N ell hEll U p ≠ 0)
  let s := U.val.card
  let d (x : ↥S) :=
    (torusSmallFill_local N ell hEll U x.val (mem_filter.mp x.property).2).choose
  have hd (x : ↥S) :=
    (torusSmallFill_local N ell hEll U x.val (mem_filter.mp x.property).2).choose_spec
  let f (x : ↥S) : Fin (2 * s + 1) × Fin (2 * s + 1) :=
    (centeredStepIndex s (axisCoordinate (tangentA axis) (d x)) ((hd x).1 _),
      centeredStepIndex s (axisCoordinate (tangentB axis) (d x)) ((hd x).1 _))
  have hInj : Function.Injective f := by
    intro x y hxy
    have h₀ := congrArg (fun t : Fin (2 * s + 1) × Fin (2 * s + 1) => (t.1 : ℤ)) hxy
    have h₁ := congrArg (fun t : Fin (2 * s + 1) × Fin (2 * s + 1) => (t.2 : ℤ)) hxy
    dsimp only [f] at h₀ h₁
    simp only [centeredStepIndex_exact] at h₀ h₁
    have he (i : CubicPrime) (h : axisCoordinate i (d x) = axisCoordinate i (d y)) :
      torusAxis N i x.val = torusAxis N i y.val :=
      by
      have hx := congrArg (torusAxis N i) (hd x).2
      have hy := congrArg (torusAxis N i) (hd y).2
      rw [torusAxis_neg, torusAxis_add, torusAxis_project, h] at hx
      rw [torusAxis_neg, torusAxis_add, torusAxis_project] at hy
      exact neg_injective (hx.trans hy.symm)
    exact
      Subtype.ext
        (torusAxis_ext N axis _ _
          ((hPlane x.val (mem_filter.mp x.property).1).trans
            (hPlane y.val (mem_filter.mp y.property).1).symm)
          (he _ (add_right_cancel h₀)) (he _ (add_right_cancel h₁)))
  have hcard : S.card ≤ (2 * s + 1) ^ 2 := by
    simpa [Fintype.card_prod, Fintype.card_fin, pow_two] using
      Fintype.card_le_of_injective f hInj
  have hs : 0 < s := card_pos.mpr U.property.2.1.1
  exact hcard.trans (Nat.pow_le_pow_left (by omega : 2 * s + 1 ≤ 3 * s) 2)

end
end U1.Chi
