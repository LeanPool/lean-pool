/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14NativeCartesianRadialGeometry

/-! # Eq14 Native Cartesian Power Geometry -/

public section
noncomputable section
open Set MeasureTheory
open scoped Pointwise

namespace C181Broader

/-- Physical dimension of a positive Cartesian power, indexed by one
less than the number of factors. No zero-dimensional case is needed. -/
@[expose] def eq14NativePowerDim (d : ℕ) : ℕ → ℕ
  | 0 => d
  | n + 1 => eq14NativePowerDim d n + d

/-- The actual Cartesian power flattened in consecutive Euclidean
coordinate blocks by the proven native binary pair chart. Index n gives
n+1 copies of the same physical set. -/
@[expose] def eq14NativePowerBody {d : ℕ} (A : Set (PhysicalSpace d)) :
    (n : ℕ) → Set (PhysicalSpace (eq14NativePowerDim d n))
  | 0 => A
  | n + 1 => (eq14NativePairCoordinates (eq14NativePowerDim d n) d) ⁻¹'
      (eq14NativePowerBody A n ×ˢ A)

theorem eq14_native_power_dimension (d n : ℕ) :
    eq14NativePowerDim d n = (n + 1) * d := by
  induction n with
  | zero => simp [eq14NativePowerDim]
  | succ n hn =>
    rw [eq14NativePowerDim, hn, Nat.succ_mul]
    simp only [Nat.add_mul, one_mul]

/-- The original R dilation is unchanged in every factor. -/
theorem eq14_native_power_dilate {d : ℕ} (A : Set (PhysicalSpace d)) (R : ℝ) (n : ℕ) :
    eq14NativePowerBody (R • A) n = R • eq14NativePowerBody A n := by
  induction n with
  | zero => rfl
  | succ n hn =>
    change (eq14NativePairCoordinates (eq14NativePowerDim d n) d) ⁻¹'
      (eq14NativePowerBody (R • A) n ×ˢ (R • A)) =
        R • ((eq14NativePairCoordinates (eq14NativePowerDim d n) d) ⁻¹'
          (eq14NativePowerBody A n ×ˢ A))
    rw [hn, ← eq14_native_pair_dilate]

/-- A fixed positive power of the original convex body is again an
admissible convex body, with no cross-coordinate restriction. -/
theorem eq14_native_power_convex_body {d : ℕ} (A : Set (PhysicalSpace d))
    (ha : IsCompact A) (ca : Convex ℝ A) (ia : (interior A).Nonempty) (n : ℕ) :
    IsCompact (eq14NativePowerBody A n) ∧ Convex ℝ (eq14NativePowerBody A n) ∧
      (interior (eq14NativePowerBody A n)).Nonempty := by
  induction n with
  | zero => exact ⟨ha, ca, ia⟩
  | succ n hn =>
    exact eq14_native_pair_convex_body (eq14NativePowerBody A n) A
      hn.1 ha hn.2.1 ca hn.2.2 ia

end C181Broader
