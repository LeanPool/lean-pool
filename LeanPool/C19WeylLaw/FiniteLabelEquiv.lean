/-
Copyright (c) 2027 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19WeylLaw.ThresholdMargin

/-!
# Inverse label maps inside a resolved finite integer cube

Every finite Fourier label returns from its signed integer representative.
Conversely, once the periodic grid is larger than twice a fixed integer
cutoff, every integer triple in that cube has the same signed representative
after embedding in the finite Fourier labels.
-/

@[expose] public section

namespace WeylC19

open LeanDirac
noncomputable section


/-- Embedding the signed representative of any finite Fourier label gives
back that exact mode, without a low-energy assumption. -/
theorem embedded_signed_label (L : ℕ)
    (label : PeriodicCubicMomentum L) :
    embeddedIntegerLabel L (signedIntegerLabel L label) = label := by
  funext axis
  exact (label axis).coe_valMinAbs

/-- A fixed integer triple inside the cutoff is recovered by the signed
finite-label readout whenever the periodic grid exceeds twice the cutoff. -/
theorem signed_embedded_label_of_cube (L : ℕ) [NeZero L]
    (cutoff : ℕ) (integerLabel : Fin 3 → ℤ)
    (hmem : integerLabel ∈ integerCube cutoff)
    (hlarge : 2 * cutoff < L) :
    signedIntegerLabel L (embeddedIntegerLabel L integerLabel) =
      integerLabel := by
  have hcoordinates : ∀ axis, integerLabel axis ∈
      Finset.Icc (-(cutoff : ℤ)) cutoff := by
    simpa only [integerCube, Fintype.mem_piFinset] using hmem
  have hsize : ∀ axis, 2 * (integerLabel axis).natAbs < L := by
    intro axis
    have hb := Finset.mem_Icc.mp (hcoordinates axis)
    have hnat : (integerLabel axis).natAbs ≤ cutoff := by omega
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hnat) hlarge
  funext axis
  exact embedded_integer_label_signed L integerLabel
    (integer_label_chart_of_large_period L integerLabel hsize) axis

/-- The comparison energy in the finite label coordinates is exactly the
same integer-box quadratic energy after changing labels. -/
theorem finite_comparison_is_integer_box (L : ℕ)
    (boxLength : ℝ) (label : PeriodicCubicMomentum L) :
    continuumBoxStiffness L boxLength label =
      integerBoxStiffness boxLength (signedIntegerLabel L label) := by
  rfl

end
end WeylC19
