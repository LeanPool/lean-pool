/-
Copyright (c) 2027 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19WeylLaw.FiniteFixedBox

/-!
# Fixed integer labels in a refining periodic box

An integer momentum label has a canonical image in every finite periodic
Fourier basis. Once the period is large enough to put that integer in the
principal chart, Mathlib's signed representative recovers the same integer.
This supplies the label-identification step needed before comparing counts.
-/

@[expose] public section

namespace WeylC19

open LeanDirac
noncomputable section

/-- Map an integer triple into the finite periodic Fourier label set. -/
def embeddedIntegerLabel (L : ℕ)
    (integerLabel : Fin 3 → ℤ) : PeriodicCubicMomentum L :=
  fun axis => (integerLabel axis : ZMod L)


/-- A period more than twice the magnitude of every integer coordinate puts
the fixed label in the signed principal Fourier chart. -/
theorem integer_label_chart_of_large_period (L : ℕ)
    (integerLabel : Fin 3 → ℤ)
    (hlarge : ∀ axis, 2 * (integerLabel axis).natAbs < L) :
    ∀ axis, -(L : ℤ) < 2 * integerLabel axis ∧
      2 * integerLabel axis ≤ (L : ℤ) := by
  intro axis
  have h := hlarge axis
  constructor <;> omega

/-- Within the principal chart, the signed representative of an embedded
integer Fourier label is exactly the original integer. The chart condition
is strict only at the negative Nyquist boundary. -/
theorem embedded_integer_label_signed (L : ℕ) [NeZero L]
    (integerLabel : Fin 3 → ℤ)
    (hchart : ∀ axis, -(L : ℤ) < 2 * integerLabel axis ∧
      2 * integerLabel axis ≤ (L : ℤ)) (axis : Fin 3) :
    ((embeddedIntegerLabel L integerLabel axis).valMinAbs) =
      integerLabel axis := by
  apply (ZMod.valMinAbs_spec
    (embeddedIntegerLabel L integerLabel axis) (integerLabel axis)).2
  constructor
  · rfl
  · change -(L : ℤ) < integerLabel axis * 2 ∧
      integerLabel axis * 2 ≤ (L : ℤ)
    simpa only [mul_comm] using hchart axis

/-- The continuum box stiffness of a fixed integer label is independent of
the refining finite period once its signed representative stabilizes. -/
theorem embedded_integer_box_stiffness (L : ℕ) [NeZero L]
    (integerLabel : Fin 3 → ℤ) (boxLength : ℝ)
    (hchart : ∀ axis, -(L : ℤ) < 2 * integerLabel axis ∧
      2 * integerLabel axis ≤ (L : ℤ)) :
    continuumBoxStiffness L boxLength
      (embeddedIntegerLabel L integerLabel) =
      12 * (2 * Real.pi / boxLength) ^ 2 *
        (((integerLabel 0 : ℤ) : ℝ) ^ 2 +
          ((integerLabel 1 : ℤ) : ℝ) ^ 2 +
          ((integerLabel 2 : ℤ) : ℝ) ^ 2) := by
  unfold continuumBoxStiffness
  simp only [embedded_integer_label_signed L integerLabel hchart]

end
end WeylC19
