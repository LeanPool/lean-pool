/-
Copyright (c) 2027 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19WeylLaw.ThresholdDecision
public import Mathlib.Data.Fintype.Pi

/-!
# One finite integer cube containing every native low mode

The exact C19 lower bound controls signed integer coordinates independently
of the number of cells. A sufficiently large integer cube therefore holds
all native Fourier labels below a fixed scaled threshold. This excludes
Brillouin-zone aliases before a continuum count comparison.
-/

@[expose] public section

namespace WeylC19

open LeanDirac
noncomputable section

/-- The finite set of integer triples with each coordinate between `-cutoff`
and `cutoff`. This is a counting device, not a native action cutoff. -/
def integerCube (cutoff : ℕ) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-(cutoff : ℤ)) cutoff)

/-- The spatial continuum comparison energy of a fixed integer triple. Its
coefficient is the C19 second moment inherited from the action. -/
def integerBoxStiffness (boxLength : ℝ) (integerLabel : Fin 3 → ℤ) : ℝ :=
  12 * (2 * Real.pi / boxLength) ^ 2 *
    (((integerLabel 0 : ℤ) : ℝ) ^ 2 +
      ((integerLabel 1 : ℤ) : ℝ) ^ 2 +
      ((integerLabel 2 : ℤ) : ℝ) ^ 2)


/-- One refinement-independent integer cube contains every native
low-energy signed label when its radius exceeds the proven C19 bound. -/
theorem signed_low_labels_in_integer_cube (L : ℕ) [NeZero L]
    (boxLength threshold : ℝ) (cutoff : ℕ)
    (hcutoff : boxLength ^ 2 * threshold < 32 * (cutoff : ℝ) ^ 2) :
    signedLowLabels L ((boxLength / L) ^ 2 * threshold) ⊆
      integerCube cutoff := by
  intro integerLabel hlow
  change integerLabel ∈
    Fintype.piFinset (fun _ : Fin 3 =>
      Finset.Icc (-(cutoff : ℤ)) cutoff)
  rw [Fintype.mem_piFinset]
  intro axis
  have hbound := signed_low_label_integer_bound L boxLength threshold
    integerLabel hlow axis
  have hsquare : ((integerLabel axis : ℤ) : ℝ) ^ 2 ≤
      (cutoff : ℝ) ^ 2 := by
    nlinarith
  have hreal := abs_le_of_sq_le_sq' hsquare (Nat.cast_nonneg cutoff)
  have hlower : -(cutoff : ℤ) ≤ integerLabel axis := by
    exact_mod_cast hreal.1
  have hupper : integerLabel axis ≤ (cutoff : ℤ) := by
    exact_mod_cast hreal.2
  exact Finset.mem_Icc.mpr ⟨hlower, hupper⟩

/-- Any one coordinate's squared size is bounded by the total squared size
of the integer triple. -/
theorem integer_coordinate_square_le_total (integerLabel : Fin 3 → ℤ)
    (axis : Fin 3) :
    (((integerLabel axis : ℤ) : ℝ) ^ 2) ≤
      (((integerLabel 0 : ℤ) : ℝ) ^ 2 +
        ((integerLabel 1 : ℤ) : ℝ) ^ 2 +
        ((integerLabel 2 : ℤ) : ℝ) ^ 2) := by
  fin_cases axis <;> dsimp <;>
    nlinarith [sq_nonneg ((integerLabel 0 : ℤ) : ℝ),
      sq_nonneg ((integerLabel 1 : ℤ) : ℝ),
      sq_nonneg ((integerLabel 2 : ℤ) : ℝ)]

/-- The continuum comparison count also lies in a fixed finite integer
cube when that cube exceeds the quadratic threshold radius. -/
theorem continuum_low_labels_in_integer_cube
    (boxLength threshold : ℝ) (cutoff : ℕ)
    (hbox : 0 < boxLength)
    (hcutoff : threshold <
      12 * (2 * Real.pi / boxLength) ^ 2 * (cutoff : ℝ) ^ 2)
    (integerLabel : Fin 3 → ℤ)
    (hlow : integerBoxStiffness boxLength integerLabel ≤ threshold) :
    integerLabel ∈ integerCube cutoff := by
  change integerLabel ∈
    Fintype.piFinset (fun _ : Fin 3 =>
      Finset.Icc (-(cutoff : ℤ)) cutoff)
  rw [Fintype.mem_piFinset]
  intro axis
  let q : ℝ := 12 * (2 * Real.pi / boxLength) ^ 2
  have hq : 0 < q := by
    dsimp [q]
    positivity
  have hcoord := integer_coordinate_square_le_total integerLabel axis
  have hscaled := mul_le_mul_of_nonneg_left hcoord hq.le
  change q * (((integerLabel 0 : ℤ) : ℝ) ^ 2 +
    ((integerLabel 1 : ℤ) : ℝ) ^ 2 +
    ((integerLabel 2 : ℤ) : ℝ) ^ 2) ≤ threshold at hlow
  change threshold < q * (cutoff : ℝ) ^ 2 at hcutoff
  have hsquare : (((integerLabel axis : ℤ) : ℝ) ^ 2) ≤
      (cutoff : ℝ) ^ 2 :=
    (lt_of_mul_lt_mul_left
      (lt_of_le_of_lt (hscaled.trans hlow) hcutoff) hq.le).le
  have hreal := abs_le_of_sq_le_sq' hsquare (Nat.cast_nonneg cutoff)
  have hlower : -(cutoff : ℤ) ≤ integerLabel axis := by
    exact_mod_cast hreal.1
  have hupper : integerLabel axis ≤ (cutoff : ℤ) := by
    exact_mod_cast hreal.2
  exact Finset.mem_Icc.mpr ⟨hlower, hupper⟩

end
end WeylC19
