/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113ResetPrimitive
public import LeanPool.FiniteStrictKMSLocality.C113PhysicalAmplification

/-! The literal physical qubit family, onsite Z1, centered jump and centered
completion joined to the true CPTP exponential, positivity improvement and
trace-distance mixing. Diamond/tail estimates and actual-strength identification
are outside this module. -/

@[expose] public section

noncomputable section
open Matrix
open scoped C113 ComplexOrder MatrixOrder Matrix.Norms.Elementwise
namespace C113Physical

/-- The first site of a nonempty chain. -/
def firstSite {N : ℕ} (hN : 1 ≤ N) : Fin N := ⟨0, by omega⟩
/-- The first-site Pauli Z eigenvalue of a basis configuration. -/
def firstPauliValues {N : ℕ} (hN : 1 ≤ N) (x : Basis N) : ℝ :=
  if x (firstSite hN) then -1 else 1

/-- The GKSL generator of the first-site reset model. -/
def physicalResetGenerator {N : ℕ} (hN : 1 ≤ N) (a : ℝ) :
    Op N →L[ℂ] Op N :=
  C113.gibbsResetGenerator 4 (energy (N := N)) (firstPauliValues hN)
    (fun _ : Unit => centeredJump N) a

lemma actual_centeredJump_modular (N : ℕ) :
    modularWeight N * (centeredJump N)ᴴ = centeredJump N * modularWeight N :=
  C113.centeredLift_modular (modularWeight_posDef N) (intensity_posDef N).posSemidef

/-- Exact source G=D_Z1+a L_(C,Bc)+a(rho Tr-id), with the actual centered Bc. -/
theorem physical_reset_actual_generator {N : ℕ} (hN : 1 ≤ N) (a : ℝ) (X : Op N) :
    physicalResetGenerator hN a X =
      C113.generator 0 (fun _ : Unit => pauliZ (firstSite hN)) X +
      (a : ℂ) • C113.generator (centeredCompletion N) (fun _ : Unit => centeredJump N) X +
      (a : ℂ) • (Matrix.trace X • gibbsState N - X) := by
  rw [physicalResetGenerator, C113.gibbsResetGenerator_apply]
  have hz : C113.diagonalHamiltonian (firstPauliValues hN) = pauliZ (firstSite hN) := by
    ext x y
    by_cases hxy : x = y
    · subst y
      cases hb : x (firstSite hN) <;>
        simp [C113.diagonalHamiltonian, firstPauliValues, pauliZ, hb]
    · simp [C113.diagonalHamiltonian, firstPauliValues, pauliZ, Matrix.diagonal, hxy]
  have hc : C113.thermalCompletion (C113.gibbsMass 4 (energy (N := N)))
      (C113.jumpIntensity (fun _ : Unit => centeredJump N)) = centeredCompletion N := by
    simp only [C113.jumpIntensity, Finset.univ_unique, Finset.sum_singleton]
    rfl
  rw [hz, hc]
  rfl

/-- Every finite ancillary system sees the actual physical CPTP evolution. -/
theorem physical_reset_exponential_cptp {N : ℕ} (hN : 1 ≤ N) {m : Type*}
    [Fintype m] {t a : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a)
    {X : Matrix (Basis N × m) (Basis N × m) ℂ} (hX : X.PosSemidef) :
    (C113.matrixAmplification
      (NormedSpace.exp ((t : ℂ) • physicalResetGenerator hN a) : Op N →L[ℂ] Op N) X).PosSemidef ∧
    Matrix.trace (C113.matrixAmplification
      (NormedSpace.exp ((t : ℂ) • physicalResetGenerator hN a) : Op N →L[ℂ] Op N) X) =
        Matrix.trace X := by
  classical
  exact C113.gibbsResetGenerator_exponential_amplification_cptp 4 (energy (N := N))
    (firstPauliValues hN) _ (fun _ => actual_centeredJump_modular N) ht ha hX

theorem physical_reset_density_mixing {N : ℕ} (hN : 1 ≤ N) {t a : ℝ}
    (ht : 0 ≤ t) (ha : 0 ≤ a) {X : Op N} (hX : X.PosSemidef) (htrace : Matrix.trace X = 1) :
    C113.SchattenOne.norm ((NormedSpace.exp ((t : ℂ) • physicalResetGenerator hN a) :
      Op N →L[ℂ] Op N) X - gibbsState N) ≤ 2 * Real.exp (-a*t) :=
  C113.gibbs_reset_density_mixing_bound 4 (energy (N := N)) (firstPauliValues hN) _
    (fun _ => actual_centeredJump_modular N) ht ha hX htrace

theorem physical_reset_unique_fixed {N : ℕ} (hN : 1 ≤ N) {t a : ℝ}
    (ht : 0 < t) (ha : 0 < a) {X : Op N} (hX : X.IsHermitian) (htrace : Matrix.trace X = 1)
    (hfixed : (NormedSpace.exp ((t : ℂ) • physicalResetGenerator hN a) : Op N →L[ℂ] Op N) X = X) :
    X = gibbsState N :=
  C113.gibbs_reset_unique_fixed_state 4 (energy (N := N)) (firstPauliValues hN) _
    (fun _ => actual_centeredJump_modular N) ht ha hX htrace hfixed

theorem physical_reset_evolution_posDef {N : ℕ} (hN : 1 ≤ N) {t a : ℝ}
    (ht : 0 < t) (ha : 0 < a) {X : Op N} (hX : X.PosSemidef) (hne : X ≠ 0) :
    ((NormedSpace.exp ((t : ℂ) • physicalResetGenerator hN a) : Op N →L[ℂ] Op N) X).PosDef :=
  C113.gibbs_reset_evolution_posDef 4 (energy (N := N)) (firstPauliValues hN) _
    (fun _ => actual_centeredJump_modular N) ht ha hX hne

end C113Physical
