/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteRingFermionSupport.C174Fock

/-!
# Unitary phase rotations of the Fock modes

The diagonal unitary with the conjugate phase on an occupied mode multiplies
annihilation by the phase and creation by its conjugate. Taking the physical
Fourier phases realizes cyclic site translation on the full Fock space.
-/

open scoped BigOperators Matrix

@[expose] public section

namespace C174Fock

variable {N : ℕ}

private def phaseFactor (phase : Fin N → ℂ) (q : Config N) (i : Fin N) : ℂ :=
  if q i = true then star (phase i) else 1

/-- The diagonal phase weight of one occupation configuration. -/
def phaseWeight (phase : Fin N → ℂ) (q : Config N) : ℂ :=
  ∏ i : Fin N, if q i = true then star (phase i) else 1

/-- The Fock-space unitary induced by unit-modulus phases on the modes. -/
def phaseRotation (phase : Fin N → ℂ) : Op N := Matrix.diagonal (phaseWeight phase)

private theorem phaseWeight_flip (phase : Fin N → ℂ)
    (hphase : ∀ i, phase i * star (phase i) = 1) (i : Fin N) (q : Config N) :
    phaseWeight phase (flip i q) =
      (if q i = true then phase i else star (phase i)) * phaseWeight phase q := by
  have herase :
      (∏ j ∈ Finset.univ.erase i, phaseFactor phase (flip i q) j) =
        ∏ j ∈ Finset.univ.erase i, phaseFactor phase q j := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [phaseFactor, flip_apply_of_ne (Finset.ne_of_mem_erase hj)]
  have hsplit (p : Config N) :
      phaseWeight phase p =
        phaseFactor phase p i * ∏ j ∈ Finset.univ.erase i, phaseFactor phase p j :=
    (Finset.mul_prod_erase Finset.univ (phaseFactor phase p) (Finset.mem_univ i)).symm
  rw [hsplit (flip i q), hsplit q, herase]
  cases hq : q i
  · simp [phaseFactor, hq]
  · have hunit : phase i * (starRingEnd ℂ) (phase i) = 1 := hphase i
    simp [phaseFactor, hq, ← mul_assoc, hunit]

private theorem phaseWeight_mul_star (phase : Fin N → ℂ)
    (hphase : ∀ i, phase i * star (phase i) = 1) (q : Config N) :
    phaseWeight phase q * star (phaseWeight phase q) = 1 := by
  change (∏ i : Fin N, phaseFactor phase q i) * star (∏ i : Fin N, phaseFactor phase q i) = 1
  rw [star_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  cases hq : q i
  · simp [phaseFactor, hq]
  · simpa only [phaseFactor, hq, ite_true, star_star, mul_comm (star (phase i))] using hphase i

theorem phaseRotation_mul_conjTranspose (phase : Fin N → ℂ)
    (hphase : ∀ i, phase i * star (phase i) = 1) :
    phaseRotation phase * (phaseRotation phase)ᴴ = 1 := by
  rw [phaseRotation, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  apply Matrix.diagonal_eq_one.mpr
  funext q
  exact phaseWeight_mul_star phase hphase q

theorem phaseRotation_conjTranspose_mul (phase : Fin N → ℂ)
    (hphase : ∀ i, phase i * star (phase i) = 1) :
    (phaseRotation phase)ᴴ * phaseRotation phase = 1 := by
  rw [phaseRotation, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  apply Matrix.diagonal_eq_one.mpr
  funext q
  exact (mul_comm _ _).trans (phaseWeight_mul_star phase hphase q)

theorem phaseRotation_mul_ladder (phase : Fin N → ℂ)
    (hphase : ∀ i, phase i * star (phase i) = 1) (i : Fin N) (b : Bool) :
    phaseRotation phase * ladder i b =
      (if b = true then phase i else star (phase i)) • (ladder i b * phaseRotation phase) := by
  apply Matrix.ext
  intro p q
  change (phaseRotation phase * ladder i b) p q =
    (if b = true then phase i else star (phase i)) * (ladder i b * phaseRotation phase) p q
  simp only [phaseRotation, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hp : p = flip i q
  · subst p
    by_cases hq : q i = b
    · rw [phaseWeight_flip phase hphase i q, hq]
      ring
    · simp [ladder_apply, hq]
  · simp [ladder_apply, hp]

theorem phaseRotation_ladder_conjugate (phase : Fin N → ℂ)
    (hphase : ∀ i, phase i * star (phase i) = 1) (i : Fin N) (b : Bool) :
    phaseRotation phase * ladder i b * (phaseRotation phase)ᴴ =
      (if b = true then phase i else star (phase i)) • ladder i b := by
  rw [phaseRotation_mul_ladder phase hphase i b, smul_mul_assoc, mul_assoc,
    phaseRotation_mul_conjTranspose phase hphase, mul_one]

theorem phaseRotation_ann_conjugate (phase : Fin N → ℂ)
    (hphase : ∀ i, phase i * star (phase i) = 1) (i : Fin N) :
    phaseRotation phase * ann i * (phaseRotation phase)ᴴ = phase i • ann i := by
  simpa [ann] using phaseRotation_ladder_conjugate phase hphase i true

theorem phaseRotation_cre_conjugate (phase : Fin N → ℂ)
    (hphase : ∀ i, phase i * star (phase i) = 1) (i : Fin N) :
    phaseRotation phase * cre i * (phaseRotation phase)ᴴ = star (phase i) • cre i := by
  simpa [cre] using phaseRotation_ladder_conjugate phase hphase i false

end C174Fock

end
