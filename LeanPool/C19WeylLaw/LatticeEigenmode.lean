/-
Copyright (c) 2027 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19WeylLaw.NativeSpectrum
public import LeanPool.C19Core.Extensions.InfiniteDynamics

/-!
# Fourier eigenvalue of the native C19 difference

The reverse-bond calculation follows the already established finite periodic
argument in `LeanDirac.FinitePeriodicTangent` at owner commit `2f6c5c4`.
That older module pins a different C19Core revision, so this module checks the
same local identity against the current Core pin before constructing a new
finite-mode counting theorem. This is a source reuse, not a new Weyl law.
-/

@[expose] public section

namespace WeylC19

open LeanDirac
open Complex BigOperators
noncomputable section

theorem phase_reverse (k : LatticeMomentum) (d : C19Neighbor) :
    c19PhaseAngle k (c19Reverse d) = -c19PhaseAngle k d := by
  unfold c19PhaseAngle
  simp_rw [c19_reverse_coord]
  push_cast
  simp_rw [mul_neg]
  exact Finset.sum_neg_distrib
    (s := (Finset.univ : Finset (Fin 3)))
    (f := fun a => k a * (c19Coord a d : ℝ))

theorem character_reverse (k : LatticeMomentum) (d : C19Neighbor) :
    c19Character k (c19Reverse d) = star (c19Character k d) := by
  unfold c19Character
  rw [phase_reverse]
  rw [show I * ((-c19PhaseAngle k d : ℝ) : ℂ) =
      star (I * (c19PhaseAngle k d : ℂ)) by simp]
  exact Complex.exp_conj _

theorem character_normSq_one (k : LatticeMomentum) (d : C19Neighbor) :
    Complex.normSq (c19Character k d) = 1 := by
  rw [Complex.normSq_eq_norm_sq]
  unfold c19Character
  rw [Complex.norm_exp]
  simp

theorem normSq_unit_difference (z : ℂ) (hz : Complex.normSq z = 1) :
    ((Complex.normSq (1 - z) : ℝ) : ℂ) =
      (1 - z) + (1 - star z) := by
  have hz' : z.re * z.re + z.im * z.im = 1 := by
    simpa [Complex.normSq] using hz
  apply Complex.ext
  · simp [Complex.normSq, Complex.mul_re]
    nlinarith
  · simp [Complex.normSq, Complex.mul_im]

/-- Reversal is an involutive equivalence of the weighted C19 bonds. -/
def reverseEquiv : C19Neighbor ≃ C19Neighbor where
  toFun := c19Reverse
  invFun := c19Reverse
  left_inv := c19_reverse_involutive
  right_inv := c19_reverse_involutive

theorem conjugate_difference_sum (k : LatticeMomentum) :
    ∑ d : C19Neighbor, (c19Weight d : ℂ) *
        (1 - star (c19Character k d)) =
      ∑ d : C19Neighbor, (c19Weight d : ℂ) *
        (1 - c19Character k d) := by
  apply Fintype.sum_equiv reverseEquiv
  intro d
  change (c19Weight d : ℂ) * (1 - star (c19Character k d)) =
    (c19Weight (c19Reverse d) : ℂ) *
      (1 - c19Character k (c19Reverse d))
  rw [c19_reverse_weight, character_reverse]

/-- The real bond norm is exactly twice the complex difference symbol. -/
theorem complex_difference_symbol (k : LatticeMomentum) :
    2 * ∑ d : C19Neighbor,
        (c19Weight d : ℂ) * (1 - c19Character k d) =
      (c19TransportSymbol k : ℂ) := by
  rw [show (c19TransportSymbol k : ℂ) =
      ∑ d : C19Neighbor, (c19Weight d : ℂ) *
        ((1 - c19Character k d) +
          (1 - star (c19Character k d))) by
    unfold c19TransportSymbol
    push_cast
    apply Finset.sum_congr rfl
    intro d _
    rw [normSq_unit_difference _ (character_normSq_one k d)]]
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib, conjugate_difference_sum]
  ring_nf

/-- The literal Core scalar C19 difference has the character as an eigenfield. -/
theorem native_character_eigenmode (k : LatticeMomentum)
    (site : InfiniteCubicSite) :
    2 * Stage1Native.scalarC19Laplacian
        Stage1Native.SharedAction.infiniteGeometry
        (cubicLatticeCharacter k) site =
      (c19TransportSymbol k : ℂ) * cubicLatticeCharacter k site := by
  change 2 * (∑ d : C19Neighbor, (c19Weight d : ℂ) *
    (cubicLatticeCharacter k site -
      cubicLatticeCharacter k (infiniteC19Neighbor site d))) = _
  simp_rw [cubic_character_neighbor]
  have hfactor :
      (∑ d : C19Neighbor, (c19Weight d : ℂ) *
        (cubicLatticeCharacter k site -
          cubicLatticeCharacter k site * c19Character k d)) =
      cubicLatticeCharacter k site *
        ∑ d : C19Neighbor, (c19Weight d : ℂ) *
          (1 - c19Character k d) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    ring
  rw [hfactor]
  calc
    2 * (cubicLatticeCharacter k site *
        ∑ d : C19Neighbor, (c19Weight d : ℂ) *
          (1 - c19Character k d)) =
      (2 * ∑ d : C19Neighbor, (c19Weight d : ℂ) *
          (1 - c19Character k d)) * cubicLatticeCharacter k site := by ring
    _ = (c19TransportSymbol k : ℂ) * cubicLatticeCharacter k site := by
      rw [complex_difference_symbol]

end
end WeylC19
