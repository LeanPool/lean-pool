/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.NativeLorentzScalar
import Mathlib.Tactic.Ring

/-! Appendix E: Native Deck Action. -/

@[expose] public section
namespace C179Cover

open Matrix UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane
noncomputable section

theorem lorentzPair_left_separates {x y : CoverVector}
    (h : ∀ u : ℍ, lorentzPair (futurePort u) x = lorentzPair (futurePort u) y) :
    x = y := by
  let M : CoverMatrix := Matrix.of (fun i => ![x i - y i, 0, 0])
  have hm (v : ℍ) (i : Fin 3) :
      M.mulVec (futurePort v) i = (x i - y i) * futurePort v 0 := by
    simp [M, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  have hM : M = 0 := original_scalar_zero_forces_matrix_zero M (by
    intro u v
    calc
      coverScalar u v M =
          (lorentzPair (futurePort u) x - lorentzPair (futurePort u) y) * futurePort v 0 := by
            simp only [coverScalar, lorentzPair, hm]
            ring
      _ = 0 := by rw [h u, sub_self, zero_mul])
  funext i
  apply sub_eq_zero.mp
  exact congrArg (fun A : CoverMatrix => A i 0) hM

theorem matrix_ext_on_future_ports {X Y : CoverMatrix}
    (h : ∀ v : ℍ, X.mulVec (futurePort v) = Y.mulVec (futurePort v)) : X = Y := by
  apply sub_eq_zero.mp
  apply original_scalar_zero_forces_matrix_zero
  intro u v
  change lorentzPair (futurePort u) ((X - Y).mulVec (futurePort v)) = 0
  rw [Matrix.sub_mulVec, h v, sub_self]
  simp [lorentzPair]

theorem actual_deck_intertwines (p : PGL(2, ℝ)) (v : ℍ) :
    (actualDeckMatrix p).mulVec (futurePort v) = futurePort (p • v) := by
  apply lorentzPair_left_separates
  intro u
  rw [actual_port_pair_cosh]
  exact actual_deck_calibrated_scalar p u v

theorem actual_deck_one : actualDeckMatrix (1 : PGL(2, ℝ)) = 1 := by
  apply matrix_ext_on_future_ports
  intro v
  rw [actual_deck_intertwines, one_smul, Matrix.one_mulVec]

theorem actual_deck_mul (p q : PGL(2, ℝ)) :
    actualDeckMatrix (p * q) = actualDeckMatrix p * actualDeckMatrix q := by
  apply matrix_ext_on_future_ports
  intro v
  rw [actual_deck_intertwines, ← Matrix.mulVec_mulVec, actual_deck_intertwines,
    actual_deck_intertwines, mul_smul]

theorem actual_deck_eq_of_normalized (g : A62U5.Deck.RGL) (hg : |g.det.val| = 1) :
    actualDeckMatrix (ProjGenLinGroup.mk g) = normalizedLorentz g := by
  apply matrix_ext_on_future_ports
  intro v
  apply lorentzPair_left_separates
  intro u
  change coverScalar u v (actualDeckMatrix (ProjGenLinGroup.mk g)) =
    coverScalar u v (normalizedLorentz g)
  rw [actual_deck_calibrated_scalar, normalized_actual_scalar g hg, pglMk_smul]

/-- The multiplicative Lorentz matrix representation of the native projective group. -/
def actualDeckRepresentation : PGL(2, ℝ) →* CoverMatrix where
  toFun := actualDeckMatrix
  map_one' := actual_deck_one
  map_mul' := actual_deck_mul

theorem futurePort_injective : Function.Injective futurePort := by
  intro x y hxy
  have he : Real.cosh (dist x y) = Real.cosh (dist x x) := by
    rw [← actual_port_pair_cosh x y, ← actual_port_pair_cosh x x, ← hxy]
  have hd : dist x y = dist x x :=
    Real.cosh_strictMonoOn.injOn (Set.mem_Ici.mpr dist_nonneg)
      (Set.mem_Ici.mpr dist_nonneg) he
  exact dist_eq_zero.mp (hd.trans (dist_self x))

theorem actual_deck_matrix_injective (hFaithful : FaithfulSMul (PGL(2, ℝ)) ℍ) :
    Function.Injective actualDeckMatrix := by
  let _ : FaithfulSMul (PGL(2, ℝ)) ℍ := hFaithful
  intro p q hpq
  apply FaithfulSMul.eq_of_smul_eq_smul (α := ℍ)
  intro v
  apply futurePort_injective
  rw [← actual_deck_intertwines, ← actual_deck_intertwines, hpq]

end
end C179Cover
