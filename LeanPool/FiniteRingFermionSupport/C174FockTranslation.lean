/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteRingFermionSupport.C174FockRotation
public import LeanPool.FiniteRingFermionSupport.C174FourierSupport
public import LeanPool.FiniteRingFermionSupport.C174FourierBath

/-!
# Physical translation covariance on the finite Fock ring

The modal phase rotations become spatial shifts under the Fourier transform.
Conjugation sends each explicit gain or loss jump to the corresponding jump
anchored at the translated cyclic interval.
-/

open scoped BigOperators Matrix

@[expose] public section

namespace C174Fock

open C174Fourier

variable {N r : ℕ} [NeZero N]

/-- The Fock-space unitary that implements the cyclic shift by `t`. -/
noncomputable def translation (t : ZMod N) : Op N := phaseRotation (shiftPhase t)

theorem translation_unitary (t : ZMod N) :
    translation t * (translation t)ᴴ = 1 ∧ (translation t)ᴴ * translation t = 1 :=
  ⟨phaseRotation_mul_conjTranspose (shiftPhase t) (shiftPhase_mul_star t),
    phaseRotation_conjTranspose_mul (shiftPhase t) (shiftPhase_mul_star t)⟩

/-- Conjugation of an operator by the unitary cyclic translation. -/
noncomputable def translateOp (t : ZMod N) (X : Op N) : Op N :=
  translation t * X * (translation t)ᴴ

theorem translateOp_smul {R : Type*} [Monoid R] [DistribMulAction R ℂ]
    [SMulCommClass R ℂ ℂ] [IsScalarTower R ℂ ℂ] (t : ZMod N) (z : R) (X : Op N) :
    translateOp t (z • X) = z • translateOp t X := by
  simp only [translateOp, Matrix.mul_smul, Matrix.smul_mul]

theorem translateOp_sum {ι : Type*} [Fintype ι] (t : ZMod N) (F : ι → Op N) :
    translateOp t (∑ i, F i) = ∑ i, translateOp t (F i) := by
  simp only [translateOp, Matrix.mul_sum, Matrix.sum_mul]

private theorem translateOp_add (t : ZMod N) (X Y : Op N) :
    translateOp t (X + Y) = translateOp t X + translateOp t Y := by
  simp only [translateOp, mul_add, add_mul]

private theorem translateOp_sub (t : ZMod N) (X Y : Op N) :
    translateOp t (X - Y) = translateOp t X - translateOp t Y := by
  simp only [translateOp, mul_sub, sub_mul]

theorem translateOp_mul (t : ZMod N) (X Y : Op N) :
    translateOp t (X * Y) = translateOp t X * translateOp t Y := by
  simp only [translateOp, mul_assoc]
  rw [← mul_assoc (translation t)ᴴ (translation t) (Y * (translation t)ᴴ),
    (translation_unitary t).2, one_mul]

theorem translateOp_conjTranspose (t : ZMod N) (X : Op N) :
    translateOp t Xᴴ = (translateOp t X)ᴴ := by
  simp only [translateOp, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, mul_assoc]

theorem translateOp_ann (t : ZMod N) (m : Fin N) :
    translateOp t (ann m) = shiftPhase t m • ann m :=
  phaseRotation_ann_conjugate (shiftPhase t) (shiftPhase_mul_star t) m

theorem translateOp_cre (t : ZMod N) (m : Fin N) :
    translateOp t (cre m) = star (shiftPhase t m) • cre m :=
  phaseRotation_cre_conjugate (shiftPhase t) (shiftPhase_mul_star t) m

/-- Conjugating a Schrödinger dissipator conjugates its jump and its input. -/
theorem translateOp_schD (t : ZMod N) (V X : Op N) :
    translateOp t (schD V X) = schD (translateOp t V) (translateOp t X) := by
  simp only [schD, translateOp_sub, translateOp_add, translateOp_smul,
    translateOp_mul, translateOp_conjTranspose]

theorem translateOp_schD_ann (t : ZMod N) (m : Fin N) (X : Op N) :
    translateOp t (schD (ann m) X) = schD (ann m) (translateOp t X) := by
  rw [translateOp_schD, translateOp_ann, schD_smul, norm_shiftPhase, one_pow, one_smul]

theorem translateOp_schD_cre (t : ZMod N) (m : Fin N) (X : Op N) :
    translateOp t (schD (cre m) X) = schD (cre m) (translateOp t X) := by
  rw [translateOp_schD, translateOp_cre, schD_smul, norm_star, norm_shiftPhase, one_pow, one_smul]

theorem translateOp_siteAnn (t : ZMod N) (j : Fin N) :
    translateOp t (siteAnn ann j) = siteAnn ann (shift t j) := by
  rw [siteAnn_shift]
  simp only [siteAnn, translateOp_sum, translateOp_smul, translateOp_ann]

theorem translateOp_siteCre (t : ZMod N) (j : Fin N) :
    translateOp t (siteAnn ann j)ᴴ = (siteAnn ann (shift t j))ᴴ := by
  rw [translateOp_conjTranspose, translateOp_siteAnn]

theorem translateOp_lossRow (t : ZMod N) (w : Fin r → ℂ) (j : Fin N) :
    translateOp t (∑ s, w s • siteAnn ann (siteAt j s)) =
      ∑ s, w s • siteAnn ann (siteAt (shift t j) s) := by
  simp only [translateOp_sum, translateOp_smul, translateOp_siteAnn, shift_siteAt]

theorem translateOp_gainRow (t : ZMod N) (w : Fin r → ℂ) (j : Fin N) :
    translateOp t (∑ s, star (w s) • (siteAnn ann (siteAt j s))ᴴ) =
      ∑ s, star (w s) • (siteAnn ann (siteAt (shift t j) s))ᴴ := by
  simp only [translateOp_sum, translateOp_smul, translateOp_siteCre, shift_siteAt]

end C174Fock

end
