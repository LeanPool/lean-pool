/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113ResetMixing

/-! Strict positivity improvement of the actual source reset-added channel.
Finite-dimensional primitive behavior follows at every positive time, for a
positive reset rate; no diamond or spatial theorem is inferred. -/

@[expose] public section

noncomputable section
open Matrix
open scoped C113 ComplexOrder MatrixOrder Matrix.Norms.Elementwise
namespace C113
variable {n k : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype k]

theorem gibbs_reset_evolution_posDef (β : ℝ) (E d : n → ℝ)
    (L : k → Matrix n n ℂ)
    (hL : ∀ j, modularDiagonal (gibbsMass β E) * (L j)ᴴ =
      L j * modularDiagonal (gibbsMass β E)) {t a : ℝ} (ht : 0 < t) (ha : 0 < a)
    {X : Matrix n n ℂ} (hX : X.PosSemidef) (hne : X ≠ 0) :
    ((NormedSpace.exp ((t : ℂ) • gibbsResetGenerator β E d L a) :
      Matrix n n ℂ →L[ℂ] Matrix n n ℂ) X).PosDef := by
  have hbase : ((NormedSpace.exp ((t : ℂ) • gibbsResetBase β E d L a) :
      Matrix n n ℂ →L[ℂ] Matrix n n ℂ) X).PosSemidef := by
    rw [gibbsResetBase_actual_gksl β E d L ha.le]
    exact SchattenOne.gksl_posSemidef
      ((thermalCompletion_hermitian _ (jumpIntensity_hermitian L)).smul
        (by change star (a : ℂ) = (a : ℂ); exact Complex.conj_ofReal a)) _ ht.le hX
  have htrn : Matrix.trace X ≠ 0 := hX.trace_eq_zero_iff.not.mpr hne
  have htr : 0 < Matrix.trace X := lt_of_le_of_ne hX.trace_nonneg (Ne.symm htrn)
  have hp : (Matrix.trace X • diagonalGibbs β E).PosDef :=
    (diagonalGibbs_posDef β E).smul htr
  have he : 0 ≤ (Real.exp (-a*t) : ℂ) := by exact_mod_cast (Real.exp_pos (-a*t)).le
  have he1 : 0 < 1 - (Real.exp (-a*t) : ℂ) := by
    have h : Real.exp (-a*t) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos ha ht])
    exact_mod_cast sub_pos.mpr h
  rw [gibbs_reset_semigroup_action β E d L hL t a]
  exact Matrix.PosDef.posSemidef_add (hbase.smul he) (hp.smul he1)

end C113
