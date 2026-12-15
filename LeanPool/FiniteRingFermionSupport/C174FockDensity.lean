/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteRingFermionSupport.C174Fock
public import LeanPool.FiniteRingFermionSupport.C174Density
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic

/-!
# Modular relations in the full momentum Fock model

The transition matrix entries of an annihilator lower exactly one occupation
bit. Every other factor of the density product cancels in the ratio.
-/

open Matrix C174Fock C174Density
open scoped BigOperators

@[expose] public section

noncomputable section

namespace C174FockDensity

variable {N : ℕ}

/-- The actual product of the commuting mode factors in equation (9). -/
theorem density_eq_mode_product (f : Fin N → ℝ) :
    density f =
      (List.ofFn fun m : Fin N =>
        (1 - (f m : ℂ)) • (1 - occ m) + (f m : ℂ) • occ m).prod := by
  let g (m : Fin N) (q : Config N) : ℂ := bitWeight f m (q m)
  have hg (m : Fin N) : (1 - (f m : ℂ)) • (1 - occ m) + (f m : ℂ) • occ m =
      Matrix.diagonal (g m) := by
    classical
    ext1 p q
    by_cases h : p = q
    · subst p
      cases hb : q m <;> simp [occ, g, bitWeight, hb, Complex.ofReal_sub]
    · simp [occ, h]
  simp_rw [hg]
  calc
    density f = Matrix.diagonalRingHom (Config N) ℂ ((List.ofFn g).prod) := by
      change Matrix.diagonal (fun q => (weight f q : ℂ)) = Matrix.diagonal _
      congr 1
      funext q
      rw [Pi.list_prod_apply, List.map_ofFn, List.prod_ofFn]
      simp [g, weight, Complex.ofReal_prod]
    _ = _ := by
      rw [map_list_prod, List.map_ofFn]
      rfl

theorem density_ann_modular (f : Fin N → ℝ) (h1 : ∀ m, f m < 1) (m : Fin N) :
    ann m * density f = (odds f m : ℂ) • (density f * ann m) := by
  classical
  ext1 p q
  simp only [density, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply,
    smul_eq_mul, ann, ladder_apply]
  by_cases hflip : p = C174Fock.flip m q
  · subst p
    by_cases hb : q m = true
    · have hp : C174Fock.flip m q m = false := by simp [C174Fock.flip, hb]
      have h := weight_eq_odds_mul f h1 m q (C174Fock.flip m q) hb hp
        (fun k hk => by simp [C174Fock.flip, hk])
      rw [ite_eq_left rfl, ite_eq_left hb, h, Complex.ofReal_mul]
      ring
    · simp [hb]
  · simp [hflip]

theorem halfDensity_ann_modular (f : Fin N → ℝ) (h0 : ∀ m, 0 < f m)
    (h1 : ∀ m, f m < 1) (m : Fin N) :
    ann m * halfDensity f =
      (√(odds f m) : ℂ) • (halfDensity f * ann m) := by
  classical
  ext1 p q
  simp only [halfDensity, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply,
    smul_eq_mul, ann, ladder_apply]
  by_cases hflip : p = C174Fock.flip m q
  · subst p
    by_cases hb : q m = true
    · have hp : C174Fock.flip m q m = false := by simp [C174Fock.flip, hb]
      have h := weight_eq_odds_mul f h1 m q (C174Fock.flip m q) hb hp
        (fun k hk => by simp [C174Fock.flip, hk])
      rw [ite_eq_left rfl, ite_eq_left hb, h, Real.sqrt_mul (odds_pos f h0 h1 m).le,
        Complex.ofReal_mul]
      ring
    · simp [hb]
  · simp [hflip]

theorem density_commutes_occ (f : Fin N → ℝ) (m : Fin N) :
    density f * occ m = occ m * density f := by
  rw [density, occ, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext q
  exact mul_comm _ _

theorem density_ann_weighted_modular (f : Fin N → ℝ) (h1 : ∀ m, f m < 1)
    (m : Fin N) : (1 - (f m : ℂ)) • (ann m * density f) = (f m : ℂ) • (density f * ann m) := by
  rw [density_ann_modular f h1 m, smul_smul]
  congr 1
  rw [odds, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one,
    mul_div_cancel₀ _ (by exact_mod_cast (sub_pos.mpr (h1 m)).ne')]

theorem density_cre_weighted_modular (f : Fin N → ℝ) (h1 : ∀ m, f m < 1)
    (m : Fin N) : (f m : ℂ) • ((ann m)ᴴ * density f) =
      (1 - (f m : ℂ)) • (density f * (ann m)ᴴ) := by
  have hReal : star (f m : ℂ) = (f m : ℂ) := Complex.conj_ofReal _
  have hRealSub : star (1 - (f m : ℂ)) = 1 - (f m : ℂ) := by
    rw [star_sub, star_one, hReal]
  have h := congrArg Matrix.conjTranspose (density_ann_weighted_modular f h1 m)
  simpa only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, density_star,
    hReal, hRealSub] using h.symm

theorem parity_commutes_density (f : Fin N → ℝ) :
    parity N * density f = density f * parity N :=
  (Matrix.commute_diagonal _ _).eq

theorem parity_commutes_occ (m : Fin N) :
    parity N * occ m = occ m * parity N :=
  (Matrix.commute_diagonal _ _).eq

end C174FockDensity

end

end
