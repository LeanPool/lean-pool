/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanLorentzInvariance at commit
d57b98dc2b62998b4b7b140c95c5940babd85f2a.
The upstream MIT notice is included in LeanPool/C19FreeWaveLorentz.lean.
-/

module

public import LeanPool.C19FreeWaveLorentz.VacuumSpectrum
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-! # Completeness of the native torus characters -/

@[expose] public section

namespace LeanLorentz
noncomputable section
open LeanDirac BigOperators Module

/-- A quantized C19 Fourier mode viewed as an additive character on the periodic cube. -/
def nativeTorusCharacter (L : ℕ) [NeZero L] (k : PeriodicCubicMomentum L) :
    AddChar (PeriodicCubicSite L) ℂ where
  toFun := periodicQuantizedCharacter L k
  map_zero_eq_one' := by simp [periodicQuantizedCharacter]
  map_add_eq_mul' a b := by
    simp [periodicQuantizedCharacter, Pi.add_apply, mul_add, Finset.sum_add_distrib,
      AddChar.map_add_eq_mul]

private theorem native_torus_single_axis (L : ℕ) [NeZero L]
    (k : PeriodicCubicMomentum L) (j : Fin 3) :
    nativeTorusCharacter L k (fun i => if i = j then 1 else 0) = ZMod.stdAddChar (k j) := by
  change periodicQuantizedCharacter L k (fun i => if i = j then 1 else 0) = _
  simp [periodicQuantizedCharacter, mul_ite]

theorem native_torus_character_injective (L : ℕ) [NeZero L] :
    Function.Injective (nativeTorusCharacter L) := by
  intro k l h
  funext j
  have h' := DFunLike.congr_fun h (fun i : Fin 3 => if i = j then (1 : ZMod L) else 0)
  simp only [native_torus_single_axis] at h'
  exact (ZMod.injective_stdAddChar (N := L)) h'

/-- The spatial modes used in the spectrum cover an entire finite complex
site field. Each native field component may be expanded independently. -/
def nativeTorusBasis (L : ℕ) [NeZero L] :
    Basis (PeriodicCubicMomentum L) ℂ (PeriodicCubicSite L → ℂ) := by
  apply basisOfLinearIndependentOfCardEqFinrank
    ((AddChar.linearIndependent (PeriodicCubicSite L) ℂ).comp
      (nativeTorusCharacter L) (native_torus_character_injective L))
  rw [Module.finrank_fintype_fun_eq_card]

theorem native_torus_basis_character (L : ℕ) [NeZero L] (k : PeriodicCubicMomentum L) :
    nativeTorusBasis L k = periodicQuantizedCharacter L k := by
  change nativeTorusBasis L k = (nativeTorusCharacter L k : PeriodicCubicSite L → ℂ)
  unfold nativeTorusBasis
  rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  rfl

open scoped ComplexConjugate in
theorem native_torus_basis_orthogonal (L : ℕ) [NeZero L] (k l : PeriodicCubicMomentum L) :
    ⟪nativeTorusBasis L k, nativeTorusBasis L l⟫ₙ_[ℂ] = if k = l then 1 else 0 := by
  rw [native_torus_basis_character, native_torus_basis_character]
  change ⟪(nativeTorusCharacter L k : PeriodicCubicSite L → ℂ),
    (nativeTorusCharacter L l : PeriodicCubicSite L → ℂ)⟫ₙ_[ℂ] = _
  have h := AddChar.wInner_cWeight_eq_boole (nativeTorusCharacter L k) (nativeTorusCharacter L l)
  simpa only [(native_torus_character_injective L).eq_iff] using h

end
end LeanLorentz
