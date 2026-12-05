/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187LongitudinalWedges
public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! The zero-coupling and additive nodal counts for the two populations. -/

@[expose] public section

open Set
open scoped Nat

namespace C187.PassB

variable {N M : ℕ}

/-- Multiplying the two species' Vandermondes by a positive function gives exactly
the common-axis ordering walls, independently of all other coordinates. -/
theorem vandermondeFactor_nonzero_iff {A : Configuration N M → ℝ} (hA : ∀ x, 0 < A x)
    (x : Configuration N M) :
    A x * ((Matrix.vandermonde (longitudinalFirst x)).det *
      (Matrix.vandermonde (longitudinalSecond x)).det) ≠ 0 ↔ OffLongitudinalWalls x := by
  simp [OffLongitudinalWalls, (hA x).ne',
    Matrix.det_vandermonde_ne_zero_iff]

/-- The positive constant `C_n` defined by the printed formula for its square. -/
noncomputable def oscillatorSlaterConstant (ω : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt ((ω / Real.pi) ^ ((n : ℝ) / 2) *
    (2 * ω) ^ ((n : ℝ) * ((n : ℝ) - 1) / 2) /
    ((n ! : ℝ) * ∏ j : Fin n, ((j : ℕ)! : ℝ)))

/-- The normalized transverse oscillator ground orbital at frequency `ω`. -/
noncomputable def transverseOscillatorOrbital (ω y : ℝ) : ℝ :=
  (ω / Real.pi) ^ (1 / 4 : ℝ) * Real.exp (-ω * y ^ 2 / 2)

private theorem oscillatorSlaterConstant_pos {ω : ℝ} (hω : 0 < ω) (n : ℕ) :
    0 < oscillatorSlaterConstant ω n := by
  apply Real.sqrt_pos.2
  exact div_pos (mul_pos (Real.rpow_pos_of_pos (div_pos hω Real.pi_pos) _)
    (Real.rpow_pos_of_pos (mul_pos (by norm_num) hω) _))
    (mul_pos (Nat.cast_pos.2 (Nat.factorial_pos n))
      (Finset.prod_pos fun j _ ↦ Nat.cast_pos.2 (Nat.factorial_pos j)))

private theorem transverseOscillatorOrbital_pos {ω : ℝ} (hω : 0 < ω) (y : ℝ) :
    0 < transverseOscillatorOrbital ω y :=
  mul_pos (Real.rpow_pos_of_pos (div_pos hω Real.pi_pos) _) (Real.exp_pos _)

/-- The single-species Slater product in the manuscript at zero coupling. -/
noncomputable def oscillatorSlater {n : ℕ} (ωx ωy : ℝ) (x y : Fin n → ℝ) : ℝ :=
  oscillatorSlaterConstant ωx n * Real.exp (-ωx * (∑ i, (x i) ^ 2) / 2) *
    (Matrix.vandermonde x).det * ∏ i, transverseOscillatorOrbital ωy (y i)

/-- The exact pointwise function in the printed formula for the zero-coupling state. -/
noncomputable def zeroCouplingWavefunction (ωx ωy : ℝ) (x : Configuration N M) : ℝ :=
  oscillatorSlater ωx ωy (longitudinalFirst x) (fun i ↦ trapAxis 1 x (Fin.castAdd M i)) *
  oscillatorSlater ωx ωy (longitudinalSecond x) (fun i ↦ trapAxis 1 x (Fin.natAdd N i))

theorem oscillatorSlater_vandermonde {n : ℕ} (ωx ωy : ℝ) (x y : Fin n → ℝ) :
    oscillatorSlater ωx ωy x y =
      oscillatorSlaterConstant ωx n * Real.exp (-ωx * (∑ i, (x i) ^ 2) / 2) *
      (∏ i, ∏ j ∈ Finset.Ioi i, (x j - x i)) * ∏ i, transverseOscillatorOrbital ωy (y i) := by
  simp only [oscillatorSlater, Matrix.det_vandermonde]

private theorem oscillatorSlater_nonzero_iff {n : ℕ} {ωx ωy : ℝ} (hx : 0 < ωx) (hy : 0 < ωy)
    (x y : Fin n → ℝ) : oscillatorSlater ωx ωy x y ≠ 0 ↔ Function.Injective x := by
  have htrans : 0 < ∏ i, transverseOscillatorOrbital ωy (y i) :=
    Finset.prod_pos fun i _ ↦ transverseOscillatorOrbital_pos hy (y i)
  simp [oscillatorSlater, (oscillatorSlaterConstant_pos hx n).ne',
    Real.exp_ne_zero, Matrix.det_vandermonde_ne_zero_iff, htrans.ne']

theorem zeroCouplingWavefunction_nonzero_iff {ωx ωy : ℝ} (hx : 0 < ωx) (hy : 0 < ωy)
    (x : Configuration N M) : zeroCouplingWavefunction ωx ωy x ≠ 0 ↔ OffLongitudinalWalls x := by
  simp only [zeroCouplingWavefunction, mul_ne_zero_iff, oscillatorSlater_nonzero_iff hx hy,
    OffLongitudinalWalls]

/-- At zero coupling, the explicit wavefunction of the manuscript has exactly `N! M!`
connected nodal domains in the full labeled configuration space. -/
theorem zeroCouplingWavefunction_nodalCount {ωx ωy : ℝ} (hx : 0 < ωx) (hy : 0 < ωy) :
    Nat.card (NodalDomains (zeroCouplingWavefunction (N := N) (M := M) ωx ωy)) = N ! * M ! :=
  natCard_nodalDomains_of_longitudinalWalls (zeroCouplingWavefunction_nonzero_iff hx hy)

private theorem symm_particleRelabel_first (p : SpeciesPermutations N M) (i : Fin N) :
    (particleRelabel p).symm (Fin.castAdd M i) = Fin.castAdd M (p.1.symm i) := by
  apply (particleRelabel p).injective
  simp [particleRelabel, Equiv.Perm.sumCongrHom_apply]

private theorem symm_particleRelabel_second (p : SpeciesPermutations N M) (i : Fin M) :
    (particleRelabel p).symm (Fin.natAdd N i) = Fin.natAdd N (p.2.symm i) := by
  apply (particleRelabel p).injective
  simp [particleRelabel, Equiv.Perm.sumCongrHom_apply]

private theorem oscillatorSlater_perm {n : ℕ} (ωx ωy : ℝ) (x y : Fin n → ℝ)
    (p : Equiv.Perm (Fin n)) :
    oscillatorSlater ωx ωy (x ∘ p) (y ∘ p) =
      ((Equiv.Perm.sign p : ℤ) : ℝ) * oscillatorSlater ωx ωy x y := by
  have hx : (∑ i, ((x ∘ p) i) ^ 2) = ∑ i, (x i) ^ 2 :=
    Fintype.sum_equiv p _ _ fun _ ↦ rfl
  have hy : (∏ i, transverseOscillatorOrbital ωy ((y ∘ p) i)) =
      ∏ i, transverseOscillatorOrbital ωy (y i) :=
    Fintype.prod_equiv p _ _ fun _ ↦ rfl
  have hd : Matrix.vandermonde (x ∘ p) = (Matrix.vandermonde x).submatrix p id := rfl
  unfold oscillatorSlater
  rw [hx, hy, hd, Matrix.det_permute]
  ring

/-- The explicit zero-coupling formula is separately antisymmetric under the physical
block relabelings. -/
theorem zeroCouplingWavefunction_separatelyAntisymmetric (ωx ωy : ℝ) :
    SeparatelyAntisymmetric (zeroCouplingWavefunction (N := N) (M := M) ωx ωy) := by
  intro p x
  have hfirst (a : Fin 2) :
      (fun i : Fin N ↦ trapAxis a (relabel p x) (Fin.castAdd M i)) =
        (fun i : Fin N ↦ trapAxis a x (Fin.castAdd M i)) ∘ p.1.symm := by
    funext i
    simp [trapAxis, symm_particleRelabel_first]
  have hsecond (a : Fin 2) :
      (fun i : Fin M ↦ trapAxis a (relabel p x) (Fin.natAdd N i)) =
        (fun i : Fin M ↦ trapAxis a x (Fin.natAdd N i)) ∘ p.2.symm := by
    funext i
    simp [trapAxis, symm_particleRelabel_second]
  unfold zeroCouplingWavefunction longitudinalFirst longitudinalSecond
  rw [hfirst 0, hfirst 1, hsecond 0, hsecond 1, oscillatorSlater_perm, oscillatorSlater_perm]
  simp only [permutationSign, Equiv.Perm.sign_symm, Units.val_mul, Int.cast_mul]
  ring

private theorem longitudinalFirst_relabel (p : SpeciesPermutations N M) (x : Configuration N M)
    (i : Fin N) :
    longitudinalFirst (relabel p x) i = longitudinalFirst x (p.1.symm i) := by
  simp [longitudinalFirst, trapAxis, symm_particleRelabel_first]

private theorem longitudinalSecond_relabel (p : SpeciesPermutations N M) (x : Configuration N
    M) (i : Fin M) :
    longitudinalSecond (relabel p x) i = longitudinalSecond x (p.2.symm i) := by
  simp [longitudinalSecond, trapAxis, symm_particleRelabel_second]

private theorem apply_swap_of_equal {n : ℕ} {a : Fin n → ℝ} {i j : Fin n} (h : a i = a j)
    (k : Fin n) : a (Equiv.swap i j k) = a k := by
  by_cases hi : k = i
  · subst k
    simpa only [Equiv.swap_apply_left] using h.symm
  by_cases hj : k = j
  · subst k
    simpa only [Equiv.swap_apply_right] using h
  rw [Equiv.swap_apply_of_ne_of_ne hi hj]

/-- A separately antisymmetric longitudinal extension vanishes on a coincidence wall,
even when the corresponding transverse coordinates differ. -/
theorem longitudinalFactor_eq_zero_on_walls {u : (Fin (N + M) → ℝ) → ℝ}
    (hu : SeparatelyAntisymmetric (fun x ↦ u (trapAxis 0 x))) {x : Configuration N M}
    (hx : ¬ OffLongitudinalWalls x) : u (trapAxis 0 x) = 0 := by
  classical
  have wall (p : SpeciesPermutations N M) (hp : permutationSign p = -1)
      (h₁ : ∀ i, longitudinalFirst (relabel p x) i = longitudinalFirst x i)
      (h₂ : ∀ i, longitudinalSecond (relabel p x) i = longitudinalSecond x i) :
      u (trapAxis 0 x) = 0 := by
    have heq : trapAxis 0 (relabel p x) = trapAxis 0 x := by
      funext i
      obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective i
      · exact h₁ j
      · exact h₂ j
    have h := hu p x
    change u (trapAxis 0 (relabel p x)) = permutationSign p * u (trapAxis 0 x) at h
    rw [heq, hp] at h
    linarith
  by_cases hfirst : Function.Injective (longitudinalFirst x)
  · have hsecond : ¬ Function.Injective (longitudinalSecond x) := fun h ↦ hx ⟨hfirst, h⟩
    simp only [Function.Injective, not_forall] at hsecond
    obtain ⟨i, j, heq, hne⟩ := hsecond
    apply wall (1, Equiv.swap i j) (by simp [permutationSign, Equiv.Perm.sign_swap hne])
    · simp [longitudinalFirst_relabel, Equiv.Perm.one_def]
    · simpa [longitudinalSecond_relabel] using apply_swap_of_equal heq
  · simp only [Function.Injective, not_forall] at hfirst
    obtain ⟨i, j, heq, hne⟩ := hfirst
    apply wall (Equiv.swap i j, 1) (by simp [permutationSign, Equiv.Perm.sign_swap hne])
    · simpa [longitudinalFirst_relabel] using apply_swap_of_equal heq
    · simp [longitudinalSecond_relabel, Equiv.Perm.one_def]

/-- For the separated additive state, positivity of the longitudinal restriction to the
reference wedge and its signed extension establish nonvanishing on every wedge.
Strict transverse positivity then preserves precisely those nodal walls. -/
theorem additiveProduct_nonzero_iff {u v : (Fin (N + M) → ℝ) → ℝ}
    (hu : SeparatelyAntisymmetric (fun x ↦ u (trapAxis 0 x)))
    (hground : ∀ x ∈ longitudinalWedge (1 : SpeciesPermutations N M), 0 < u (trapAxis 0 x))
    (htrans : ∀ y, 0 < v y) (x : Configuration N M) :
    u (trapAxis 0 x) * v (trapAxis 1 x) ≠ 0 ↔ OffLongitudinalWalls x := by
  constructor
  · intro hn
    by_contra hw
    exact hn (by rw [longitudinalFactor_eq_zero_on_walls hu hw, zero_mul])
  · intro hx
    obtain ⟨p, hp⟩ := exists_longitudinalWedge hx
    have hsorted : relabel p⁻¹ x ∈ longitudinalWedge (1 : SpeciesPermutations N M) := by
      constructor
      · intro i j hij
        simpa [Function.comp_apply, longitudinalFirst_relabel, Equiv.Perm.one_def,
          Equiv.Perm.inv_def] using hp.1 hij
      · intro i j hij
        simpa [Function.comp_apply, longitudinalSecond_relabel, Equiv.Perm.one_def,
          Equiv.Perm.inv_def] using hp.2 hij
    have hpos := hground _ hsorted
    have hsym := hu p⁻¹ x
    change u (trapAxis 0 (relabel p⁻¹ x)) = permutationSign p⁻¹ * u (trapAxis 0 x) at hsym
    rw [hsym] at hpos
    exact mul_ne_zero ((mul_ne_zero_iff.mp hpos.ne').2) (htrans _).ne'

/-- The nodal count of a separated additive ground-state product once the positive
longitudinal Dirichlet branch, its signed extension, and transverse positivity are supplied. -/
theorem additiveProduct_nodalCount {u v : (Fin (N + M) → ℝ) → ℝ}
    (hu : SeparatelyAntisymmetric (fun x ↦ u (trapAxis 0 x)))
    (hground : ∀ x ∈ longitudinalWedge (1 : SpeciesPermutations N M), 0 < u (trapAxis 0 x))
    (htrans : ∀ y, 0 < v y) :
    Nat.card (NodalDomains (fun x : Configuration N M ↦ u (trapAxis 0 x) * v (trapAxis 1 x))) =
      N ! * M ! :=
  natCard_nodalDomains_of_longitudinalWalls (additiveProduct_nonzero_iff hu hground htrans)

end C187.PassB

end
