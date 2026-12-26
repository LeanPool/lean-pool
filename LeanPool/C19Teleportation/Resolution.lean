/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Teleportation.Resource

/-! # Orthonormality, completeness and Parseval on the two spin indices -/

@[expose] public section

noncomputable section

namespace C19Teleportation

open LeanDirac (UniformCell2 CubicalCell8 LatticeMomentum)
open C19Bell
open C19Bell.OneWord (Coeff)
open Complex (I)
open scoped ComplexConjugate

/-- Complex coefficient of one array in another. -/
def overlap (A B : Coeff) : ℂ := ∑ i, ∑ j, conj (A i j) * B i j

/-- Analyze a pair against all four alternatives. -/
def analyze (z : ℂ) (T : Coeff) (a : Fin 4) : ℂ := overlap (bell z a) T

/-- Synthesize a pair from four complex components. -/
def synth (z : ℂ) (c : Fin 4 → ℂ) : Coeff :=
  fun i j => ∑ a, bell z a i j * c a

theorem coefficients (z : ℂ) (T : Coeff) :
    analyze z T 0 = conj z * (T 0 1 - T 1 0) ∧
    analyze z T 1 = -I * conj z * (T 0 1 + T 1 0) ∧
    analyze z T 2 = conj z * (T 0 0 + T 1 1) ∧
    analyze z T 3 = -I * conj z * (T 0 0 - T 1 1) := by
  obtain ⟨h, j, k, l⟩ := tables z
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [analyze, overlap, Fin.sum_univ_two, h, j, k, l, pair] <;> ring

theorem entries (z : ℂ) (c : Fin 4 → ℂ) :
    synth z c 0 0 = z * (c 2 + I * c 3) ∧
    synth z c 0 1 = z * (c 0 + I * c 1) ∧
    synth z c 1 0 = z * (-c 0 + I * c 1) ∧
    synth z c 1 1 = z * (c 2 - I * c 3) := by
  obtain ⟨h, j, k, l⟩ := tables z
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [synth, Fin.sum_univ_four, h, j, k, l, pair] <;> ring

/-- Keep the norm factor visible until the last step. -/
theorem synth_analyze (z : ℂ) (T : Coeff) :
    synth z (analyze z T) = (2 * (conj z * z)) • T := by
  obtain ⟨a, b, c, d⟩ := entries z (analyze z T)
  obtain ⟨e, f, g, h⟩ := coefficients z T
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [a, b, c, d, e, f, g, h] <;> ring_nf <;> norm_num [Complex.I_sq] <;> ring

theorem analyze_synth (z : ℂ) (u : Fin 4 → ℂ) :
    analyze z (synth z u) = (2 * (conj z * z)) • u := by
  obtain ⟨a, b, c, d⟩ := coefficients z (synth z u)
  obtain ⟨e, f, g, h⟩ := entries z u
  funext i
  fin_cases i <;> simp [a, b, c, d, e, f, g, h] <;>
    ring_nf <;> simp [Complex.I_sq]

theorem completeness {z : ℂ} (hz : balanced z) (T : Coeff) :
    synth z (analyze z T) = T := by
  rw [synth_analyze, hz]
  norm_num

theorem uniqueness {z : ℂ} (hz : balanced z) (u : Fin 4 → ℂ) :
    analyze z (synth z u) = u := by
  rw [analyze_synth, hz]
  norm_num

theorem orthonormal {z : ℂ} (hz : balanced z) (a b : Fin 4) :
    overlap (bell z a) (bell z b) = if a = b then 1 else 0 := by
  let u : Fin 4 → ℂ := fun i => if i = b then 1 else 0
  have e : synth z u = bell z b := by
    funext i j
    simp [synth, u]
  have h := congrFun (uniqueness hz u) a
  rw [e] at h
  exact h

theorem distinct {z : ℂ} (hz : balanced z) : Function.Injective (bell z) := by
  intro a b e
  by_contra h
  have g := orthonormal hz a b
  rw [e, orthonormal hz b b] at g
  simp [h] at g

theorem linear_independence {z : ℂ} (hz : balanced z) (u v : Fin 4 → ℂ) :
    synth z u = synth z v ↔ u = v := by
  constructor
  · intro e
    exact (uniqueness hz u).symm.trans ((congrArg (analyze z) e).trans (uniqueness hz v))
  · exact congrArg (synth z)

theorem adjoint (z : ℂ) (T : Coeff) (u : Fin 4 → ℂ) :
    overlap T (synth z u) = ∑ a, conj (analyze z T a) * u a := by
  simp only [overlap, synth, analyze, Finset.mul_sum, map_sum, map_mul,
    starRingEnd_self_apply, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun a i =>
    ∑ j, bell z a i j * (conj (T i j) * u a))]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem parseval {z : ℂ} (hz : balanced z) (T U : Coeff) :
    (∑ a, conj (analyze z T a) * analyze z U a) = overlap T U := by
  rw [← adjoint, completeness hz]

theorem energy {z : ℂ} (hz : balanced z) (T : Coeff) :
    (∑ a, Complex.normSq (analyze z T a)) = ∑ i, ∑ j, Complex.normSq (T i j) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self]
  exact parseval hz T T

end C19Teleportation
