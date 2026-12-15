/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187HermiteTensorModes
public import LeanPool.C187.C187SignedOccupationWavefunction

/-! The antisymmetrized native occupation sums satisfy the weak equation
against every vector in the exact zero-coupling form domain. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ContDiff InnerProductSpace

namespace C187.PassB

variable {N M : ℕ}

local notation "X" => Configuration N M
local notation "I" => (Fin (N + M) × Fin 2)
local notation "P" => SpeciesPermutations N M
local notation "e" => EuclideanSpace.basisFun I ℝ

private theorem fderiv_scaled_sum {F : P → X → ℝ} (hF : ∀ p, Differentiable ℝ (F p))
    (x v : X) :
    fderiv ℝ (fun y ↦ ∑ p, permutationSign p * F p y) x v =
      ∑ p, permutationSign p * fderiv ℝ (F p) x v := by
  rw [fderiv_fun_sum (fun p _ ↦ (hF p x).const_mul _), sum_apply]
  apply Finset.sum_congr rfl
  intro p _
  rw [fderiv_const_mul (hF p x), smul_apply, smul_eq_mul]

/-- The native finite signed sum has the printed labeled occupation energy.
This holds against every actual form-domain test and uses the exact physical form. -/
theorem signedHermiteOccupationSum_eigenform {frequencyX frequencyY : ℝ}
    (hx : 0 < frequencyX) (hy : 0 < frequencyY) (w : KatoPlane → ℝ)
    (a : Fin (N + M) → C187.Occupation.Orbital) :
    let f := fun axis n ↦ normalizedHermiteOrbital
      (hermiteAxisFrequency frequencyX frequencyY axis) n
    ∀ (hc : ∀ axis n, Continuous (f axis n)) (hf : ∀ axis n, MemLp (f axis n) 2 volume),
      let u := signedOccupationSum (N := N) (M := M) hc hf a
      u ∈ oscillatorFormDomain frequencyX frequencyY ∧
        ∀ v ∈ oscillatorFormDomain frequencyX frequencyY,
          physicalForm frequencyX frequencyY 0 w u v =
            labeledOccupationEnergy frequencyX frequencyY a * ⟪u, v⟫_ℝ := by
  intro f hc hf
  let U : X → ℝ := oscillatorWeight frequencyX frequencyY
  let E := labeledOccupationEnergy frequencyX frequencyY a
  let F (p : P) : X → ℝ := hermiteOccupationTensor frequencyX frequencyY (a ∘ particleRelabel p)
  let G : X → ℝ := signedOccupationWavefunction (N := N) (M := M) f a
  have hG : G = fun x ↦ ∑ p, permutationSign p * F p x := by
    funext x
    exact signedOccupationWavefunction_eq_sum f a x
  have hdata (p : P) := hermiteOccupationTensor_oscillator_data (N := N) (M := M) hx hy
    (a ∘ particleRelabel p)
  have hE (p : P) :
      (∑ i, C187.Occupation.orbitalEnergy frequencyX frequencyY ((a ∘ particleRelabel p) i)) =
          E := by
    exact labeledOccupationEnergy_relabel frequencyX frequencyY a p
  have hd (i : I) (p : P) : ContDiff ℝ ∞ (fun x ↦ fderiv ℝ (F p) x (e i)) :=
    ((hdata p).1.fderiv_right (by simp)).clm_apply contDiff_const
  have hGd (i : I) (x : X) :
      fderiv ℝ G x (e i) = ∑ p : P, permutationSign p * fderiv ℝ (F p) x (e i) := by
    rw [hG]
    exact fderiv_scaled_sum (fun p ↦ (hdata p).1.differentiable (by simp)) x (e i)
  have hGdd (i : I) (x : X) :
      fderiv ℝ (fun y ↦ fderiv ℝ G y (e i)) x (e i) =
        ∑ p : P, permutationSign p * fderiv ℝ (fun y ↦ fderiv ℝ (F p) y (e i)) x (e i) := by
    simp_rw [hGd]
    exact fderiv_scaled_sum (fun p ↦ (hd i p).differentiable (by simp)) x (e i)
  have hGdiff : ContDiff ℝ ∞ G := by
    rw [hG]
    exact ContDiff.sum fun p _ ↦ contDiff_const.mul (hdata p).1
  have hG₂ : MemLp G 2 volume := by
    rw [hG]
    exact memLp_finsetSum _ fun p _ ↦ (hdata p).2.1.const_mul _
  have hG₁ (i : I) : MemLp (fun x ↦ fderiv ℝ G x (e i)) 2 volume := by
    simp_rw [hGd]
    exact memLp_finsetSum _ fun p _ ↦ ((hdata p).2.2.1 i).const_mul _
  have hG₁₁ (i : I) : MemLp
      (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ G y (e i)) x (e i)) 2 volume := by
    simp_rw [hGdd]
    exact memLp_finsetSum _ fun p _ ↦ ((hdata p).2.2.2.1 i).const_mul _
  have hweight (p : P) : MemLp (fun x ↦ Real.sqrt |U x| * F p x) 2 volume :=
    (weightFinite_iff_memLp_sqrt_mul (continuous_oscillatorWeight
        frequencyX frequencyY).aemeasurable
      (hdata p).2.1.aestronglyMeasurable).mp (hdata p).2.2.2.2.1
  have hGweight : WeightFinite U G := by
    apply (weightFinite_iff_memLp_sqrt_mul
      (continuous_oscillatorWeight frequencyX frequencyY).aemeasurable hG₂.aestronglyMeasurable).mpr
    rw [hG]
    simp_rw [Finset.mul_sum]
    apply memLp_finsetSum
    intro p _
    convert (hweight p).const_mul (permutationSign p) using 1
    funext x
    ring
  have hStrong (x : X) :
      -(1 / 2 : ℝ) * (∑ i : I, fderiv ℝ (fun y ↦ fderiv ℝ G y (e i)) x (e i)) +
        U x * G x = E * G x := by
    rw [hG]
    have hDD (i : I) :
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ ∑ p, permutationSign p * F p z) y (e i)) x (e i) =
          ∑ p, permutationSign p * fderiv ℝ (fun y ↦ fderiv ℝ (F p) y (e i)) x (e i) := by
      rw [← hG]
      exact hGdd i x
    simp_rw [hDD]
    rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have hi := (hdata p).2.2.2.2.2 x
    rw [hE p] at hi
    linear_combination (permutationSign p) * hi
  have H := smooth_oscillator_eigenform w hGdiff hG₂ hG₁ hG₁₁ hGweight
    (separatelyAntisymmetric_signedOccupationWavefunction f a) hStrong
  have heq : hG₂.toLp G = signedOccupationSum (N := N) (M := M) hc hf a := by
    apply Lp.ext
    exact hG₂.coeFn_toLp.trans (signedOccupationSum_ae hc hf a).symm
  rw [heq] at H
  exact H


end C187.PassB
