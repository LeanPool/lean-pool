/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182FiniteTagModel
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Complex.Basic

/-! DRE16 DUALITY. For a bounded measurable synthesis amplitude on finite measure spaces,
the occupied-space and observed-space continuum correlation determinants have exactly the
same integrated coefficient at every order. This is a kernel-level TT* / T*T identity. -/

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate
namespace U22V

/-- Covariance on mode labels. -/
def modeGram {X Y : Type*} [MeasurableSpace Y] (ν : Measure Y) (T : X → Y → ℂ)
    (p q : X) : ℂ := ∫ y, conj (T p y) * T q y ∂ν

/-- Covariance on observation coordinates, including observed internal components. -/
def observationGram {X Y : Type*} [MeasurableSpace X] (μ : Measure X) (T : X → Y → ℂ)
    (a b : Y) : ℂ := ∫ x, T x a * conj (T x b) ∂μ


private def cycleFactor {X Y : Type*} (T : X → Y → ℂ) {n : ℕ} (π : Equiv.Perm (Fin n))
    (v : (Fin n → X) × (Fin n → Y)) : ℂ :=
  ∏ i, (conj (T (v.1 (π i)) (v.2 i)) * T (v.1 i) (v.2 i))

private theorem cycleFactor_integrable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (T : X → Y → ℂ) (hm : Measurable (Function.uncurry T))
    {C : ℝ} (hC : ∀ x y, ‖T x y‖ ≤ C) {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Integrable (cycleFactor T π)
      ((Measure.pi fun _ : Fin n => μ).prod (Measure.pi fun _ : Fin n => ν)) := by
  have hm' (i j : Fin n) : Measurable (fun v : (Fin n → X) × (Fin n → Y) => T (v.1 i) (v.2 j)) :=
    by
      let g (v : (Fin n → X) × (Fin n → Y)) := (v.1 i, v.2 j)
      have hg : Measurable g := ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply j).comp measurable_snd)
      exact hm.comp hg
  have meas : Measurable (cycleFactor T π) := by
    apply Finset.measurable_prod
    intro i _
    exact ((Complex.continuous_conj.measurable.comp (hm' (π i) i)).mul (hm' i i))
  apply Integrable.of_bound meas.aestronglyMeasurable ((C*C)^n)
  apply Filter.Eventually.of_forall
  intro v
  unfold cycleFactor
  rw [norm_prod]
  calc
    _ ≤ ∏ i : Fin n, C*C := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (by
      intro i _
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul (hC _ _) (hC _ _) (norm_nonneg _) ((norm_nonneg _).trans (hC (v.1 i) (v.2
          i))))
    _ = _ := by simp

private theorem cycle_integral_mode {X Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    [SigmaFinite ν] (T : X → Y → ℂ) {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n → X) :
    (∫ y : Fin n → Y, cycleFactor T π (x,y) ∂Measure.pi (fun _ => ν)) =
      ∏ i, modeGram ν T (x (π i)) (x i) := by
  exact integral_fintype_prod_eq_prod (fun i b => conj (T (x (π i)) b) * T (x i) b)

private theorem cycle_integral_observation {X Y : Type*} [MeasurableSpace X] (μ : Measure X)
    [SigmaFinite μ] (T : X → Y → ℂ) {n : ℕ} (π : Equiv.Perm (Fin n)) (y : Fin n → Y) :
    (∫ x : Fin n → X, cycleFactor T π (x,y) ∂Measure.pi (fun _ => μ)) =
      ∏ i, observationGram μ T (y (π i)) (y i) := by
  calc
    _ = ∫ x : Fin n → X, ∏ i, T (x i) (y i) * conj (T (x i) (y (π.symm i)))
          ∂Measure.pi (fun _ => μ) := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro x
      simp only [cycleFactor, Finset.prod_mul_distrib]
      rw [mul_comm]
      congr 1
      simpa using Equiv.prod_comp π (fun j => conj (T (x j) (y (π.symm j))))
    _ = ∏ i, observationGram μ T (y i) (y (π.symm i)) :=
      integral_fintype_prod_eq_prod (fun i a => T a (y i) * conj (T a (y (π.symm i))))
    _ = _ := by
      simpa using (Equiv.prod_comp π (fun i => observationGram μ T (y i) (y (π.symm i)))).symm

/-- The complex determinant integrals agree before taking real parts or dividing by n!.
Fubini is applied only to terms proved integrable from the finite windows and bounded
amplitude. Both integrated determinants themselves are also integrable. -/
theorem integrated_sampleDet_duality {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (T : X → Y → ℂ) (hm : Measurable (Function.uncurry T))
    {C : ℝ} (hC : ∀ x y, ‖T x y‖ ≤ C) (n : ℕ) :
    Integrable (sampleDet (modeGram ν T) (n := n)) (Measure.pi fun _ => μ) ∧
    Integrable (sampleDet (observationGram μ T) (n := n)) (Measure.pi fun _ => ν) ∧
    (∫ x, sampleDet (modeGram ν T) (n := n) x ∂Measure.pi (fun _ => μ)) =
      ∫ y, sampleDet (observationGram μ T) (n := n) y ∂Measure.pi (fun _ => ν) := by
  let μn := Measure.pi fun _ : Fin n => μ
  let νn := Measure.pi fun _ : Fin n => ν
  let sgn := fun π : Equiv.Perm (Fin n) => ((Equiv.Perm.sign π : ℤ) : ℂ)
  let L := fun (π : Equiv.Perm (Fin n)) (x : Fin n → X) => ∏ i, modeGram ν T (x (π i)) (x i)
  let H := fun (π : Equiv.Perm (Fin n)) (y : Fin n → Y) => ∏ i, observationGram μ T (y (π i)) (y i)
  have base (π : Equiv.Perm (Fin n)) : Integrable (cycleFactor T π) (μn.prod νn) :=
    cycleFactor_integrable μ ν T hm hC π
  have left (π : Equiv.Perm (Fin n)) : Integrable (L π) μn :=
    (base π).integral_prod_left.congr (Filter.Eventually.of_forall (cycle_integral_mode ν T π))
  have right (π : Equiv.Perm (Fin n)) : Integrable (H π) νn :=
    (base π).integral_prod_right.congr (Filter.Eventually.of_forall (cycle_integral_observation μ
        T π))
  have same (π : Equiv.Perm (Fin n)) : ∫ x, L π x ∂μn = ∫ y, H π y ∂νn := by
    calc
      _ = ∫ x, ∫ y, cycleFactor T π (x,y) ∂νn ∂μn := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => (cycle_integral_mode ν T π x).symm
      _ = ∫ p, cycleFactor T π p ∂μn.prod νn := (integral_prod _ (base π)).symm
      _ = ∫ y, ∫ x, cycleFactor T π (x,y) ∂μn ∂νn := integral_prod_symm _ (base π)
      _ = _ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (cycle_integral_observation μ T π)
  have expandL : sampleDet (modeGram ν T) (n := n) = fun x => ∑ π, sgn π * L π x := by
    funext x
    exact Matrix.det_apply' _
  have expandH : sampleDet (observationGram μ T) (n := n) = fun y => ∑ π, sgn π * H π y := by
    funext y
    exact Matrix.det_apply' _
  rw [expandL, expandH]
  refine ⟨integrable_finsetSum _ fun π _ => (left π).const_mul _,
    integrable_finsetSum _ fun π _ => (right π).const_mul _, ?_⟩
  rw [integral_finsetSum _ fun π _ => (left π).const_mul _,
      integral_finsetSum _ fun π _ => (right π).const_mul _]
  simp only [integral_const_mul, ← same]

end U22V
