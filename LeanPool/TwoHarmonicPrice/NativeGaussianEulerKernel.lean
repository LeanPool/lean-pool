/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeGaussianEulerMobilityEntropy
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Topology.Instances.Matrix

/-! # The native one-step Gaussian Euler Markov kernel -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory NNReal ENNReal BigOperators

namespace C201.AppendixB.Path

/-- Gives real matrices the product measurable structure on their entries. -/
local instance gaussianMatrixMeasurable (a b : Type*) : MeasurableSpace (Matrix a b ℝ) :=
  inferInstanceAs (MeasurableSpace (a → b → ℝ))

local instance (a b : Type*) [Finite a] [Finite b] : BorelSpace (Matrix a b ℝ) :=
  inferInstanceAs (BorelSpace (a → b → ℝ))

/-- The original signed Euler step is jointly measurable in the state and
its independent Gaussian driver increment. -/
theorem measurable_nativeSignedLiftEulerStep_state_driver {d I : Type*} [Fintype I]
    (sign : NativeCurrentSign) (β v : (d → ℝ) → d → ℝ) (σ : (d → ℝ) → Matrix d I ℝ)
    (hβ : Measurable β) (hv : Measurable v) (hσ : ∀ i j, Measurable (fun x ↦ σ x i j))
    (h : ℝ≥0) :
    Measurable (fun p : (d → ℝ) × (I → ℝ) ↦ nativeSignedLiftEulerStep sign β v σ p.1 h p.2) := by
  apply Measurable.of_eval
  intro i
  unfold nativeSignedLiftEulerStep
  have hfst : Measurable (Prod.fst : (d → ℝ) × (I → ℝ) → (d → ℝ)) := measurable_fst
  have hsnd : Measurable (Prod.snd : (d → ℝ) × (I → ℝ) → (I → ℝ)) := measurable_snd
  have hx := (measurable_pi_apply i).comp hfst
  have hb := (measurable_pi_apply i).comp (hβ.comp hfst)
  have hc := (measurable_pi_apply i).comp (hv.comp hfst)
  have hs (j : I) := (hσ i j).comp hfst
  have hz (j : I) := (measurable_pi_apply j).comp hsnd
  exact
    (hx.add (measurable_const.mul (hb.add (measurable_const.mul hc)))).add
      (measurable_const.mul (Finset.measurable_fun_sum _ fun j _ ↦ (hs j).mul (hz j)))

/-- Attach one centered Gaussian driver of variance h in each native driver
coordinate, then take the literal signed Euler step on the real lift. -/
noncomputable def nativeGaussianEulerKernel {d I : Type*} [Fintype I]
    (sign : NativeCurrentSign) (β v : (d → ℝ) → d → ℝ) (σ : (d → ℝ) → Matrix d I ℝ)
    (h : ℝ≥0) : Kernel (d → ℝ) (d → ℝ) :=
  (Kernel.id ×ₖ Kernel.const (d → ℝ) (Measure.pi fun _ : I ↦ gaussianReal 0 h)).map
    (fun p ↦ nativeSignedLiftEulerStep sign β v σ p.1 h p.2)

/-- The measurable coefficients make the actual Gaussian Euler kernel a
Markov kernel. -/
theorem nativeGaussianEulerKernel_isMarkov {d I : Type*} [Fintype I]
    (sign : NativeCurrentSign) (β v : (d → ℝ) → d → ℝ) (σ : (d → ℝ) → Matrix d I ℝ) (h : ℝ≥0)
    (hβ : Measurable β) (hv : Measurable v) (hσ : ∀ i j, Measurable (fun x ↦ σ x i j)) :
    IsMarkovKernel (nativeGaussianEulerKernel sign β v σ h) := by
  unfold nativeGaussianEulerKernel
  exact
    Kernel.IsMarkovKernel.map _
      (measurable_nativeSignedLiftEulerStep_state_driver sign β v σ hβ hv hσ h)

/-- Evaluation of the native kernel is exactly the previously checked actual
Gaussian Euler pushforward from the fixed state x. -/
theorem nativeGaussianEulerKernel_apply {d I : Type*} [Fintype I] (sign : NativeCurrentSign)
    (β v : (d → ℝ) → d → ℝ) (σ : (d → ℝ) → Matrix d I ℝ) (h : ℝ≥0) (hβ : Measurable β)
    (hv : Measurable v) (hσ : ∀ i j, Measurable (fun x ↦ σ x i j)) (x : d → ℝ) :
    nativeGaussianEulerKernel sign β v σ h x = nativeGaussianEulerStepLaw sign β v σ x h := by
  have hF := measurable_nativeSignedLiftEulerStep_state_driver sign β v σ hβ hv hσ h
  unfold nativeGaussianEulerKernel nativeGaussianEulerStepLaw
  have hPair : Measurable (Prod.mk x : (I → ℝ) → (d → ℝ) × (I → ℝ)) :=
    measurable_const.prodMk measurable_id
  rw [Kernel.map_apply _ hF, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
    Measure.dirac_prod, Measure.map_map hF hPair]
  rfl

/-- The physical one-step energy charge from the actual local mobility. -/
noncomputable def nativeGaussianEulerEnergyCharge {d I : Type*} [Fintype d] [DecidableEq d]
    [Fintype I] (v : (d → ℝ) → d → ℝ) (σ : (d → ℝ) → Matrix d I ℝ) (h : ℝ≥0) (x : d → ℝ) :
    ℝ≥0∞ :=
  ENNReal.ofReal ((h : ℝ) * dotProduct (v x) (((σ x * (σ x).transpose)⁻¹).mulVec (v x)))

/-- The actual inverse-mobility energy charge is measurable. The real
matrix inverse uses the total determinant inverse in its adjugate formula. -/
theorem measurable_nativeGaussianEulerEnergyCharge {d I : Type*} [Fintype d] [DecidableEq d]
    [Fintype I] (v : (d → ℝ) → d → ℝ) (σ : (d → ℝ) → Matrix d I ℝ) (h : ℝ≥0)
    (hv : Measurable v) (hσ : ∀ i j, Measurable (fun x ↦ σ x i j)) :
    Measurable (nativeGaussianEulerEnergyCharge v σ h) := by
  let M (x : d → ℝ) : Matrix d d ℝ := σ x * (σ x).transpose
  have hM : Measurable M := by
    refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
    simp only [M, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.measurable_fun_sum _ fun k _ ↦ (hσ i k).mul (hσ j k)
  have hDet : Measurable (fun x ↦ (M x).det) := (continuous_id.matrix_det.measurable).comp hM
  have hAdj : Measurable (fun x ↦ (M x).adjugate) :=
    (continuous_id.matrix_adjugate.measurable).comp hM
  have hInv : Measurable (fun x ↦ (M x)⁻¹) := by
    simp_rw [Matrix.inv_def, Ring.inverse_eq_inv]
    exact hDet.inv.smul hAdj
  have hInvv (i : d) : Measurable (fun x ↦ ((M x)⁻¹).mulVec (v x) i) := by
    unfold Matrix.mulVec dotProduct
    exact
      Finset.measurable_fun_sum _ fun j _ ↦
        ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hInv)).mul
          ((measurable_pi_apply j).comp hv)
  change
    Measurable (fun x ↦ ENNReal.ofReal ((h : ℝ) * dotProduct (v x) (((M x)⁻¹).mulVec (v x))))
  unfold dotProduct
  exact
    (measurable_const.mul
        (Finset.measurable_fun_sum _ fun i _ ↦
          ((measurable_pi_apply i).comp hv).mul (hInvv i))).ennreal_ofReal

/-- Native one-step kernel KL with its literal physical energy charge. -/
theorem nativeGaussianEulerKernel_klDiv_le_energyCharge {d I : Type*} [Fintype d]
    [DecidableEq d] [Fintype I] (β v : (d → ℝ) → d → ℝ) (σ : (d → ℝ) → Matrix d I ℝ) (h : ℝ≥0)
    (hβ : Measurable β) (hv : Measurable v) (hσ : ∀ i j, Measurable (fun x ↦ σ x i j))
    (hh : 0 < h) (x : d → ℝ) (hM : (σ x * (σ x).transpose).PosDef) :
    InformationTheory.klDiv (nativeGaussianEulerKernel .forward β v σ h x)
        (nativeGaussianEulerKernel .reversed β v σ h x) ≤
      nativeGaussianEulerEnergyCharge v σ h x := by
  rw [nativeGaussianEulerKernel_apply .forward β v σ h hβ hv hσ,
    nativeGaussianEulerKernel_apply .reversed β v σ h hβ hv hσ]
  exact nativeGaussianEulerStepLaw_klDiv_le_mobilityEnergy β v σ x h hh hM

end C201.AppendixB.Path
