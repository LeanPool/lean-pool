/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FixedTargetFourierLimits.PMFFourierRecursion
public import Mathlib.Tactic

/-! Physical TimeK for the selected C153 scope. -/

@[expose] public section

noncomputable section

open C153.FiniteSampleCH C153.PhysicalEndpointLaw C153.PMFFourierRecursion

namespace C153.PhysicalTimeK

/-- The same finite marked physical model observed at integer time `k`; only
the clock rate changes. The preparation and jump support are unchanged. -/
def scaledModel {q R : ℕ} (m : Model q R) (k : ℕ) : Model q R where
  rates := fun a b r => (k : ℝ) * m.rates a b r
  rates_nonneg := by
    intro a b r
    exact mul_nonneg (Nat.cast_nonneg k) (m.rates_nonneg a b r)
  rates_support := by
    intro a b r hr
    simp [m.rates_support a b r hr]
  preparation := m.preparation
  preparation_nonneg := m.preparation_nonneg
  preparation_sum := m.preparation_sum

theorem scaledModel_exitRate {q R : ℕ} (m : Model q R) (k : ℕ)
    (b : Fin q) : (scaledModel m k).exitRate b = (k : ℝ) * m.exitRate b := by
  simp [Model.exitRate, scaledModel, Finset.mul_sum]

theorem scaledModel_tilted {q R : ℕ} (m : Model q R) (k : ℕ)
    (z : ℂ) : (scaledModel m k).tilted z = (k : ℂ) • m.tilted z := by
  ext a b
  simp only [Model.tilted, Matrix.smul_apply, smul_eq_mul]
  rw [scaledModel_exitRate]
  simp [scaledModel, mul_sub, Finset.mul_sum, mul_ite, mul_assoc]

theorem scaledModel_endpoint_one {q R : ℕ} (m : Model q R)
    (k : ℕ) (z : ℂ) : (scaledModel m k).endpoint z 1 = m.endpoint z k := by
  unfold Model.endpoint
  rw [scaledModel_tilted]
  simp only [one_smul]
  rw [← Nat.cast_smul_eq_nsmul ℂ k (m.tilted z)]
  rfl

/-- Genuine displacement PMF at integer physical time `k`, obtained by
uniformizing the identical marked model with rates multiplied by `k`. -/
def physicalTimeLaw {q R : ℕ} (m : Model q R) (k : ℕ) : PMF ℤ :=
  physicalDisplacementLaw (scaledModel m k)

/-- Its Fourier transform is the original model's actual time-`k` endpoint. -/
theorem physicalTimeLaw_fourier {q R : ℕ} (m : Model q R)
    (k : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    pmfFourier (physicalTimeLaw m k) z = m.endpoint z k := by
  rw [physicalTimeLaw, physical_endpoint_fourier (scaledModel m k) z hz]
  exact scaledModel_endpoint_one m k z


end C153.PhysicalTimeK
