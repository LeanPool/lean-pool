/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.PhysicalBrownianCovarianceCore
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Exact tested covariance of one native frozen Brownian row
The volatility matrix is frozen in time at the physical left node; its
coefficients can still be random and adapted. No independence from a
separately fitted projected process is used. -/
@[expose] public section

noncomputable section

open Finset Filter MeasureTheory
open scoped MeasureTheory

namespace C201.AppendixB.Path

/-- The recursive coordinate total is the standard finite sum over its index range. -/
theorem coordinateTotal_eq_range_sum (m : ℕ) (f : ℕ → ℝ) :
    coordinateTotal m f = ∑ k ∈ range m, f k := by
  induction m with
  | zero => simp [coordinateTotal]
  | succ n ih => rw [coordinateTotal, sum_range_succ, ih]

/-- One physical coordinate of the Brownian step with the left-node matrix.
The coordinate index is never identified with the Brownian driver index. -/
def frozenNativeNoise {Ω : Type*} (m : ℕ) (σ : Ω → ℕ → ℕ → ℝ) (dW : ℕ → Ω → ℝ) (i : ℕ)
    (ω : Ω) : ℝ :=
  ∑ k ∈ range m, σ ω i k * dW k ω

/-- Tested (e.g. restricted to a past event) second moments of the exact
Brownian increments transfer to the full row covariance. The coefficients
σ_i,k σ_j,l stay inside the tested expectation of each driver pair. -/
theorem frozen_native_noise_covariance {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (m i j : ℕ) (σ : Ω → ℕ → ℕ → ℝ) (dW : ℕ → Ω → ℝ) (h : ℝ)
    (coeffInt : ∀ k < m, Integrable (fun ω => σ ω i k * σ ω j k) P)
    (termInt :
      ∀ k < m, ∀ l < m, Integrable (fun ω => (σ ω i k * σ ω j l) * (dW k ω * dW l ω)) P)
    (pair :
      ∀ k < m,
        ∀ l < m,
          (∫ ω, (σ ω i k * σ ω j l) * (dW k ω * dW l ω) ∂P) =
            if k = l then h * (∫ ω, σ ω i k * σ ω j l ∂P) else 0) :
    (∫ ω, frozenNativeNoise m σ dW i ω * frozenNativeNoise m σ dW j ω ∂P) =
      h * (∫ ω, nativeNoiseCovariance m (σ ω) i j ∂P) := by
  let u (k l : ℕ) (ω : Ω) := (σ ω i k * σ ω j l) * (dW k ω * dW l ω)
  have hsum (k : ℕ) (hk : k ∈ range m) : Integrable (fun ω => ∑ l ∈ range m, u k l ω) P :=
    integrable_finsetSum _ (fun l hl => termInt k (mem_range.mp hk) l (mem_range.mp hl))
  calc
    _ = ∫ ω, ∑ k ∈ range m, ∑ l ∈ range m, u k l ω ∂P := by
      apply integral_congr_ae
      refine Eventually.of_forall fun ω => ?_
      dsimp only [frozenNativeNoise]
      rw [sum_mul]
      apply sum_congr rfl
      intro k _
      rw [mul_sum]
      apply sum_congr rfl
      intro l _
      dsimp only [u]
      ring
    _ = ∑ k ∈ range m, ∑ l ∈ range m, ∫ ω, u k l ω ∂P := by
      rw [integral_finsetSum _ hsum]
      apply sum_congr rfl
      intro k hk
      exact integral_finsetSum _ (fun l hl => termInt k (mem_range.mp hk) l (mem_range.mp hl))
    _ = h * ∑ k ∈ range m, ∫ ω, σ ω i k * σ ω j k ∂P := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k hk
      rw [sum_eq_single k]
      · simpa [u] using pair k (mem_range.mp hk) k (mem_range.mp hk)
      · intro l hl hkl
        simp only [u, pair k (mem_range.mp hk) l (mem_range.mp hl), ite_eq_right hkl.symm]
      · intro hnot
        exact (hnot hk).elim
    _ = _ := by
      rw [← integral_finsetSum _ (fun k hk => coeffInt k (mem_range.mp hk))]
      congr 1
      apply integral_congr_ae
      exact Eventually.of_forall fun ω => (coordinateTotal_eq_range_sum m _).symm

/-- Use the manuscript's sqrt(2) amplitude: the tested covariance of the
actual frozen physical noise term is 2h times the full native mobility. -/
theorem frozen_native_physical_variance {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (m i j : ℕ) (σ : Ω → ℕ → ℕ → ℝ) (dW : ℕ → Ω → ℝ) (h : ℝ)
    (coeffInt : ∀ k < m, Integrable (fun ω => σ ω i k * σ ω j k) P)
    (termInt :
      ∀ k < m, ∀ l < m, Integrable (fun ω => (σ ω i k * σ ω j l) * (dW k ω * dW l ω)) P)
    (pair :
      ∀ k < m,
        ∀ l < m,
          (∫ ω, (σ ω i k * σ ω j l) * (dW k ω * dW l ω) ∂P) =
            if k = l then h * (∫ ω, σ ω i k * σ ω j l ∂P) else 0) :
    (∫ ω,
        (Real.sqrt 2 * frozenNativeNoise m σ dW i ω) *
          (Real.sqrt 2 * frozenNativeNoise m σ dW j ω) ∂P) =
      (2 * h) * (∫ ω, nativeNoiseCovariance m (σ ω) i j ∂P) := by
  have sq : (Real.sqrt 2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have fold (x y : ℝ) : (Real.sqrt 2 * x) * (Real.sqrt 2 * y) = 2 * (x * y) := by
    calc
      _ = (Real.sqrt 2) ^ 2 * (x * y) := by ring
      _ = _ := by rw [sq]
  simp_rw [fold, integral_const_mul,
    frozen_native_noise_covariance P m i j σ dW h coeffInt termInt pair, mul_assoc]

end C201.AppendixB.Path
