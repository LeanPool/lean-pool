/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeFrozenRowCovariance

/-! # Signed Hessian contraction on the original frozen Brownian step
The random Hessian is kept in the past test, with its sign. The physical
sqrt(2) covariance cancels the Taylor coefficient 1/2. -/
@[expose] public section

noncomputable section

open Finset Filter MeasureTheory
open scoped MeasureTheory

namespace C201.AppendixB.Path

/-- Exact weighted covariance, for a real signed predictable factor A. The
probabilistic input is a driver-coordinate second moment with this same
factor; no positivity of A is required, and A is never pulled out of E. -/
theorem frozen_native_signed_physical_covariance {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (m i j : ℕ) (σ : Ω → ℕ → ℕ → ℝ) (dW : ℕ → Ω → ℝ) (h : ℝ) (A : Ω → ℝ)
    (coeffInt : ∀ k < m, Integrable (fun ω => A ω * (σ ω i k * σ ω j k)) P)
    (termInt :
      ∀ k < m,
        ∀ l < m, Integrable (fun ω => (A ω * (σ ω i k * σ ω j l)) * (dW k ω * dW l ω)) P)
    (pair :
      ∀ k < m,
        ∀ l < m,
          (∫ ω, (A ω * (σ ω i k * σ ω j l)) * (dW k ω * dW l ω) ∂P) =
            if k = l then h * (∫ ω, A ω * (σ ω i k * σ ω j l) ∂P) else 0) :
    (∫ ω,
        A ω *
          ((Real.sqrt 2 * frozenNativeNoise m σ dW i ω) *
            (Real.sqrt 2 * frozenNativeNoise m σ dW j ω)) ∂P) =
      (2 * h) * (∫ ω, A ω * nativeNoiseCovariance m (σ ω) i j ∂P) := by
  let τ (ω : Ω) (r k : ℕ) := if r = 0 then A ω * σ ω i k else σ ω j k
  have fold (ω : Ω) (k l : ℕ) : τ ω 0 k * τ ω 1 l = A ω * (σ ω i k * σ ω j l) := by
    simp [τ, mul_assoc]
  have v :=
    frozen_native_physical_variance P m 0 1 τ dW h (by simpa only [fold] using coeffInt)
      (by simpa only [fold] using termInt) (by simpa only [fold] using pair)
  have row0 (ω : Ω) : frozenNativeNoise m τ dW 0 ω = A ω * frozenNativeNoise m σ dW i ω := by
    simp [frozenNativeNoise, τ, mul_sum, mul_assoc]
  have row1 (ω : Ω) : frozenNativeNoise m τ dW 1 ω = frozenNativeNoise m σ dW j ω := by
    simp [frozenNativeNoise, τ]
  have mobility (ω : Ω) :
    nativeNoiseCovariance m (τ ω) 0 1 = A ω * nativeNoiseCovariance m (σ ω) i j := by
    simp only [nativeNoiseCovariance, fold, coordinateTotal_mul]
  calc
    _ =
        ∫ ω,
          (Real.sqrt 2 * frozenNativeNoise m τ dW 0 ω) *
            (Real.sqrt 2 * frozenNativeNoise m τ dW 1 ω) ∂P := by
      apply integral_congr_ae
      exact Eventually.of_forall fun ω => by dsimp only; rw [row0, row1]; ring
    _ = _ := by simpa only [mobility] using v

/-- Taylor's signed second-order contribution for one native cell.
All physical pairs are retained, including mixed Hessian entries. -/
theorem frozen_native_signed_hessian_step {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (d m : ℕ) (σ : Ω → ℕ → ℕ → ℝ) (dW : ℕ → Ω → ℝ) (h : ℝ) (A : Ω → ℕ → ℕ → ℝ)
    (coeffInt :
      ∀ i < d, ∀ j < d, ∀ k < m, Integrable (fun ω => A ω i j * (σ ω i k * σ ω j k)) P)
    (termInt :
      ∀ i < d,
        ∀ j < d,
          ∀ k < m,
            ∀ l < m,
              Integrable (fun ω => (A ω i j * (σ ω i k * σ ω j l)) * (dW k ω * dW l ω)) P)
    (pair :
      ∀ i < d,
        ∀ j < d,
          ∀ k < m,
            ∀ l < m,
              (∫ ω, (A ω i j * (σ ω i k * σ ω j l)) * (dW k ω * dW l ω) ∂P) =
                if k = l then h * (∫ ω, A ω i j * (σ ω i k * σ ω j l) ∂P) else 0) :
    (∑ i ∈ range d,
        ∑ j ∈ range d,
          (1 / 2 : ℝ) *
            (∫ ω,
              A ω i j *
                ((Real.sqrt 2 * frozenNativeNoise m σ dW i ω) *
                  (Real.sqrt 2 * frozenNativeNoise m σ dW j ω)) ∂P)) =
      h * ∑ i ∈ range d, ∑ j ∈ range d, ∫ ω, A ω i j * nativeNoiseCovariance m (σ ω) i j ∂P := by
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [frozen_native_signed_physical_covariance P m i j σ dW h (fun ω => A ω i j)
      (coeffInt i (mem_range.mp hi) j (mem_range.mp hj))
      (termInt i (mem_range.mp hi) j (mem_range.mp hj))
      (pair i (mem_range.mp hi) j (mem_range.mp hj))]
  ring

private theorem integral_ready_signed_physical_pair {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (m i j : ℕ) (σ : Ω → ℕ → ℕ → ℝ) (dW : ℕ → Ω → ℝ) (A : Ω → ℝ)
    (termInt :
      ∀ k < m,
        ∀ l < m, Integrable (fun ω => (A ω * (σ ω i k * σ ω j l)) * (dW k ω * dW l ω)) P) :
    Integrable
      (fun ω =>
        A ω *
          ((Real.sqrt 2 * frozenNativeNoise m σ dW i ω) *
            (Real.sqrt 2 * frozenNativeNoise m σ dW j ω)))
      P := by
  let Z (k l : ℕ) (ω : Ω) := (A ω * (σ ω i k * σ ω j l)) * (dW k ω * dW l ω)
  have Zint : Integrable (fun ω => ∑ k ∈ range m, ∑ l ∈ range m, Z k l ω) P :=
    integrable_finsetSum _ fun k hk =>
      integrable_finsetSum _ fun l hl => termInt k (mem_range.mp hk) l (mem_range.mp hl)
  have q (ω : Ω) :
    A ω *
        ((Real.sqrt 2 * frozenNativeNoise m σ dW i ω) *
          (Real.sqrt 2 * frozenNativeNoise m σ dW j ω)) =
      2 * ∑ k ∈ range m, ∑ l ∈ range m, Z k l ω := by
    have e : (Real.sqrt 2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
    have scale (a b c : ℝ) : a * (Real.sqrt 2 * b * (Real.sqrt 2 * c)) = 2 * (a * (b * c)) := by
      calc
        _ = (Real.sqrt 2) ^ 2 * (a * (b * c)) := by ring
        _ = _ := by rw [e]
    rw [scale]
    congr 1
    unfold frozenNativeNoise
    rw [sum_mul, mul_sum]
    apply sum_congr rfl
    intro k _
    rw [mul_sum, mul_sum]
    apply sum_congr rfl
    intro l _
    dsimp [Z]
    ring
  exact (Zint.const_mul 2).congr (Eventually.of_forall fun ω => (q ω).symm)

private theorem integral_ready_signed_mobility {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (m i j : ℕ) (σ : Ω → ℕ → ℕ → ℝ) (A : Ω → ℝ)
    (coeffInt : ∀ k < m, Integrable (fun ω => A ω * (σ ω i k * σ ω j k)) P) :
    Integrable (fun ω => A ω * nativeNoiseCovariance m (σ ω) i j) P := by
  have e (ω : Ω) :
    A ω * nativeNoiseCovariance m (σ ω) i j = ∑ k ∈ range m, A ω * (σ ω i k * σ ω j k) := by
    rw [nativeNoiseCovariance, ← coordinateTotal_mul, coordinateTotal_eq_range_sum]
  exact
    (integrable_finsetSum _ fun k hk => coeffInt k (mem_range.mp hk)).congr
      (Eventually.of_forall fun ω => (e ω).symm)

/-- The expected actual frozen Taylor cell, including every original
mixed Hessian entry. All terms appear under the same sample-law integrals. -/
theorem frozen_native_signed_hessian_integral {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (d m : ℕ) (σ : Ω → ℕ → ℕ → ℝ) (dW : ℕ → Ω → ℝ) (h : ℝ) (A : Ω → ℕ → ℕ → ℝ)
    (coeffInt :
      ∀ i < d, ∀ j < d, ∀ k < m, Integrable (fun ω => A ω i j * (σ ω i k * σ ω j k)) P)
    (termInt :
      ∀ i < d,
        ∀ j < d,
          ∀ k < m,
            ∀ l < m,
              Integrable (fun ω => (A ω i j * (σ ω i k * σ ω j l)) * (dW k ω * dW l ω)) P)
    (pair :
      ∀ i < d,
        ∀ j < d,
          ∀ k < m,
            ∀ l < m,
              (∫ ω, (A ω i j * (σ ω i k * σ ω j l)) * (dW k ω * dW l ω) ∂P) =
                if k = l then h * (∫ ω, A ω i j * (σ ω i k * σ ω j l) ∂P) else 0) :
    (∫ ω,
        (1 / 2 : ℝ) *
          ∑ i ∈ range d,
            ∑ j ∈ range d,
              A ω i j *
                ((Real.sqrt 2 * frozenNativeNoise m σ dW i ω) *
                  (Real.sqrt 2 * frozenNativeNoise m σ dW j ω)) ∂P) =
      h * ∫ ω, ∑ i ∈ range d, ∑ j ∈ range d, A ω i j * nativeNoiseCovariance m (σ ω) i j ∂P := by
  let Q (i j : ℕ) (ω : Ω) :=
    A ω i j *
      ((Real.sqrt 2 * frozenNativeNoise m σ dW i ω) *
        (Real.sqrt 2 * frozenNativeNoise m σ dW j ω))
  let M (i j : ℕ) (ω : Ω) := A ω i j * nativeNoiseCovariance m (σ ω) i j
  have finiteEnt (f : ℕ → ℕ → Ω → ℝ)
    (hi : ∀ i ∈ range d, ∀ j ∈ range d, Integrable (f i j) P) :
    (∫ ω, ∑ i ∈ range d, ∑ j ∈ range d, f i j ω ∂P) =
      ∑ i ∈ range d, ∑ j ∈ range d, ∫ ω, f i j ω ∂P := by
    rw [integral_finsetSum _ (fun i hik => integrable_finsetSum _ (hi i hik))]
    exact sum_congr rfl fun i hik => integral_finsetSum _ (hi i hik)
  have Qi (i : ℕ) (hi : i ∈ range d) (j : ℕ) (hj : j ∈ range d) : Integrable (Q i j) P :=
    integral_ready_signed_physical_pair P m i j σ dW (fun ω => A ω i j)
      (termInt i (mem_range.mp hi) j (mem_range.mp hj))
  have Mi (i : ℕ) (hi : i ∈ range d) (j : ℕ) (hj : j ∈ range d) : Integrable (M i j) P :=
    integral_ready_signed_mobility P m i j σ (fun ω => A ω i j)
      (coeffInt i (mem_range.mp hi) j (mem_range.mp hj))
  change
    (∫ ω, (1 / 2 : ℝ) * ∑ i ∈ range d, ∑ j ∈ range d, Q i j ω ∂P) =
      h * ∫ ω, ∑ i ∈ range d, ∑ j ∈ range d, M i j ω ∂P
  rw [integral_const_mul, finiteEnt Q Qi, finiteEnt M Mi, mul_sum]
  simp_rw [mul_sum]
  have e := frozen_native_signed_hessian_step P d m σ dW h A coeffInt termInt pair
  simp_rw [mul_sum] at e
  exact e

end C201.AppendixB.Path
