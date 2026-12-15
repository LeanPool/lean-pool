/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.Band
public import LeanPool.BealConjecture.Jets
public import LeanPool.BealConjecture.Transcendence.Arith.Place.FixedEmbedding
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-! # The spectral inequality for Beal’s conjecture -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.Spectral

open Real NumberField OAI.NumberTheory.Transcendence.Arith MeasureTheory
open scoped Matrix BigOperators

open Classical in
/-- A unimodular row basis, weight and slope bounds.
All valuations and weights in log units. -/
structure Flag where
  /-- The matrix of `Flag`, of type `Matrix (Fin 2) (Fin 2) ℤ`. -/
  mat : Matrix (Fin 2) (Fin 2) ℤ
  det : mat.det = 1
  /-- The weight parameter of `Flag`, of type `ℝ`. -/
  w : ℝ
  /-- The `c` parameter of `Flag`, of type `ℝ`. -/
  c : ℝ
  /-- The `d` parameter of `Flag`, of type `ℝ`. -/
  d : ℝ
  w_nonneg : 0 ≤ w
  c_nonneg : 0 ≤ c
  d_le : d ≤ c

variable {K : Type} [Field K] [NumberField K]

namespace Flag
variable (F : Flag)

open Classical in
/-- The underlying type for the spectral estimate, given by `F.mat 0`. -/
abbrev α := F.mat 0
open Classical in
/-- The β for the spectral estimate, given by `F.mat 1`. -/
abbrev β := F.mat 1

open Classical in
/-- The cross for the spectral estimate, given by `F.α 0 * z 1 - F.α 1 * z 0`. -/
def cross {R : Type*} [Ring R] (z : Fin 2 → R) : R :=
  F.α 0 * z 1 - F.α 1 * z 0

open Classical in
/-- The pivot for the spectral estimate, given by `z 0 * F.β 1 - z 1 * F.β 0`. -/
def pivot {R : Type*} [Ring R] (z : Fin 2 → R) : R :=
  z 0 * F.β 1 - z 1 * F.β 0

open Classical in
/-- The slope for the spectral estimate, given by `F.cross z / F.pivot z`. -/
def slope {R : Type*} [Field R] (z : Fin 2 → R) : R :=
  F.cross z / F.pivot z

open Classical in
/-- The fits local condition, expressed by `F.pivot z ≠ 0 ∧ JBound (F.slope z) (F.c / log p)
  (F.d / log p)`. -/
def FitsLocal {p : ℕ} [Fact p.Prime] (z : Fin 2 → PadicAlgCl p) : Prop :=
  F.pivot z ≠ 0 ∧ JBound (F.slope z) (F.c / log p) (F.d / log p)

open Classical in
/-- The fits predicate for the spectral estimate, stated using `F.pivot`. -/
def Fits (v : FinPlace K) (z : Fin 2 → K) : Prop :=
  F.pivot z ≠ 0 ∧ JBound (v.embedding (F.slope z))
    (F.c / log v.resPrime.val) (F.d / log v.resPrime.val)

open Classical in
/-- The local gain integral on a half-open frequency band,
with Haar measure d u / u. -/
def psi (band : Band) : ℝ :=
  ∫ u in band, min F.w (min (2 * F.c / u - F.w) (F.d / u))
    ∂(volume.map exp)

open Classical in
/-- Flag norm penalty determined by the metric `M`. -/
def fee (M : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  let a : Fin 2 → ℂ := fun i ↦ F.α i
  log ‖M.det‖ / 4 + log ‖(a ᵥ* M⁻¹) ⬝ᵥ a‖ / 2

open Classical in
/-- The null condition, expressed by `F.w = 0 ∧ F.c = 0 ∧ F.d = 0`. -/
def Null : Prop := F.w = 0 ∧ F.c = 0 ∧ F.d = 0

end Flag

open Classical in
/-- The stable predicate in the spectral estimate. -/
def Stable (band : Band) (flag : FinPlace K → Flag) : Prop :=
  ∃ ρ > band.width, ∀ z : Fin 2 → K, z ≠ 0 →
    ρ ≤ ∑ᶠ v, v.place.weight *
        (if (flag v).cross z = 0 then -(flag v).w/2 else (flag v).w/2)

open Classical in
/-- The delta for the spectral estimate, given by `-log (max (v.abv (z 0)) (v.abv (z 1)))`. -/
def delta (v : FinPlace K) (z : Fin 2 → K) : ℝ :=
  -log (max (v.abv (z 0)) (v.abv (z 1)))

open Classical in
/-- Sensor comparison fee after Gaussian normalization. -/
def theta (band : Band) : ℝ :=
  let q := band.hi / band.lo
  (1 - eulerMascheroniConstant + q / (q - 1) * log q - log (q - 1)) / 2 -
    log (2 * π * exp 1) / 2

open Classical in
/-- Input data for the spectral inequality. Includes padding: the
rows not targeted by slots may be arbitrary, with two zero rows. -/
structure Input (K : Type) [Field K] [NumberField K] where
  /-- The band of `Input`, of type `Band`. -/
  band : Band
  /-- The `x` input of `Input`, of type `Fin 2 → 𝓞 K`. -/
  x : Fin 2 → 𝓞 K
  x_ne_zero : x ≠ 0
  /-- The flag of `Input`, of type `FinPlace K → Flag`. -/
  flag : FinPlace K → Flag
  fits : ∀ v, (flag v).Fits v (fun i ↦ x i)
  stable : Stable band flag
  finite : {v | ¬ (flag v).Null}.Finite
  /-- The `m` index of `Input`, of type `ℕ`. -/
  m : ℕ
  /-- The l of `Input`, of type `Matrix (Fin m ⊕ Fin 2) (Fin 2) (𝓞 K`. -/
  L : Matrix (Fin m ⊕ Fin 2) (Fin 2) (𝓞 K)
  /-- The slot of `Input`, of type `Gal(K/ℚ) → Fin m ⊕ Fin 2`. -/
  slot : Gal(K/ℚ) → Fin m ⊕ Fin 2
  slot_eq : ∀ τ i, L (slot τ) i = τ (x i : K)
  Ldummy : ∀ i j, L (.inr i) j = 0

namespace Input

variable (s : Input K)

open Classical in
/-- The rows for the spectral estimate, given by `Fin s.m ⊕ Fin 2`. -/
abbrev Rows := Fin s.m ⊕ Fin 2

open Classical in
/-- The xi for the spectral estimate, given by `let T := s.L.map fun x ↦ σ x 1 + Tᴴ * T`. -/
def Xi (σ : K →+* ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let T := s.L.map fun x ↦ σ x
  1 + Tᴴ * T

open Classical in
/-- The j for the spectral estimate, given by `𝔼 σ : K →+* ℂ, log ‖(s.Xi σ).det‖ / 2`. -/
def j : ℝ :=
  𝔼 σ : K →+* ℂ, log ‖(s.Xi σ).det‖ / 2

open Classical in
/-- The s for the spectral estimate, given by `𝔼 σ : K →+* ℂ, (s.flag v).fee (s.Xi σ)`. -/
def S (v : FinPlace K) : ℝ :=
  𝔼 σ : K →+* ℂ, (s.flag v).fee (s.Xi σ)

open Classical in
/-- The δ for the spectral estimate, given by `delta v (fun i ↦ s.x i)`. -/
def δ (v : FinPlace K) : ℝ :=
  delta v (fun i ↦ s.x i)

open Classical in
/-- The bound predicate in the spectral estimate. -/
def Bound : Prop :=
  ∑ᶠ v, v.place.weight *
    ((s.flag v).psi s.band + 2 * s.band.width * s.δ v - (s.flag v).w * s.S v) ≤
  s.band.width * (s.j + 2 * s.band.len + 4 * theta s.band)

end Input

open Classical in
/-- The spectral inequality interface. -/
def SpectralInequality : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    (s : Input K), s.Bound

end OAI.NumberTheory.Beal.Spectral
