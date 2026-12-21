/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeHeatGreenCore

/-! # Full physical covariance of vector Brownian cells
The native mobility is the covariance after projecting a common driver
through its entire matrix. Driver-coordinate flattening cannot resize the
variance budget; the exact cross terms are retained. -/

@[expose] public section

namespace C201.AppendixB.Path
open Lean.Grind

/-- Pull the two constant factors through the scalar sum for a single
driver axis, preserving both physical index labels. -/
theorem coordinateTotal_bilinear_factors {R : Type} [CommRing R] (m : Nat) (a b : R)
    (f g : Nat → R) :
    coordinateTotal m (fun k => (a * f k) * (b * g k)) =
      a * coordinateTotal m (fun k => f k * g k) * b := by
  have e : (fun k => (a * f k) * (b * g k)) = fun k => (a * b) * (f k * g k) := by
    funext k
    grind
  rw [e, coordinateTotal_mul]
  grind

/-- Products of two coordinate exposures are the full double sum,
not an unjustified diagonal simplification. -/
theorem coordinateTotal_product {R : Type} [CommRing R] (n m : Nat) (f g : Nat → R) :
    coordinateTotal n f * coordinateTotal m g =
      coordinateTotal n (fun i => coordinateTotal m (fun j => f i * g j)) := by
  have h (i : Nat) : coordinateTotal m (fun j => f i * g j) = f i * coordinateTotal m g :=
    coordinateTotal_mul m (f i) g
  simp only [h]
  have e : (fun i => f i * coordinateTotal m g) = fun i => coordinateTotal m g * f i := by
    funext i
    grind
  rw [e, coordinateTotal_mul]
  grind

/-- Physical exposure of a test covector to one component of the common
Brownian vector through the literal non-diagonal diffusion tensor. -/
def nativeNoiseExposure {R : Type} [CommRing R] (d : Nat) (σ : Nat → Nat → R) (f : Nat → R)
    (k : Nat) : R :=
  coordinateTotal d (fun i => f i * σ i k)

/-- Entries of the full covariance M=σσᵀ in the physical coordinate chart. -/
def nativeNoiseCovariance {R : Type} [CommRing R] (m : Nat) (σ : Nat → Nat → R) (i j : Nat) :
    R :=
  coordinateTotal m (fun k => σ i k * σ j k)

/-- Summing the predictable Brownian driver cross terms gives exactly the
full physical mobility bilinear form fᵀ M g for any driver dimension m. -/
theorem native_brownian_cells_tensor_covariance {R : Type} [CommRing R] (d m : Nat)
    (σ : Nat → Nat → R) (f g : Nat → R) :
    coordinateTotal m (fun k => nativeNoiseExposure d σ f k * nativeNoiseExposure d σ g k) =
      nativeGreenEnergy d (nativeNoiseCovariance m σ) f g := by
  have p (k : Nat) :
    nativeNoiseExposure d σ f k * nativeNoiseExposure d σ g k =
      coordinateTotal d
        (fun i => coordinateTotal d (fun j => (f i * σ i k) * (g j * σ j k))) :=
    coordinateTotal_product d d _ _
  simp only [p]
  rw [coordinateTotal_swap]
  unfold nativeGreenEnergy nativeNoiseCovariance
  congr 1
  funext i
  rw [coordinateTotal_swap]
  congr 1
  funext j
  exact coordinateTotal_bilinear_factors m (f i) (g j) (σ i) (σ j)

/-- With variance convention 2M, the predictable test-current bracket is
exactly the manuscript's signed perturbation v·∇g, not twice or half
of that drift. The row identity v=2Mφ is made visible at the interface. -/
theorem signed_test_bracket_rate {R : Type} [CommRing R] (d m : Nat) (σ : Nat → Nat → R)
    (φ g v : Nat → R)
    (dual : ∀ i, v i = 2 * coordinateTotal d (fun j => nativeNoiseCovariance m σ i j * φ j)) :
    2 *
        coordinateTotal m
          (fun k => nativeNoiseExposure d σ φ k * nativeNoiseExposure d σ g k) =
      coordinateTotal d (fun i => v i * g i) := by
  have sym (i j : Nat) : nativeNoiseCovariance m σ i j = nativeNoiseCovariance m σ j i := by
    unfold nativeNoiseCovariance
    congr 1
    funext k
    grind
  rw [native_brownian_cells_tensor_covariance, nativeGreen_energy_symm d _ φ g sym]
  unfold nativeGreenEnergy
  rw [← coordinateTotal_mul]
  congr 1
  funext i
  have h :
    (fun j => g i * nativeNoiseCovariance m σ i j * φ j) = fun j =>
      g i * (nativeNoiseCovariance m σ i j * φ j) := by
    funext j
    grind
  rw [h, coordinateTotal_mul, dual]
  grind

end C201.AppendixB.Path
