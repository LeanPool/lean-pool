/-
Copyright (c) 2026 Bernardo Quintero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bernardo Quintero
-/

module

public import LeanPool.LeeApex
public import LeanPool.LeeApex.Geometry.Bezout
meta import LeanPoolLinters.Challenge

/-! # Main theorems on the loose triangle and its apex hypergraphs -/

challenge_pair

open Apex Finset MvPolynomial

public theorem problem_finite_bound :
    ∀ {t : ℕ} (n : ℕ) (_ : 0 < t),
      120 * (extremal n t : ℝ) ≤ ((t - 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (14 / 3 : ℝ)
        + 84 * (n : ℝ) ^ 4 :=
  Apex.finite_bound

public theorem problem_lower :
    ∀ {n t : ℕ} (_ : 3376 ≤ t) (_ : t ≤ n),
      (t : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (14 / 3 : ℝ) / 48000 ≤ (extremal n t : ℝ) :=
  Apex.lower

public theorem problem_counterexample :
    Uniform 4 triangle ∧ Partite ∧ sidorenko = 7 / 2 ∧ ¬Prediction :=
  Apex.counterexample

public theorem problem_fractional :
    ∀ {n : ℕ} {G : Host n} (_ : Uniform 5 G) (j : ℕ) {p : ℝ} (_ : 3 / 2 ≤ p),
      (n : ℝ) ^ 9 * (cutoff G j) ^ p ≤ ∑ f, ((apices G j f).card : ℝ) ^ p :=
  Apex.fractional

public theorem problem_sidorenko_cone :
    ∀ {n t : ℕ} {G : Host n} (_ : Uniform 5 G) (_ : 2 ≤ t),
      (n : ℝ) ^ (9 + t) * (120 * (G.card : ℝ) / (n : ℝ) ^ 5) ^ (3 * t) ≤ (homs G t : ℝ) :=
  Apex.sidorenko_cone

public theorem problem_supersaturation :
    ∀ {n t : ℕ} {G : Host n} (_ : Uniform 5 G) (_ : 2 ≤ t),
      (n : ℝ) ^ 9 * (∏ i ∈ range t, max (cutoff G 1 - i) 0) ≤ (injections G t : ℝ) :=
  Apex.supersaturation

public theorem problem_sidorenko_exact :
    sidorenko = 7 / 2 :=
  Apex.sidorenko_exact

public theorem problem_affine_bezout :
    ∀ {K : Type*} {σ : Type*} {ι : Type*} [Field K] [Finite σ] [IsAlgClosed K]
      (F : Finset ι) (f : ι → MvPolynomial σ K) (d : ι → ℕ)
      (_ : ∀ i ∈ F, 1 ≤ d i) (_ : ∀ i ∈ F, (f i).totalDegree ≤ d i),
      (Ideal.span (f '' (F : Set ι))).minimalPrimes.ncard ≤ ∏ i ∈ F, d i :=
  Thresholds.Bezout.affine_bezout
