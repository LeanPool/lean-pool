/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Liouville.Consequences
public import LeanPool.C19Liouville.Staggered
public import LeanPool.C19Liouville.Symplectic
meta import LeanPoolLinters.Challenge

/-! # Finite native C19 phase-space volume and symplecticity -/

challenge_pair

open Liouville LeanDirac MeasureTheory
public theorem problem_c19_pair_volume :
    ∀ {S : Type} [Fintype S] (geometry : C19Lattice S) (h : ℝ),
      MeasurePreserving (nativePairStep h (c19Bond geometry))
        ((volume : Measure (Coord S)).prod volume)
        ((volume : Measure (Coord S)).prod volume) :=
  Liouville.c19_pair_volume
public theorem problem_c19_iterate_volume :
    ∀ {S : Type} [Fintype S] (geometry : C19Lattice S) (h : ℝ) (n : ℕ),
      MeasurePreserving ((nativePairStep h (c19Bond geometry))^[n])
        ((volume : Measure (Coord S)).prod volume)
        ((volume : Measure (Coord S)).prod volume) :=
  Liouville.c19_iterate_volume
public theorem problem_native_staggered_volume :
    ∀ {S E : Type} [Fintype S] [Fintype E] (h : ℝ) (bond : E → Bond S),
      MeasurePreserving (staggeredStep h (coordAcceleration bond))
        ((volume : Measure (Coord S)).prod volume)
        ((volume : Measure (Coord S)).prod volume) :=
  Liouville.nativeStaggeredStep_measurePreserving

public theorem problem_native_conjugacy :
    ∀ {S E : Type} [Fintype S] [Fintype E]
      (h : ℝ) (bond : E → Bond S) (old now : State S),
      encode (LeanGauge.advance h bond old now) =
        2 • encode now - encode old + h ^ 2 • coordAcceleration bond (encode now) :=
  Liouville.native_step_conjugacy
public theorem problem_native_pair_volume :
    ∀ {S E : Type} [Fintype S] [Fintype E] (h : ℝ) (bond : E → Bond S),
      MeasurePreserving (nativePairStep h bond)
        ((volume : Measure (Coord S)).prod volume)
        ((volume : Measure (Coord S)).prod volume) :=
  Liouville.nativePairStep_measurePreserving
public theorem problem_staggered_conjugacy :
    ∀ {S E : Type} [Fintype S] [Fintype E] (h : ℝ) (_hh : h ≠ 0)
      (bond : E → Bond S) (z : Coord S × Coord S),
      pairToStaggered h (nativePairStep h bond z) =
        staggeredStep h (coordAcceleration bond) (pairToStaggered h z) :=
  Liouville.native_staggered_conjugacy

public theorem problem_c19_pair_symplectic :
    ∀ {S : Type} [Fintype S] (geometry : C19Lattice S) (h : ℝ)
      (z u v : Coord S × Coord S),
      nativeCanonicalForm
          ((fderiv ℝ (nativePairStep h (c19Bond geometry)) z) u)
          ((fderiv ℝ (nativePairStep h (c19Bond geometry)) z) v) =
        nativeCanonicalForm u v :=
  Liouville.c19_pair_symplectic

public theorem problem_c19_iterate_symplectic :
    ∀ {S : Type} [Fintype S] (geometry : C19Lattice S) (h : ℝ)
      (n : ℕ) (z u v : Coord S × Coord S),
      nativeCanonicalForm
          ((fderiv ℝ ((nativePairStep h (c19Bond geometry))^[n]) z) u)
          ((fderiv ℝ ((nativePairStep h (c19Bond geometry))^[n]) z) v) =
        nativeCanonicalForm u v :=
  Liouville.c19_iterate_symplectic

public theorem problem_native_force_gradient :
    ∀ {S E : Type} [Fintype S] [Fintype E]
      (bond : E → Bond S) (q : Coord S),
      coordAcceleration bond q = -nativeGradient bond q :=
  Liouville.coordAcceleration_eq_neg_nativeGradient

public theorem problem_native_pair_symplectic :
    ∀ {S E : Type} [Fintype S] [Fintype E]
      (h : ℝ) (bond : E → Bond S) (z u v : Coord S × Coord S),
      nativeCanonicalForm
          ((fderiv ℝ (nativePairStep h bond) z) u)
          ((fderiv ℝ (nativePairStep h bond) z) v) =
        nativeCanonicalForm u v :=
  Liouville.nativePairStep_symplectic

public theorem problem_native_iterate_symplectic :
    ∀ {S E : Type} [Fintype S] [Fintype E]
      (h : ℝ) (bond : E → Bond S) (n : ℕ)
      (z u v : Coord S × Coord S),
      nativeCanonicalForm
          ((fderiv ℝ ((nativePairStep h bond)^[n]) z) u)
          ((fderiv ℝ ((nativePairStep h bond)^[n]) z) v) =
        nativeCanonicalForm u v :=
  Liouville.nativePairStep_iterate_symplectic
