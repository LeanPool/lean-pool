/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Liouville.Consequences
public import LeanPool.C19Liouville.Staggered
public import LeanPool.C19Liouville.Symplectic
public import LeanPool.C19Liouville.MathlibSymplectic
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
public theorem problem_staggered_chart_inverse :
    ∀ {G : Type*} [AddCommGroup G] [Module ℝ G] (h : ℝ) (_hh : h ≠ 0) (z : G × G),
      pairToStaggered h (staggeredToPair h z) = z :=
  Liouville.pairToStaggered_staggeredToPair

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

open Liouville LeanDirac Matrix

public theorem problem_phaseRead_eq_imp_eq :
    ∀ {S : Type} (u v : Coord S × Coord S),
      Liouville.phaseRead u = Liouville.phaseRead v → u = v :=
  _root_.Liouville.phaseRead_eq_imp_eq

public theorem problem_phaseRead_symplectic_form :
    ∀ {S : Type} [Fintype S] [DecidableEq S]
    (u v : Coord S × Coord S),
      Liouville.phaseRead u ⬝ᵥ (Matrix.J (Liouville.RealCoord S) ℝ *ᵥ Liouville.phaseRead v) =
      -nativeCanonicalForm u v :=
  _root_.Liouville.phaseRead_symplectic_form

public theorem problem_phaseJacobian_mem_symplecticGroup :
    ∀ {S E : Type} [Fintype S] [Fintype E]
    [DecidableEq S] (h : ℝ) (bond : E → LeanDirac.Bond S) (n : ℕ)
    (z : Coord S × Coord S),
      Liouville.phaseJacobian h bond n z ∈ Matrix.symplecticGroup (Liouville.RealCoord S) ℝ :=
  _root_.Liouville.phaseJacobian_mem_symplecticGroup

public theorem problem_phaseJacobian_det_eq_one :
    ∀ {S E : Type} [Fintype S] [Fintype E]
    [DecidableEq S] (h : ℝ) (bond : E → LeanDirac.Bond S) (n : ℕ)
    (z : Coord S × Coord S),
      (Liouville.phaseJacobian h bond n z).det = 1 :=
  _root_.Liouville.phaseJacobian_det_eq_one
