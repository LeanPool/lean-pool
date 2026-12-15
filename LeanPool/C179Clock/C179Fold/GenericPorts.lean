/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Algebra.MvPolynomial.Polynomial
public import Mathlib.Algebra.Polynomial.Roots

/-! Countable host-only exceptions in Euclidean port coordinates. This proves
nullity of polynomial zero sets; it is not an appeal to a generic-point axiom. -/

@[expose] public section


namespace A62U5.Verify
open MeasureTheory MeasureTheory.Measure MvPolynomial
open scoped ENNReal

/-- A nonzero real polynomial in finitely many coordinates is nonzero a.e.
with respect to product Lebesgue measure, proved by slicing on one variable. -/
theorem ae_eval_ne {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (hp : p ≠ 0) :
    ∀ᵐ x : Fin n → ℝ, eval x p ≠ 0 := by
  induction n with
  | zero =>
    apply Filter.Eventually.of_forall
    intro x h
    apply hp
    apply (isEmptyRingEquiv ℝ (Fin 0)).injective
    have hx : x = 0 := Subsingleton.elim _ _
    rw [hx, MvPolynomial.eval_zero] at h
    simpa [constantCoeff] using h
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
    let q := finSuccEquiv ℝ n p
    have hq : q ≠ 0 := (map_ne_zero_iff _ (finSuccEquiv ℝ n).injective).mpr hp
    have hLead := ih q.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr hq)
    have hsec : ∀ᵐ y : Fin n → ℝ, ∀ᵐ t : ℝ, eval (Fin.cons t y) p ≠ 0 := by
      filter_upwards [hLead] with y hy
      let s := q.map (eval y)
      have hs : s ≠ 0 := by
        intro hz
        have hcoeff := congrArg (fun f : Polynomial ℝ => f.coeff q.natDegree) hz
        simp only [s,Polynomial.coeff_map, Polynomial.coeff_zero] at hcoeff
        exact hy hcoeff
      have ha := (Polynomial.finite_setOfPred_isRoot hs).countable.ae_notMem (volume : Measure ℝ)
      filter_upwards [ha] with t ht
      change s.eval t ≠ 0 at ht
      have heval := eval_polynomial_eval_finSuccEquiv (x := y) p (C t)
      rw [eval_C] at heval
      change eval (fun i => Fin.cases t y i) p ≠ 0
      rw [← heval]
      have hh : (eval y) (Polynomial.eval (C t) q) = s.eval t := by
        simpa [s] using (Polynomial.eval_map_apply (f := eval y) (p := q) (C t)).symm
      exact hh ▸ ht
    have hm : MeasurableSet {z : ℝ × (Fin n → ℝ) | eval (Fin.cons z.1 z.2) p ≠ 0} := by
      have hc : Continuous (fun z : ℝ × (Fin n → ℝ) => (Fin.cons z.1 z.2 : Fin (n+1) → ℝ)) := by
        apply continuous_pi; intro i
        refine Fin.cases ?_ (fun k => ?_) i
        · simpa using (continuous_fst : Continuous (Prod.fst : ℝ × (Fin n → ℝ) → ℝ))
        · simpa [Function.comp_def] using (continuous_apply k).comp (continuous_snd : Continuous
          (Prod.snd : ℝ × (Fin n → ℝ) → _))
      exact (isOpen_ne_fun (p.continuous_eval.comp hc) continuous_const).measurableSet
    have hpair := (ae_prod_iff_ae_ae hm).mpr ((ae_ae_comm hm).mpr hsec)
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
    have hb := hmp.quasiMeasurePreserving.ae hpair
    filter_upwards [hb] with x hx
    simpa [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.tail] using hx

/-- All polynomials in a *fixed countable* family are tested simultaneously.
The coefficients may be real; the countable family may not depend on x. -/
theorem ae_faithful_host_family {n : ℕ} {I : Type*} [Countable I]
    (P : I → MvPolynomial (Fin n) ℝ) :
    ∀ᵐ x : Fin n → ℝ, ∀ i, eval x (P i) = 0 → P i = 0 := by
  apply ae_all_iff.mpr; intro i
  by_cases h : P i = 0
  · exact Filter.Eventually.of_forall fun _ _ => h
  · exact (ae_eval_ne _ h).mono fun _ hn he => False.elim (hn he)

/-- Simultaneously eliminate every adaptive choice of guest trace, without
requiring that the trace, guest or its coefficient field be countable. -/
theorem ae_adaptive_trace {n : ℕ} {I : Type*} [Countable I]
    (N D : I → MvPolynomial (Fin n) ℝ) :
    ∀ᵐ x : Fin n → ℝ, ∀ (i k : I) (τ : ℝ),
      eval x (N i) = τ * eval x (D i) → eval x (N k) = τ * eval x (D k) →
      N i * D k = N k * D i := by
  have hf := ae_faithful_host_family (fun q : I × I => N q.1 * D q.2 - N q.2 * D q.1)
  filter_upwards [hf] with x hx
  intro i k τ hi hk
  apply sub_eq_zero.mp
  apply hx (i,k)
  simp [hi,hk,mul_left_comm,mul_comm]


end A62U5.Verify
