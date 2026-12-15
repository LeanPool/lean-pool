/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Refill.Countable
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

/-! Literal common-minimum upper coupling of two independent Poisson
vectors. The joint law is a product of independent triples per mark. -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal
namespace C185Refill

/-- Counts for the shared component and the two residual components of a coupling. -/
abbrev Triple := (ℕ × ℕ)×ℕ

/-- Product of the three Poisson laws for the shared, left, and right counts. -/
def poissonTriple (a b c : ℝ≥0) : Measure Triple :=
  ((poissonMeasure a).prod (poissonMeasure b)).prod (poissonMeasure c)

instance tripleProbability (a b c : ℝ≥0) : IsProbabilityMeasure (poissonTriple a b c) := by
  unfold poissonTriple
  infer_instance

/-- Add the shared count and the left residual count. -/
def countLeft (x : Triple) : ℕ := x.1.1 + x.1.2
/-- Add the shared count and the right residual count. -/
def countRight (x : Triple) : ℕ := x.1.1 + x.2

theorem scalar_add (r s : ℝ≥0) :
    MeasurePreserving (fun x : ℕ × ℕ => x.1+x.2)
      ((poissonMeasure r).prod (poissonMeasure s)) (poissonMeasure (r+s)) := by
  refine ⟨by fun_prop,?_⟩
  exact poissonMeasure_conv_poissonMeasure _ _

theorem left_total_law (a b c : ℝ≥0) :
    MeasurePreserving countLeft (poissonTriple a b c) (poissonMeasure (a+b)) :=
  (scalar_add a b).comp measurePreserving_fst

theorem right_total_law (a b c : ℝ≥0) :
    MeasurePreserving countRight (poissonTriple a b c) (poissonMeasure (a+c)) := by
  let ρ := poissonMeasure a
  let μ := poissonMeasure b
  let ν := poissonMeasure c
  have head : MeasurePreserving (fun z : ℕ×(ℕ × ℕ) => (z.1,z.2.2))
      (ρ.prod (μ.prod ν)) (ρ.prod ν) :=
    (MeasurePreserving.id ρ).prod measurePreserving_snd
  exact (scalar_add a c).comp (head.comp (measurePreserving_prodAssoc ρ μ ν))

/-- The smaller of the two rates at a coordinate. -/
def shared {I : Type*} (r s : I → ℝ≥0) (i : I) : ℝ≥0 := min (r i) (s i)
/-- The left rate remaining after subtracting the shared rate. -/
def leftExtra {I : Type*} (r s : I → ℝ≥0) (i : I) : ℝ≥0 := r i - shared r s i
/-- The right rate remaining after subtracting the shared rate. -/
def rightExtra {I : Type*} (r s : I → ℝ≥0) (i : I) : ℝ≥0 := s i - shared r s i

/-- Independent product of the shared-and-residual Poisson triples over the coordinates. -/
def baseProduct {I : Type*} [Fintype I] (r s : I → ℝ≥0) : Measure (I → Triple) :=
  Measure.pi (fun i => poissonTriple (shared r s i) (leftExtra r s i) (rightExtra r s i))

instance baseProbability {I : Type*} [Fintype I] (r s : I → ℝ≥0) :
    IsProbabilityMeasure (baseProduct r s) := by unfold baseProduct;infer_instance

theorem sum_excess {I : Type*} (r s : I → ℝ≥0) (i : I) :
    (leftExtra r s i:ℝ)+(rightExtra r s i:ℝ) = |(r i:ℝ)-(s i:ℝ)| := by
  rcases le_total (r i) (s i) with h|h
  · have hR : (r i:ℝ) ≤ (s i:ℝ) := by exact_mod_cast h
    simp [leftExtra, rightExtra, shared, min_eq_left h, NNReal.coe_sub h,
      abs_of_nonpos (sub_nonpos.mpr hR)]
  · have hR : (s i:ℝ) ≤ (r i:ℝ) := by exact_mod_cast h
    simp [leftExtra, rightExtra, shared, min_eq_right h, NNReal.coe_sub h,
      abs_of_nonneg (sub_nonneg.mpr hR)]

theorem actual_left_marginal {I : Type*} [Fintype I] (r s : I → ℝ≥0) :
    MeasurePreserving (fun x : I → Triple => fun i => countLeft (x i)) (baseProduct r s)
      (Measure.pi fun i => poissonMeasure (r i)) := by
  apply measurePreserving_pi
  intro i
  have e : shared r s i+leftExtra r s i=r i := add_tsub_cancel_of_le (min_le_left _ _)
  rw [←e]
  exact left_total_law _ _ _

theorem actual_right_marginal {I : Type*} [Fintype I] (r s : I → ℝ≥0) :
    MeasurePreserving (fun x : I → Triple => fun i => countRight (x i)) (baseProduct r s)
      (Measure.pi fun i => poissonMeasure (s i)) := by
  apply measurePreserving_pi
  intro i
  have e : shared r s i+rightExtra r s i=s i := add_tsub_cancel_of_le (min_le_right _ _)
  rw [←e]
  exact right_total_law _ _ _

/-- The event that both residual counts vanish, with unrestricted shared count. -/
def zeroExtra : Set Triple := (univ ×ˢ ({0} : Set ℕ)) ×ˢ ({0} : Set ℕ)

theorem good_slice (a b c : ℝ≥0) : (poissonTriple a b c).real zeroExtra =
    Real.exp (-(b:ℝ)-(c:ℝ)) := by
  simp [poissonTriple,zeroExtra,measureReal_prod_prod,poissonMeasure_real_singleton,
    ←Real.exp_add,sub_eq_add_neg]

/-- The event that both residual counts vanish at every coordinate. -/
def allQuiet (I : Type*) : Set (I → Triple) := Set.univ.pi fun _=>zeroExtra

theorem measurable_quiet (I : Type*) [Countable I] : MeasurableSet (allQuiet I) :=
  MeasurableSet.univ_pi fun _ => (MeasurableSet.univ.prod (measurableSet_singleton _)).prod
    (measurableSet_singleton _)

theorem quiet_probability {I : Type*} [Fintype I] (r s : I → ℝ≥0) :
    (baseProduct r s).real (allQuiet I) =
      Real.exp (-(∑ i, |(r i:ℝ)-(s i:ℝ)|)) := by
  unfold baseProduct allQuiet
  simp only [measureReal_def,Measure.pi_pi,ENNReal.toReal_prod]
  change (∏ i,
    (poissonTriple (shared r s i) (leftExtra r s i) (rightExtra r s i)).real zeroExtra) = _
  simp_rw [good_slice,sub_eq_add_neg,←neg_add,sum_excess]
  rw [←Real.exp_sum,sum_neg_distrib]
  simp only [sub_eq_add_neg]

/-- The actual coupling gives an exponential overlap bound on the
countable space of complete marked Poisson histograms. -/
theorem poisson_tv_common_excess {I : Type*} [Fintype I] (r s : I → ℝ≥0) :
    C185Poisson.tv (C185Poisson.pois r) (C185Poisson.pois s) ≤
      1-Real.exp (-(∑ i, |(r i:ℝ)-(s i:ℝ)|)) := by
  let H := baseProduct r s
  let f (u : I → Triple) := fun i => countLeft (u i)
  let g (u : I → Triple) := fun i => countRight (u i)
  have pf := actual_left_marginal r s
  have pg := actual_right_marginal r s
  have l : C185Collar.law H f = C185Poisson.pois r := by
    funext k
    exact pf.measureReal_preimage (measurableSet_singleton k).nullMeasurableSet
  have t : C185Collar.law H g = C185Poisson.pois s := by
    funext k
    exact pg.measureReal_preimage (measurableSet_singleton k).nullMeasurableSet
  have eq : ∀ x ∉ (allQuiet I)ᶜ, f x=g x := by
    intro x hx
    have h : x ∈ allQuiet I := of_not_not hx
    funext i
    have d : x i∈zeroExtra := h i (mem_univ i)
    have b : (x i).1.2=0 := d.1.2
    have c : (x i).2=0 := d.2
    simp [f,g,countLeft,countRight,b,c]
  have u := countable_tv_coupled H pf.measurable pg.measurable (measurable_quiet I).compl eq
  rw [l,t] at u
  simpa only [H,probReal_compl_eq_one_sub (measurable_quiet I),quiet_probability] using u

end C185Refill
