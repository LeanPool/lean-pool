/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Refill.Product

/-! A literal projection and parameter-independent redraw of the omitted
marked counts. This is a randomized map on integer vectors, not another
assumption about a target hybrid density. -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace C185Refill

/-- Product Poisson law for an indexed family of nonnegative rates. -/
def poissonLaw {I : Type*} [Fintype I] (r : I → ℝ≥0) : Measure (I→ℕ) :=
  Measure.pi (fun i=>poissonMeasure (r i))

/-- Restrict the count vector to the coordinates outside the redraw set. -/
def kept {I : Type*} (D : I → Prop) (x : I → ℕ) (i : {i // ¬D i}) : ℕ := x i

open scoped Classical in
/-- Combine the replacement counts on the redraw set with the original counts elsewhere. -/
def inserted {I : Type*} (D : I → Prop)
    (x : (I → ℕ) × ({ i // D i } → ℕ)) : I→ℕ :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I => ℕ) D).symm (x.2,kept D x.1)

open scoped Classical in
/-- Replace the test rates by the reference rates on the redraw set. -/
def replaceRate {I : Type*} (D : I → Prop) (test ref : I → ℝ≥0) (i : I) : ℝ≥0 :=
  if D i then ref i else test i

open scoped Classical in
theorem kept_marginal {I : Type*} [Fintype I] (D : I → Prop) (r : I → ℝ≥0) :
    MeasurePreserving (kept D) (poissonLaw r)
      (poissonLaw (fun i : {i // ¬D i} => r i)) := by
  exact measurePreserving_snd.comp
    (measurePreserving_piEquivPiSubtypeProd (fun i=>poissonMeasure (r i)) D)

theorem retained_pathwise {I : Type*} (D : I → Prop)
    (x : (I → ℕ) × ({ i // D i } → ℕ)) (i : {i // ¬D i}) :
    kept D (inserted D x) i = kept D x.1 i := by
  classical
  have h := (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I => ℕ) D).apply_symm_apply
    (x.2,kept D x.1)
  exact congrFun (congrArg Prod.snd h) i

open scoped Classical in
/-- Taking a fresh draw of the omitted coordinates from a single fixed
reference and keeping the other coordinates unchanged gives exactly the
claimed hybrid product law, including when some rates are zero. -/
theorem exact_reference_redraw {I : Type*} [Fintype I] (D : I → Prop) (r ref : I → ℝ≥0) :
    MeasurePreserving (inserted D)
      ((poissonLaw r).prod (poissonLaw (fun i : {i // D i} => ref i)))
      (poissonLaw (replaceRate D r ref)) := by
  let t := replaceRate D r ref
  let E := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I => ℕ) D
  have h := measurePreserving_piEquivPiSubtypeProd (fun i=>poissonMeasure (t i)) D
  have tb : (fun i : {i // D i} => t i)=(fun i=>ref i.val) := by
    funext i; simp [t,replaceRate,i.property]
  have tk : (fun i : {i // ¬D i} => t i)=(fun i=>r i.val) := by
    funext i; simp [t,replaceRate,i.property]
  have join : MeasurePreserving E.symm
      ((poissonLaw (fun i : {i // D i} => ref i)).prod
       (poissonLaw (fun i : {i // ¬D i} => r i)))
      (poissonLaw t) := by
    have H := MeasurePreserving.symm E h
    change MeasurePreserving E.symm
      ((poissonLaw (fun i : {i // D i} => t i)).prod
       (poissonLaw (fun i : {i // ¬D i} => t i))) (poissonLaw t) at H
    rwa [tb,tk] at H
  exact join.comp (Measure.measurePreserving_swap.comp ((kept_marginal D r).prod
    (MeasurePreserving.id _)))

end C185Refill
