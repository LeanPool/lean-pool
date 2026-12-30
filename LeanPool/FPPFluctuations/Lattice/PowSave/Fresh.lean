/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.PowCopy.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Lattice.PowTransfer.Copy
import LeanPool.FPPFluctuations.Lattice.PowPatch.Arrival

/-! Fresh coordinates in the translated switch band and the probability of a finite
set of fresh weights satisfying the detour threshold. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BigOperators

namespace FPPLattice

open CurvatureVariance

private theorem powSave_shiftDest_injective (s : ℤ) : Function.Injective (shiftDest s true) :=
  (CurvatureVariance.Infra.Percolation.latticeShift ((0 : ℤ), fun _ => s)).mapEdgeSet.injective

/-- A second-type edge putatively moved to a first-type location has no donor there. -/
theorem powSave_fresh_shiftDest {n m : ℕ} {I J : Finset ℤ} {g₁ g₂ : ℤ → ℝ}
    {lag : ℝ} {ω : Config 1} {copy : Edge 1 → Option (Edge 1)}
    (hc : PowCopyTrace n m I J g₁ g₂ lag ω copy) {e : Edge 1}
    (he : ∀ x ∈ e.val, PowStrictSecond n I J g₁ g₂ lag ω x)
    (hd : ∀ x ∈ (shiftDest (-(m : ℤ)) true e).val, PowStrictFirst n I J g₁ g₂ lag ω x) :
    copy (shiftDest (-(m : ℤ)) true e) = none := by
  let d := shiftDest (-(m : ℤ)) true e
  let label := edgeLabel 0 n ω (I.image (vtx 0)) (fun x => g₁ (x.2 0))
    (J.image (vtx 0)) (fun x => g₂ (x.2 0) + lag)
  have he' : label e = false := powTransfer_label_eq false fun x hx => by
    rw [(powTransfer_offer_eq n I J g₁ g₂ g₁ lag ω x).1,
      (powTransfer_offer_eq n I J g₁ g₂ g₁ lag ω x).2]
    change famArrival n ω J (fun k => g₂ k + lag) x < famArrival n ω I g₁ x
    rw [powPatch_famArrival_add_lag]
    exact he x hx
  have hd' : label d = true := powTransfer_label_eq true fun x hx => by
    rw [(powTransfer_offer_eq n I J g₁ g₂ g₁ lag ω x).1,
      (powTransfer_offer_eq n I J g₁ g₂ g₁ lag ω x).2]
    change famArrival n ω I g₁ x < famArrival n ω J (fun k => g₂ k + lag) x
    rw [powPatch_famArrival_add_lag]
    exact hd x hx
  obtain ⟨_, _, htrace⟩ := hc
  change copy d = none
  cases hcopy : copy d with
  | none => rfl
  | some e' =>
    have hdest : d = shiftDest (-(m : ℤ)) (label e') e' := ((htrace e' d).mp hcopy).1.2
    cases hlabel : label e' with
    | false =>
      have heq : d = e' := hdest.trans (by simp only [hlabel, shiftDest, Bool.false_eq_true,
        ite_false])
      rw [← heq, hd'] at hlabel
      contradiction
    | true =>
      rw [hlabel] at hdest
      have heq : e = e' := powSave_shiftDest_injective _ hdest
      rw [← heq, he'] at hlabel
      contradiction

/-- The probability of a uniform threshold on a finite set of fresh coordinates. -/
theorem powSave_measure_fresh_bound (F : Measure ℝ≥0) (P : Measure (Config 1))
    (hP : IsIIDWeights P F) (D : Finset (Edge 1)) (v : ℝ≥0) :
    P {ξ | ∀ e ∈ D, ξ e ≤ v} = F (Iic v) ^ D.card := by
  have hset : {ξ : Config 1 | ∀ e ∈ D, ξ e ≤ v} =
      ⋂ e ∈ D, (fun ξ : Config 1 => ξ e) ⁻¹' Iic v := by
    ext ξ
    simp only [mem_ofPred_eq, mem_iInter, mem_preimage, mem_Iic]
  rw [hset, hP.1.measure_inter_preimage_eq_mul D (sets := fun _ => Iic v)
    (fun _ _ => measurableSet_Iic)]
  calc
    _ = ∏ _e ∈ D, F (Iic v) := Finset.prod_congr rfl fun e _ => by
      rw [← (hP.2 e).map_eq, Measure.map_apply_of_aemeasurable (hP.2 e).aemeasurable
        measurableSet_Iic]
    _ = _ := Finset.prod_const _

end FPPLattice
