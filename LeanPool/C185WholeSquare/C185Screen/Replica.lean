/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Collar.Coupling
public import LeanPool.C185WholeSquare.C185Square.Field
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Replica law

Define the pair measure with a shared buffer and compute its marginals.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace C185Screen
variable {Ω W : Type*} [MeasurableSpace Ω] [Fintype W]
/-- The preimage of an individual output. -/
def fiber (f : Ω → W) (w : W) : Set Ω := f ⁻¹' {w}
/-- Replica pair measure formed from products of restrictions to common buffer fibers. -/
def joint (P : Measure Ω) (f : Ω → W) : Measure (Ω × Ω) := by
  classical exact ∑ w, ENNReal.ofReal (P.real (fiber f w))⁻¹ •
    ((P.restrict (fiber f w)).prod (P.restrict (fiber f w)))
variable (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → W)
variable (hf : ∀ w, MeasurableSet (fiber f w))
private theorem weight_mul (U E : Set Ω) (h : U ⊆ E) :
    (P.real E)⁻¹ * (P.real U * P.real E) = P.real U := by
  by_cases hz : P.real E = 0
  · have hu := measureReal_mono (μ := P) h
    have hn : 0 ≤ P.real U := measureReal_nonneg
    simp [hz,show P.real U = 0 by linarith]
  · field_simp
instance joint_finite : IsFiniteMeasure (joint P f) := by
  constructor
  simp only [joint,sum_apply,smul_apply,smul_eq_mul]
  exact ENNReal.sum_lt_top.mpr fun _ _ =>
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem joint_event (S : Set (Ω × Ω)) (hS : MeasurableSet S) :
    (joint P f).real S = ∑ w, (P.real (fiber f w))⁻¹ *
      (P.prod P).real (S ∩ (fiber f w ×ˢ fiber f w)) := by
  classical
  simp only [joint,measureReal_def,sum_apply,smul_apply,
    smul_eq_mul,ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (measure_ne_top _ _)), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr ENNReal.toReal_nonneg),
    Measure.prod_restrict,Measure.restrict_apply hS]
theorem joint_rect (A B : Set Ω) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (joint P f).real (A ×ˢ B) = ∑ w, (P.real (fiber f w))⁻¹ *
      (P.real (A ∩ fiber f w) * P.real (B ∩ fiber f w)) := by
  rw [joint_event P f _ (hA.prod hB)]
  simp only [prod_inter_prod,measureReal_prod_prod]
include hf in
private theorem partition (A : Set Ω) :
    (∑ w, P.real (A ∩ fiber f w)) = P.real A := by
  have h := sum_measureReal_preimage_singleton
    (μ := P.restrict A) Finset.univ (f := f) (fun w _ => hf w)
  change (∑ w, (P.restrict A).real (fiber f w)) = _ at h
  simpa only [measureReal_restrict_apply (hf _),inter_comm,Finset.coe_univ,
    preimage_univ,measureReal_restrict_apply_univ] using h

include hf in
theorem replica_marginals (A : Set Ω) (hA : MeasurableSet A) :
    (joint P f).real (A ×ˢ univ) = P.real A ∧ (joint P f).real (univ ×ˢ A) = P.real A := by
  rw [joint_rect P f A univ hA MeasurableSet.univ,joint_rect P f univ A MeasurableSet.univ hA]
  simp only [univ_inter]
  constructor
  · simpa only [weight_mul P _ _ inter_subset_right] using partition P f hf A
  · rw [← partition P f hf A]
    exact Finset.sum_congr rfl fun w _ => by
      rw [mul_comm (P.real (fiber f w)), weight_mul P _ _ inter_subset_right]

end C185Screen
