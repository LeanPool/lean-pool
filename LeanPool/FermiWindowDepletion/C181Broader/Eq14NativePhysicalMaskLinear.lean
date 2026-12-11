/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14NativePhysicalTrialCut
import all LeanPool.FermiWindowDepletion.C181Broader.Eq14PhysicalKernelExactHSEnergy

/-! # Eq14 Native Physical Mask Linear -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal

namespace C181Broader

/-- The native physical indicator mask respects addition in the full-plane L² space. -/
theorem eq14PhysicalCut_add {d : ℕ} (S : Set (PhysicalSpace d)) (hS : MeasurableSet S)
    (u v : PhysicalL2 d) :
    eq14PhysicalCut S hS (u + v) = eq14PhysicalCut S hS u + eq14PhysicalCut S hS v := by
  apply Lp.ext
  filter_upwards [eq14PhysicalCut_rep S hS (u + v), eq14PhysicalCut_rep S hS u,
    eq14PhysicalCut_rep S hS v, Lp.coeFn_add u v,
    Lp.coeFn_add (eq14PhysicalCut S hS u) (eq14PhysicalCut S hS v)] with x h hx hy ha hb
  rw [h, hb, Pi.add_apply, hx, hy]
  by_cases ht : x ∈ S
  · rw [indicator_of_mem ht, indicator_of_mem ht, indicator_of_mem ht, ha, Pi.add_apply]
  · simp only [indicator_of_notMem ht, add_zero]

/-- Finite sums commute with the true physical indicator mask. -/
theorem eq14PhysicalCut_sum {d : ℕ} {I : Type*} (S : Set (PhysicalSpace d))
    (hS : MeasurableSet S) (J : Finset I) (u : I → PhysicalL2 d) :
    eq14PhysicalCut S hS (∑ i ∈ J, u i) = ∑ i ∈ J, eq14PhysicalCut S hS (u i) := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    apply Lp.ext
    filter_upwards [eq14PhysicalCut_rep S hS (0 : PhysicalL2 d),
      Lp.coeFn_zero ℂ 2 (volume : Measure (PhysicalSpace d))] with x hx hz
    change ((0 : PhysicalL2 d) x) = 0 at hz
    rw [hx, hz]
    by_cases hs : x ∈ S
    · rw [indicator_of_mem hs, hz]
    · rw [indicator_of_notMem hs]
  | insert a J ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, eq14PhysicalCut_add, ih]

/-- A physical cut cannot increase full-plane squared norm, for the same
Euclidean Haar measure as the verified native kernel and Gram. -/
theorem eq14PhysicalCut_sq_contract {d : ℕ} (S : Set (PhysicalSpace d)) (hS : MeasurableSet S)
    (u : PhysicalL2 d) : ‖eq14PhysicalCut S hS u‖^2 ≤ ‖u‖^2 := by
  have hInt : Integrable (fun x => ‖u x‖^2) (volume : Measure (PhysicalSpace d)) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).1 (Lp.memLp u)
  apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg ‖u‖)).mp
  rw [eq14PhysicalCut_norm_sq_lintegral, eq14_norm_sq_L2,
    ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun x => sq_nonneg ‖u x‖)]
  exact lintegral_mono' Measure.restrict_le_self le_rfl

end C181Broader
