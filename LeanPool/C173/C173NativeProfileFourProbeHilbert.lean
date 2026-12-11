/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileFourProbeWickInjection
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Ring

/-! # Measured Gaussian probe product gives a bounded L² pairing -/
@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory RealInnerProductSpace
namespace C173.Call47

open C173.SpringBridge

private theorem product_occurrence_sq {J : Type} (r : J → ℝ) (l : List J) :
    C173.Call29.occurrenceProduct r l ^ 2 =
      C173.Call29.occurrenceProduct r (l.flatMap fun i ↦ [i,i]) := by
  induction l with
  | nil => simp [C173.Call29.occurrenceProduct]
  | cons i l ih =>
    simp only [List.flatMap_cons,List.cons_append,List.nil_append,C173.Call29.occurrenceProduct]
    rw [← ih]
    ring

/-- The product of actual selected centered Gaussian probe coordinates
is square-integrable; repeated probe labels are allowed and no
independence or extra moments are assumed. -/
theorem nativeProfile_measured_probe_product_memLp {Ω : Type*} {J : Type}
    [MeasurableSpace Ω] [Fintype J] [DecidableEq J] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ J} {C : Matrix J J ℝ} (hC : C.PosSemidef)
    (hX : HasLaw X (multivariateGaussian 0 C) P) (x : List J) :
    MemLp (fun w ↦ C173.Call29.occurrenceProduct (fun j ↦ X w j) x) 2 P := by
  have hi := (actual_spring_gaussian_occurrence hC hX x).1
  have hs := (actual_spring_gaussian_occurrence hC hX (x.flatMap fun i ↦ [i,i])).1
  exact (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).2
    (hs.congr (Eventually.of_forall fun w ↦ (product_occurrence_sq (fun j ↦ X w j) x).symm))

/-- A square-integrable measured witness is a continuous linear functional
in the original real Hellinger tangent space. -/
def nativeProfileWitnessFunctional {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {W : Y → ℝ} (hW : MemLp W 2 ν) : Lp ℝ 2 ν →L[ℝ] ℝ :=
  innerSL ℝ (hW.toLp W)

/-- The L² functional is the actual integral with the measured witness on
the same probability space. This is the terminal bridge from the
four-probe pairing to the positive residual consumer. -/
theorem nativeProfile_witness_functional_integral {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {W : Y → ℝ} (hW : MemLp W 2 ν) (f : Lp ℝ 2 ν) :
    nativeProfileWitnessFunctional hW f = ∫ y, W y*f y ∂ν := by
  change inner ℝ (hW.toLp W) f = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hW.coeFn_toLp] with y hy
  rw [hy]
  simp only [RCLike.inner_apply,conj_trivial]
  exact mul_comm _ _

end C173.Call47
