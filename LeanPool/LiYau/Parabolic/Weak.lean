/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Parabolic.Bracket

/-! # The real adjoint on bundled space-time tests -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff Manifold Distributions
namespace LiYau.VectorForm.Parabolic
noncomputable section
open Subelliptic
variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "D" => ℝ × X
local notation "J" => 𝓘(ℝ,X)
local notation "S" => 𝓘(ℝ,ℝ)
local notation "Q" => ModelWithCorners.prod S J
variable {Y : ι → Field 𝓘(ℝ, X) X} {K : TopologicalSpace.Compacts (ℝ × X)}
  [FiniteDimensional ℝ X]
variable [Fintype ι] [MeasurableSpace X] [BorelSpace X]
  {ν : Measure X} [ν.IsAddHaarMeasure] {w : ℝ → X → ℝ} {T : ℝ} {U : Set X}
local notation "Λ" => (Measure.prod (volume : Measure ℝ) ν)

/-- The smooth correction coefficient pulled back from space to space-time. -/
def correction (Y : ι → Field J X) (j : ι) : Coeff (D) :=
  ⟨fun z => euclideanCorrection Y j z.2,(euclideanCorrection_smooth Y j).comp contDiff_snd⟩

omit [MeasurableSpace X] [BorelSpace X] in
theorem test_real (Y : ι → Field J X) (f : 𝓓_{K}(ℝ × X, ℝ)) (z : D) :
    adjointTest Y (euclideanCorrection Y) (Function.curry f) z =
      Localizer.adj temporal (spatial Y) (correction Y) f z := by
  rw [adjointTest,along_time f.contDiff,Localizer.adj]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have a : horizontal (Y i) (Function.curry f z.1) =
      fun x => Subelliptic.diff (spatial Y i) f (z.1,x) :=
    funext fun x => along_space (Y i) f.contDiff (z.1,x)
  rw [a,along_space (Y i) (Subelliptic.diff (spatial Y i) f).contDiff]
  rfl

omit [BorelSpace X] [ν.IsAddHaarMeasure] in
theorem weak (p : ChartEquation ν Y T U w) (j : (K : Set (D)) ⊆ Ioo 0 T ×ˢ U) :
    Localizer.Weak K Λ w.uncurry temporal (spatial Y) (correction Y) := by
  intro f
  have d : ContMDiff Q S ∞ (f : (D) → ℝ) := by
    intro z
    have m : ContMDiffAt Q 𝓘(ℝ,ℝ × X) ∞ id z :=
      (contMDiffAt_prod_module_iff _).mpr ⟨contMDiffAt_fst,contMDiffAt_snd⟩
    exact (contMDiffAt_iff_contDiffAt.mpr f.contDiff.contDiffAt).comp z m
  have t := (p.2 (Function.curry f) d f.hasCompactSupport (f.tsupport_subset.trans j)).2
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (K : Set (D))) (fun z i => by
    rw [Pi.mul_apply,Function.notMem_support.mp (mt (fun h => f.tsupport_subset
      (adjoint_support h)) i),zero_mul])] at t
  simpa only [Pi.mul_apply,test_real,mul_comm] using t
end
end LiYau.VectorForm.Parabolic
