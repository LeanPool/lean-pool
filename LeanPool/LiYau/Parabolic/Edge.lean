/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Parabolic.Comparison

/-! # Comparison of caloric functions with the global heat evolution -/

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
  [FiniteDimensional ℝ X] [Fintype ι]
local notation "F" => 𝓓_{K}(ℝ × X, ℝ)
local notation "δ" => Subelliptic.diff
variable {O : Set (ℝ × X)} {w : ℝ → X → ℝ}
variable [MeasurableSpace X] [BorelSpace X] {ν : Measure X} [ν.IsAddHaarMeasure]
local notation "Λ" => Measure.prod (volume : Measure ℝ) ν
variable {p : ℝ → X → X → ℝ}
variable {x : X} {t a r R : ℝ} {U : Set X} {f : X → ℝ}
local notation "A" => euclideanCorrection Y

/-- The heat average at positive time, extended by the original datum at time zero. -/
def start (p : ℝ → X → X → ℝ) (ν : Measure X) (f : X → ℝ) (s : ℝ) (z : X) :=
  if 0 < s then ∫ y, p s z y * f y ∂ν else f z

omit [ν.IsAddHaarMeasure] [BorelSpace X] in
theorem start_heat (c : Caloric Y A (fun s z => ∫ y, p s z y * f y ∂ν) (Ioi 0 ×ˢ univ)) :
    Caloric Y A (start p ν f) (Ioi 0 ×ˢ univ) := by
  intro z i
  filter_upwards [c z i,(continuous_fst.tendsto z).eventually (lt_mem_nhds
    (show 0 < z.1 from i.1))] with u hu j
  have e : (start p ν f).uncurry =ᶠ[𝓝 u]
      (fun z : D => ∫ y, p z.1 z.2 y * f y ∂ν) := by
    filter_upwards [(continuous_fst.tendsto u).eventually (lt_mem_nhds j)] with q h
    exact ite_eq_left h
  have a : (fun r => start p ν f r u.2) =ᶠ[𝓝 u.1]
      (fun s => ∫ y, p s u.2 y * f y ∂ν) := by
    filter_upwards [lt_mem_nhds j] with s h
    exact ite_eq_left h
  refine ⟨hu.1.congr_of_eventuallyEq e,?_⟩
  rw [dt,a.deriv_eq,show start p ν f u.1 = fun x => ∫ y, p u.1 x y * f y ∂ν from
    funext fun _ => ite_eq_left j]
  exact hu.2

omit [ν.IsAddHaarMeasure] [BorelSpace X] in
theorem start_continuous (c : Caloric Y A (fun s z => ∫ y, p s z y * f y ∂ν) (Ioi 0 ×ˢ univ))
    (d : Continuous f) {C : ℝ} (g : 0 < C)
    (l : ∀ s > 0, ∀ x, |(∫ y, p s x y * f y ∂ν) - f x| ≤ C * s) :
    Continuous (start p ν f).uncurry := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨s,y⟩
  rcases lt_trichotomy s 0 with i|i|i
  · apply (d.comp continuous_snd).continuousAt.congr
    filter_upwards [(continuous_fst.tendsto (s,y)).eventually (gt_mem_nhds i)] with q h
    exact (ite_eq_right (not_lt.mpr (le_of_lt h))).symm
  · subst s
    have e : Tendsto (fun z : D => start p ν f z.1 z.2 - f z.2) (𝓝 (0,y)) (𝓝 0) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
        (g:=fun z : D => C * |z.1|) ?_ ?_
      · filter_upwards with z
        rw [sub_zero,Real.norm_eq_abs]
        by_cases j : 0 < z.1
        · rw [start,ite_eq_left j,abs_of_pos j]
          exact l _ j _
        simp [start,j,mul_nonneg g.le (abs_nonneg z.1)]
      · simpa using (continuous_fst.abs.const_mul C).tendsto (0,y)
    have a := e.add ((d.comp continuous_snd).tendsto (0,y))
    simpa [ContinuousAt,Function.uncurry,Function.comp_def,start] using! a
  exact ((start_heat c) (s,y) ⟨i,trivial⟩).self_of_nhds.1.continuousAt

end
end LiYau.VectorForm.Parabolic
