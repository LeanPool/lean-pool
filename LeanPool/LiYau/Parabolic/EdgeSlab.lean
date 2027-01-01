/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Parabolic.EdgeDelay

/-! # Control of a whole spacetime slab by the value at its upper pole -/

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

theorem slab_control {B : Set X} {d : ℝ} (k : IsCompact B) (i : B ⊆ U)
    (j : 0 < a) (p₁ : 0 < d)
    (r₁ : ∀ s ∈ Icc a t, LowerMass ν Y U B d s)
    (c : Caloric Y A w (Icc (-t) 0 ×ˢ U))
    (n : ∀ z ∈ Icc (-t) 0 ×ˢ U, 0 ≤ w z.1 z.2) (m : x ∈ B) :
    (∫ z in Icc (-t) (-a) ×ˢ B, ‖w.uncurry z‖ ∂Λ) ≤
      volume.real (Icc (-t) (-a)) * (w 0 x / d) := by
  have g : Icc (-t) (-a) ×ˢ B ⊆ Icc (-t) 0 ×ˢ U :=
    Set.prod_mono (Icc_subset_Icc_right (by linarith)) i
  have h := (c.continuous.mono g).norm.integrableOn_compact (μ:=Λ) (isCompact_Icc.prod k)
  rw [IntegrableOn,← Measure.prod_restrict] at h
  rw [← Measure.prod_restrict,integral_prod _ h,← smul_eq_mul,← setIntegral_const]
  apply setIntegral_mono_on h.integral_prod_left
    (integrableOn_const isCompact_Icc.measure_lt_top.ne) measurableSet_Icc
  intro s hs
  have L : ∀ z ∈ Icc 0 (-s) ×ˢ U, (z.1+s,z.2) ∈ Icc (-t) 0 ×ˢ U :=
    fun z hz => ⟨⟨by linarith [hz.1.1,hs.1],by linarith [hz.1.2]⟩,hz.2⟩
  have e := r₁ (-s) ⟨by linarith [hs.2],by linarith [hs.1]⟩ _ (shift c s L)
    (fun z hz => n _ (L z hz)) _ m
  simp only [zero_add,neg_add_cancel] at e
  rw [le_div_iff₀ p₁,mul_comm]
  refine le_trans (le_of_eq ?_) e
  congr 1
  apply setIntegral_congr_fun k.measurableSet
  intro y hy
  exact Real.norm_of_nonneg (n (s,y) (g ⟨hs,hy⟩))

end
end LiYau.VectorForm.Parabolic
