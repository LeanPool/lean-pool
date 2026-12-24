/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Parabolic.EdgeBounds

/-! # Smooth localization of initial data for comparison -/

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

omit [MeasurableSpace X] [BorelSpace X] in
theorem edge_cut (j : 0 < t)
    (c : Caloric Y A w (Icc 0 t ×ˢ U))
    (n : ∀ z ∈ Icc 0 t ×ˢ U, 0 ≤ w z.1 z.2)
    {B : Set X} (k : IsCompact B) {W : Set X} (v : IsOpen W) (l : W ⊆ U) (i : B ⊆ W) :
    ∃ f : X → ℝ, CMDiff ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ W ∧
      (∀ y, 0 ≤ f y) ∧ (∀ y ∈ U, f y ≤ w 0 y) ∧ EqOn f (w 0) B := by
  obtain ⟨χ,d,g,p,q,r⟩ := bump J k v i
  have a (y : X) (m : y ∈ W) : CMDiffAt ∞ (w 0) y :=
    (c.joint (t:=0) (x:=y) ⟨left_mem_Icc.mpr j.le,l m⟩).space
  have h (y : X) (m : y ∈ U) : 0 ≤ w 0 y := n (0,y) ⟨left_mem_Icc.mpr j.le,m⟩
  refine ⟨χ*w 0,?_,g.mul_right,tsupport_mul_subset_left.trans p,?_,?_,?_⟩
  · intro y
    by_cases m : y ∈ tsupport χ
    · exact (d y).mul (a y (p m))
    apply (contMDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp m] with z hz
    simp [show χ z = 0 from hz]
  · intro y
    by_cases m : y ∈ tsupport χ
    · exact mul_nonneg (q y).1 (h y (l (p m)))
    simp [image_eq_zero_of_notMem_tsupport m]
  · exact fun y m => mul_le_of_le_one_left (h y m) (q y).2
  intro y m
  rw [Pi.mul_apply,show χ y = 1 from (r y m).self_of_nhds,one_mul]

end
end LiYau.VectorForm.Parabolic
