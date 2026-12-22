/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Parabolic.Edge

/-! # Recovering local mass by parabolic comparison -/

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

omit [ν.IsAddHaarMeasure] in
theorem edge_mass [IsLocallyFiniteMeasure ν] {D₀ : ℝ} (j : 0 < t) (u : IsCompact U) (i : x ∈ U)
    (d : 0 < D₀) (c : Caloric Y A w (Icc 0 t ×ˢ U))
    (n : ∀ z ∈ Icc 0 t ×ˢ U, 0 ≤ w z.1 z.2)
    (q : Continuous f) (k : HasCompactSupport f) (v : ∀ y, 0 ≤ f y)
    (g : ∀ y ∈ U, f y ≤ w 0 y)
    (a : ∀ y ∈ tsupport f, 2 * D₀ ≤ p t x y)
    (b : ∀ s ∈ Ioc 0 t, ∀ z ∈ U, z ∉ _root_.interior U → ∀ y ∈ tsupport f, p s z y ≤ D₀)
    (h : SmoothKernel J p) (e : Continuous (start p ν f).uncurry)
    (l : Caloric Y A (start p ν f) (Ioi 0 ×ˢ univ)) :
    D₀ * (∫ y, f y ∂ν) ≤ w t x := by
  let M := D₀ * (∫ y, f y ∂ν)
  have m : 0 ≤ M := mul_nonneg d.le (integral_nonneg v)
  have r : Integrable f ν := q.integrable_of_hasCompactSupport k
  have P (s : ℝ) (hs : 0 < s) (z : X) : Integrable (fun y => p s z y * f y) ν :=
    ((show Continuous (p s z) from continuous_iff_continuousAt.mpr fun y =>
      (h.rows z s hs y).space.continuousAt).mul q).integrable_of_hasCompactSupport k.mul_left
  have o : 2*D₀ * (∫ y, f y ∂ν) ≤ start p ν f t x := by
    rw [start,ite_eq_left j,← integral_const_mul]
    apply integral_mono (r.const_mul _) (P t j x)
    intro y
    by_cases z : y ∈ tsupport f
    · exact mul_le_mul_of_nonneg_right (a y z) (v y)
    simp [image_eq_zero_of_notMem_tsupport z]
  have B (s) (hs : s ∈ Ioc 0 t) (z) (hz : z ∈ U) (y : z ∉ _root_.interior U) :
      start p ν f s z ≤ M := by
    unfold M
    rw [start,ite_eq_left hs.1,← integral_const_mul]
    apply integral_mono (P s hs.1 z) (r.const_mul _)
    intro w
    by_cases i : w ∈ tsupport f
    · exact mul_le_mul_of_nonneg_right (b s hs z hz y w i) (v w)
    simp [image_eq_zero_of_notMem_tsupport i]
  have G := compare_max (w:=fun s z => start p ν f s z + (-1)*w s z) u j
    (e.continuousOn.add (continuousOn_const.mul c.continuous))
    ((l.mono (Set.prod_mono (show Ioc 0 t ⊆ Ioi 0 from fun _ v => v.1) (subset_univ _))).linear
      (c.mono (Set.prod_mono Ioc_subset_Icc_self interior_subset)) (-1)) (M:=M)
    (fun y hy => by simp [start]; linarith [g y hy]) m (fun s hs z hz hy => by
      linarith [B s hs z hz hy,n (s,z) ⟨Ioc_subset_Icc_self hs,hz⟩]) i
  unfold M at G
  linarith

end
end LiYau.VectorForm.Parabolic
