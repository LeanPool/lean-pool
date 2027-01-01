/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Parabolic.EdgeSlab

/-! # Interior Harnack and gradient estimates at fixed spatial and temporal scales -/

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

theorem fixed_interior (ν : Measure X) [ν.IsAddHaarMeasure] [Nontrivial X]
    (c : BoundedSystem Y) (b : ∀ x, BracketRank Y x) (u : IsCompact U) (i : U ∈ 𝓝 x)
    (j : 0 < a) (l : 0 < t) (q : r < t) :
    ∃ B ∈ 𝓝 x, B ⊆ U ∧ ∃ C : ℝ, 0 < C ∧
      ∀ w, Caloric Y A w (Icc (-t) 0 ×ˢ U) →
      (∀ z ∈ Icc (-t) 0 ×ˢ U, 0 ≤ w z.1 z.2) →
      ∀ s ∈ Icc (-r) (-a), ∀ y ∈ B, ∀ z ∈ B,
        w s y + (∑ j, |horizontal (Y j) (w s) y|) ≤ C * w 0 z := by
  obtain ⟨B,m,k,v,d,p₁,g⟩ := lower_delay ν c b u i (half_pos j) l
  obtain ⟨R,R₁,R₂⟩ := nhds_basis_closedBall.mem_iff.mp
    (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr m))
  let G := Ioo (-t) (-(a/2)) ×ˢ _root_.interior B
  have o : IsOpen G := isOpen_Ioo.prod isOpen_interior
  have L : Icc (-r) (-a) ×ˢ closedBall x R ⊆ G :=
    Set.prod_mono (Icc_subset_Ioo (by linarith) (by linarith)) R₂
  obtain ⟨C,p,h⟩ := interior_gradient (Measure.prod (volume : Measure ℝ) ν) o (fun z _ => b z.2)
    (isCompact_Icc.prod (isCompact_closedBall _ _)) L
  let M := volume.real (Icc (-t) (-(a/2)))
  have P : 0 ≤ M := measureReal_nonneg
  have E := R₂.trans interior_subset
  refine ⟨_,closedBall_mem_nhds x R₁,E.trans v,C*M/d+1,by positivity,?_⟩
  intro w H N s hs y hy z hz
  have W := slab_control k v (half_pos j) p₁ g H N (E hz)
  have f : G ⊆ Icc (-t) (-(a/2)) ×ˢ B := Set.prod_mono Ioo_subset_Icc_self interior_subset
  have D₀ : Icc (-t) (-(a/2)) ×ˢ B ⊆ Icc (-t) 0 ×ˢ U :=
    Set.prod_mono (Icc_subset_Icc_right (by linarith)) v
  have J₀ := (H.continuous.mono D₀).integrableOn_compact (μ:=Measure.prod (volume : Measure ℝ) ν)
    (isCompact_Icc.prod k)
  have e := h w (H.mono (f.trans D₀)) (J₀.mono_set f) (s,y) ⟨hs,hy⟩
  have T₀ := (setIntegral_mono_set J₀.norm (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall fun _ j => f j)).trans W
  have Z : 0 ≤ w 0 z := N (0,z) ⟨right_mem_Icc.mpr (by linarith),v (E hz)⟩
  refine (add_le_add_left (le_abs_self (w s y)) _).trans (e.trans
    ((mul_le_mul_of_nonneg_left T₀ p.le).trans ?_))
  change C * (M * (w 0 z / d)) ≤ _
  rw [add_mul,one_mul]
  exact le_add_of_le_of_nonneg (by apply le_of_eq; ring) Z

end
end LiYau.VectorForm.Parabolic
