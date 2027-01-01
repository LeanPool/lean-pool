/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Parabolic.EdgeCut

/-! # Lower mass estimates for every short delay in a closed positive interval -/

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

/-- A lower bound on a nonnegative caloric function in terms of its initial integral on the
smaller set. -/
def LowerMass (ν : Measure X) (Y : ι → Field 𝓘(ℝ, X) X) (U B : Set X) (d t : ℝ) :=
  ∀ w : ℝ → X → ℝ, Caloric Y (euclideanCorrection Y) w (Icc 0 t ×ˢ U) →
    (∀ z ∈ Icc 0 t ×ˢ U, 0 ≤ w z.1 z.2) →
    ∀ x ∈ B, d * (∫ y in B, w 0 y ∂ν) ≤ w t x

theorem short_lower (ν : Measure X) [ν.IsAddHaarMeasure] [Nontrivial X]
    (c : BoundedSystem Y) (b : ∀ x, BracketRank Y x) (u : IsCompact U) (i : U ∈ 𝓝 x) :
    ∃ d r : ℝ, 0 < d ∧ 0 < r ∧ ∀ a > 0, ∃ B ∈ 𝓝 x, IsCompact B ∧ B ⊆ U ∧
      ∀ t ∈ Icc a r, LowerMass ν Y U B d t := by
  obtain ⟨p,h,v,_,m,e,g,l,P,_⟩ := bounded_evolution ν c b
  obtain ⟨d,r,j,k,H,o,Z,Q₁⟩ := edge_bounds b m e h v l i
  refine ⟨d,r,j,k,fun a p₁ => ?_⟩
  obtain ⟨W,n,s⟩ := Q₁ a p₁
  obtain ⟨G,y,L₀,z⟩ := _root_.mem_nhds_iff.mp (inter_mem (inter_mem o n) i)
  obtain ⟨R,R₁,R₂⟩ := nhds_basis_closedBall.mem_iff.mp (L₀.mem_nhds z)
  have f : G ⊆ U := y.trans inter_subset_right
  have B := R₂.trans f
  refine ⟨closedBall x R,closedBall_mem_nhds x R₁,isCompact_closedBall _ _,B,?_⟩
  intro t ht w q N x₁ x₂
  have t₀ := p₁.trans_le ht.1
  obtain ⟨F₀,C,D₀,T₀,F₁,F₂,F₃⟩ := edge_cut t₀ q N (isCompact_closedBall _ _) L₀ f R₂
  obtain ⟨M,m₁,m₂⟩ := g _ C D₀
  have J₀ := edge_mass t₀ u (B x₂) j q N C.continuous D₀ F₁ F₂
    (fun z hz => s t ht x₁ (y (R₂ x₂)).1.2 z (y (T₀ hz)).1.2)
    (fun s i z _ a y' h' => Z s ⟨i.1,i.2.trans ht.2⟩ z a y' (y (T₀ h')).1.1)
    h (start_continuous (P _ C D₀) C.continuous m₁ m₂) (start_heat (P _ C D₀))
  rw [← setIntegral_congr_fun measurableSet_closedBall F₃]
  exact (mul_le_mul_of_nonneg_left (setIntegral_le_integral
    (C.continuous.integrable_of_hasCompactSupport D₀) (Eventually.of_forall F₁)) j.le).trans J₀

end
end LiYau.VectorForm.Parabolic
