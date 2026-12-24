/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Parabolic.FixedInterior

/-! # Fixed-domain Harnack for smooth bracket-generating systems without global bounds -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff Manifold Distributions
namespace LiYau.VectorForm.Parabolic
noncomputable section
open Subelliptic
variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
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
theorem fixed_bracket [Nontrivial X] (b : ∀ x, BracketRank Y x) (i : U ∈ 𝓝 x)
    (j : 0 < a) (l : 0 < t) (q : r < t) :
    ∃ B ∈ 𝓝 x, B ⊆ U ∧ ∃ C : ℝ, 0 < C ∧
      ∀ w, Caloric Y A w (Icc (-t) 0 ×ˢ U) →
      (∀ z ∈ Icc (-t) 0 ×ˢ U, 0 ≤ w z.1 z.2) →
      ∀ s ∈ Icc (-r) (-a), ∀ y ∈ B, ∀ z ∈ B,
        w s y + (∑ j, |horizontal (Y j) (w s) y|) ≤ C * w 0 z := by
  let _ := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  let μ : Measure X := Measure.addHaar
  let D₀ := Module.finBasis ℝ X
  obtain ⟨W,c,u,_,e⟩ := dg_extension (euclidean_accessible μ b) D₀ D₀.span_eq x
    one_pos (fun y _ => b y)
  have h : Agrees Y W (ball x 1) := fun y hy => e y (ball_subset_closedBall hy)
  obtain ⟨R,R₁,R₂⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (ball_mem_nhds x one_pos) i)
  have f := R₂.trans inter_subset_right
  have g := R₂.trans inter_subset_left
  obtain ⟨B,m,k,C,p,L⟩ := fixed_interior μ c u.rank (isCompact_closedBall _ _)
    (closedBall_mem_nhds x R₁) j l q
  refine ⟨B,m,k.trans f,C,p,fun w v n s hs y hy z hz => ?_⟩
  have a₀ := Set.prod_mono (Subset.rfl : Icc (-t) 0 ⊆ _) f
  have w' := (h.caloric (D:=Icc (-t) 0 ×ˢ closedBall x R) isOpen_ball
    (h.correction isOpen_ball) (fun _ i => g i.2) w).mpr (v.mono a₀)
  have v₀ := L w w' (fun z hz => n z (a₀ hz)) s hs y hy z hz
  rwa [h.first (g (k hy))] at v₀

end
end LiYau.VectorForm.Parabolic
