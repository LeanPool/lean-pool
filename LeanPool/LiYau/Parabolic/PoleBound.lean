/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Parabolic.OffPole

/-! # Uniform bounds for all spacetime derivatives away from the pole -/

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
variable (b : ∀ x, BracketRank Y x) (m : SlabMass ν p) (e : Pole ν Y p) (h : SmoothKernel 𝓘(ℝ, X) p)
include b m e h

theorem pole_bound {A U : Set X} (a : IsClosed A) (u : IsCompact U) (l : Disjoint U A)
    (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ A, ∀ t ∈ Icc (0:ℝ) 1, ∀ y ∈ U,
      ‖iteratedFDeriv ℝ n (causal p x) (t,y)‖ ≤ C := by
  let R := Ioo (-1:ℝ) 2 ×ˢ Aᶜ
  have o : IsOpen R := isOpen_Ioo.prod a.isOpen_compl
  have i : Icc (0:ℝ) 1 ×ˢ U ⊆ R :=
    Set.prod_mono (Icc_subset_Ioo (by norm_num) (by norm_num)) (disjoint_left.mp l)
  obtain ⟨C,c,d⟩ := Localizer.interior_jet o (T:=temporal) (X:=spatial Y)
    (fun _ _ => rank fun z _ => b _) Λ (correction Y) (isCompact_Icc.prod u) i n
  refine ⟨C * (2 - -1),by positivity,?_⟩
  intro x j t k y r
  have w : (0,x) ∉ R := fun v => v.2 j
  have s : R ⊆ Icc (-1:ℝ) 2 ×ˢ (univ : Set X) := Set.prod_mono Ioo_subset_Icc_self (subset_univ _)
  have g := m x (-1) 2 (by norm_num)
  have q : ContinuousOn (causal p x) R := fun z v =>
    (off_pole b m e h x o w z v).continuousAt.continuousWithinAt
  refine (d _ (g.1.mono_set s) q (fun L j => e.weak (mt (@j _) w)) (t,y) ⟨k,r⟩).trans ?_
  exact mul_le_mul_of_nonneg_left ((setIntegral_mono_set g.1.norm
    (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun _ i => s i)).trans g.2) c.le

end
end LiYau.VectorForm.Parabolic
