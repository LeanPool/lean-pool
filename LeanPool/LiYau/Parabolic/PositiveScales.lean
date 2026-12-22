/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Parabolic.FixedRange

/-! # The interior estimate on compact sets of centers and positive scales -/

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

local notation "δ" => Subelliptic.diff
variable {O : Set (ℝ × X)} {w : ℝ → X → ℝ}
variable [MeasurableSpace X] [BorelSpace X] {ν : Measure X} [ν.IsAddHaarMeasure]
local notation "Λ" => Measure.prod (volume : Measure ℝ) ν
variable {p : ℝ → X → X → ℝ}
variable {x : X} {t a r R : ℝ} {U : Set X} {f : X → ℝ}
local notation "A" => euclideanCorrection Y

omit [MeasurableSpace X] [BorelSpace X] in
theorem ScaleBound.mono {C C' : ℝ} (j : ScaleBound Y x R C) (p : 0 < R) (i : C ≤ C') :
    ScaleBound Y x R C' := by
  intro t w c n s hs
  have d : 0 ≤ w t x := n (t,x) ⟨⟨sub_le_self _ (sq_nonneg _),le_rfl⟩,by
    change duration Y x x ≤ 2*R
    have r := Travel.lower (Travel.refl Y x)
    exact r.trans (by positivity)⟩
  exact (j t w c n s hs).trans (mul_le_mul_of_nonneg_right i d)

omit [MeasurableSpace X] [BorelSpace X] in
theorem positive_scales [Nontrivial X] (b : ∀ x, BracketRank Y x)
    {G : Set (X × ℝ)} (k : IsCompact G) (l : ∀ z ∈ G, 0 < z.2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ z ∈ G, ScaleBound Y z.1 z.2 C := by
  suffices H : ∃ C : ℝ, 1 ≤ C ∧ ∀ z ∈ G, 0 < z.2 ∧ ScaleBound Y z.1 z.2 C by
    obtain ⟨C,c,d⟩ := H
    exact ⟨C,c,fun z j => (d z j).2⟩
  apply k.induction_on (p:=fun L => ∃ C : ℝ, 1 ≤ C ∧ ∀ z ∈ L, 0 < z.2 ∧ ScaleBound Y z.1 z.2 C)
    (by exact ⟨1,le_rfl,by simp⟩)
  · rintro s t i ⟨C,c,d⟩
    exact ⟨C,c,fun z j => d z (i j)⟩
  · rintro s t ⟨C,c,d⟩ ⟨M,m,g⟩
    refine ⟨max C M,c.trans (le_max_left _ _),fun z j => ?_⟩
    rcases j with i|i
    · exact ⟨(d z i).1,(d z i).2.mono (d z i).1 (le_max_left _ _)⟩
    · exact ⟨(g z i).1,(g z i).2.mono (g z i).1 (le_max_right _ _)⟩
  rintro ⟨x,R⟩ h
  have p : 0 < R := l _ h
  let a := 3*R/4
  have r : 0 < a := by unfold a; positivity
  obtain ⟨C,c,g⟩ := comparable b x r
  obtain ⟨W,w,o,i⟩ := _root_.mem_nhds_iff.mp g
  have e : R ∈ Ioo a (2*a) := by constructor <;> unfold a <;> linarith
  refine ⟨W ×ˢ Ioo a (2*a),mem_nhdsWithin_of_mem_nhds
    ((o.prod isOpen_Ioo).mem_nhds ⟨i,e⟩),max C 1,le_max_right _ _,?_⟩
  intro z hz
  have v := r.trans hz.2.1
  exact ⟨v,(w hz.1 _ (Ioo_subset_Icc_self hz.2)).mono v (le_max_left _ _)⟩

end
end LiYau.VectorForm.Parabolic
