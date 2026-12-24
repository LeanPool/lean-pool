/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Parabolic.EdgeMass

/-! # A uniform separation of center and boundary heat kernel values -/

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

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem core_bound (h : SmoothKernel J p) (x : X) (j : 0 < a) {d : ℝ}
    (z : ∀ s ∈ Icc a r, 2 * d < p s x x) :
    ∃ B ∈ 𝓝 x, ∀ s ∈ Icc a r, ∀ y ∈ B, ∀ w ∈ B, 2*d ≤ p s y w := by
  let G := {q : ℝ × X × X | 0 < q.1 ∧ 2*d < p q.1 q.2.1 q.2.2}
  have o : IsOpen G := by
    refine isOpen_iff_mem_nhds.mpr fun q i => ?_
    exact inter_mem ((continuous_fst.tendsto q).eventually (lt_mem_nhds i.1))
      ((h _ i.1 q.2.1 q.2.2).continuousAt.eventually (lt_mem_nhds i.2))
  have g : Icc a r ×ˢ {(x,x)} ⊆ G := by
    rintro ⟨s,w⟩ ⟨i,(rfl : w = (x,x))⟩
    exact ⟨j.trans_le i.1,z s i⟩
  obtain ⟨S₁,T,_,u,c,b,k⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton o g
  obtain ⟨V,v,W,w,i⟩ := mem_nhds_prod_iff.mp (u.mem_nhds (b (mem_singleton _)))
  exact ⟨V ∩ W,inter_mem v w,fun s hs y hy w hw =>
    (show (s,y,w) ∈ G from k ⟨c hs,i ⟨hy.1,hw.2⟩⟩).2.le⟩

theorem edge_bounds (b : ∀ x, BracketRank Y x) (m : SlabMass ν p) (e : Pole ν Y p)
    (h : SmoothKernel J p) (v : ∀ t > 0, ∀ x y, 0 < p t x y)
    (l : ∀ s t : ℝ, 0 < t → t < s → ∀ x, p s x x ≤ p t x x)
    (i : U ∈ 𝓝 x) :
    ∃ d r : ℝ, 0 < d ∧ 0 < r ∧ ∃ B ∈ 𝓝 x,
      (∀ s ∈ Ioc 0 r, ∀ z ∉ _root_.interior U, ∀ y ∈ B, p s z y ≤ d) ∧
      ∀ a > 0, ∃ W ∈ 𝓝 x, ∀ s ∈ Icc a r, ∀ y ∈ W, ∀ w ∈ W, 2*d ≤ p s y w := by
  obtain ⟨R,j,k⟩ := nhds_basis_closedBall.mem_iff.mp
    (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr i))
  obtain ⟨C,c,q⟩ := pole_flat b m e h isOpen_interior.isClosed_compl (isCompact_closedBall x R)
    (disjoint_left.mpr fun _ hy hz => hz (k hy)) 0 1
  let d := p 2 x x / 4
  have g := v 2 (by norm_num) x x
  have t : 0 < d := by unfold d; positivity
  let r := min 1 (d/C)
  refine ⟨d,r,t,by unfold r; positivity,closedBall x R,closedBall_mem_nhds x j,?_,?_⟩
  · intro s hs z hz y hy
    have H := q z hz s ⟨hs.1.le,hs.2.trans (min_le_left _ _)⟩ y hy
    rw [norm_iteratedFDeriv_zero,causal,ite_eq_left hs.1,pow_one,Real.norm_eq_abs] at H
    exact ((le_abs_self _).trans H).trans
      (by rw [mul_comm]; exact (le_div_iff₀ c).mp (hs.2.trans (min_le_right _ _)))
  intro a ha
  apply core_bound h x ha
  intro s hs
  have L := l 2 s (ha.trans_le hs.1) (by linarith [hs.2.trans (min_le_left 1 (d/C))]) x
  unfold d
  linarith

end
end LiYau.VectorForm.Parabolic
