/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Varying.Core

/-! # Uniform local heat comparison for short positive delays -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Distributions ContDiff Manifold
namespace LiYau.Varying
noncomputable section
open VectorForm VectorForm.Parabolic
variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {Y : P → ι → LiYau.VectorForm.Field 𝓘(ℝ, X) X} {A : Set P}
local notation "D" => ℝ × X

local notation "J" => 𝓘(ℝ,X)
variable [Fintype ι] [MeasurableSpace X] [BorelSpace X]
  {ν : Measure X} [ν.IsAddHaarMeasure] {x : X} {U B : Set X} {r a t : ℝ}
  {p : P → ℝ → X → X → ℝ}
local notation "Λ" => Measure.prod (volume : Measure ℝ) ν
variable (k : IsCompact A) (c : ∀ i, ContDiff ℝ ∞ (fun z : P × X => ((Y z.1 i).val z.2 : X)))
  (b : ∀ l ∈ A, ∀ x, BracketRank (Y l) x)
  (e : ∀ l ∈ A, Evolution ν (Y l) (p l))
include k c b e

theorem bounds (i : U ∈ 𝓝 x) :
    ∃ d r : ℝ, 0 < d ∧ 0 < r ∧ ∃ B ∈ 𝓝 x,
      (∀ l ∈ A, ∀ s ∈ Ioc 0 r, ∀ z ∉ _root_.interior U, ∀ y ∈ B, p l s z y ≤ d) ∧
      ∀ a > 0, ∃ W ∈ 𝓝 x, ∀ l ∈ A, ∀ s ∈ Icc a r, ∀ y ∈ W, ∀ w ∈ W, 2*d ≤ p l s y w := by
  obtain ⟨R,j,g⟩ := nhds_basis_closedBall.mem_iff.mp
    (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr i))
  obtain ⟨C,c₁,q⟩ := flat k c b e isOpen_interior.isClosed_compl (isCompact_closedBall x R)
    (disjoint_left.mpr fun _ hy hz => hz (g hy)) 0 1
  obtain ⟨d,r,h,t,m⟩ := uniform_diagonal k c e x
  let L := min 1 (min r (d/C))
  refine ⟨d,L,h,by unfold L; positivity,closedBall x R,closedBall_mem_nhds x j,?_,?_⟩
  · intro l hl s hs z hz y hy
    have H := q l hl z hz s ⟨hs.1.le,hs.2.trans (min_le_left _ _)⟩ y hy
    rw [norm_iteratedFDeriv_zero,causal,ite_eq_left hs.1,pow_one,Real.norm_eq_abs] at H
    exact ((le_abs_self _).trans H).trans (by
      rw [mul_comm]
      exact (le_div_iff₀ c₁).mp
        (hs.2.trans ((min_le_right _ _).trans (min_le_right _ _))))
  intro a ha
  exact core_lower k c b e x h ha (min_le_left _ _)
    (fun l hl s hs => m l hl s ⟨hs.1,hs.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩)

theorem short (u : IsCompact U) (i : U ∈ 𝓝 x) :
    ∃ d r : ℝ, 0 < d ∧ 0 < r ∧ ∀ a > 0, ∃ B ∈ 𝓝 x, IsCompact B ∧ B ⊆ U ∧
      ∀ l ∈ A, ∀ t ∈ Icc a r, LowerMass ν (Y l) U B d t := by
  obtain ⟨d,r,j,k,H,o,Z,Q₁⟩ := bounds k c b e i
  refine ⟨d,r,j,k,fun a p₁ => ?_⟩
  obtain ⟨W,n,s⟩ := Q₁ a p₁
  obtain ⟨G,y,L₀,z⟩ := _root_.mem_nhds_iff.mp (inter_mem (inter_mem o n) i)
  obtain ⟨R,R₁,R₂⟩ := nhds_basis_closedBall.mem_iff.mp (L₀.mem_nhds z)
  have f : G ⊆ U := y.trans inter_subset_right
  have B := R₂.trans f
  refine ⟨closedBall x R,closedBall_mem_nhds x R₁,isCompact_closedBall _ _,B,?_⟩
  intro l hl t ht w q N x₁ x₂
  have E₀ := e l hl
  have t₀ := p₁.trans_le ht.1
  obtain ⟨F₀,C,D₀,T₀,F₁,F₂,F₃⟩ := edge_cut t₀ q N (isCompact_closedBall _ _) L₀ f R₂
  obtain ⟨M,m₁,m₂⟩ := E₀.initial _ C D₀
  have J₀ := edge_mass t₀ u (B x₂) j q N C.continuous D₀ F₁ F₂
    (fun z hz => s l hl t ht x₁ (y (R₂ x₂)).1.2 z (y (T₀ hz)).1.2)
    (fun s i z _ a y' h' => Z l hl s ⟨i.1,i.2.trans ht.2⟩ z a y' (y (T₀ h')).1.1)
    E₀.smooth (start_continuous (E₀.heat _ C D₀) C.continuous m₁ m₂) (start_heat (E₀.heat _ C D₀))
  rw [← setIntegral_congr_fun measurableSet_closedBall F₃]
  exact (mul_le_mul_of_nonneg_left (setIntegral_le_integral
    (C.continuous.integrable_of_hasCompactSupport D₀) (Eventually.of_forall F₁)) j.le).trans J₀

end
end LiYau.Varying
