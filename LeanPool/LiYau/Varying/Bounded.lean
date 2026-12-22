/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Varying.Gradient
public import LeanPool.LiYau.Varying.Delay
public import LeanPool.LiYau.Parabolic.EdgeSlab

/-! # Interior Harnack for smooth families of bounded systems -/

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

include k c

theorem bounded (ν : Measure X) [ν.IsAddHaarMeasure] [Nontrivial X]
    (H : ∀ α ∈ A, BoundedSystem (Y α)) (b : ∀ α ∈ A, ∀ x, BracketRank (Y α) x)
     (u : IsCompact U) (i : U ∈ 𝓝 x)
    (j : 0 < a) (l : 0 < t) (q : r < t) :
    ∃ B ∈ 𝓝 x, B ⊆ U ∧ ∃ C : ℝ, 0 < C ∧
      ∀ α ∈ A, ∀ w, Caloric (Y α) (euclideanCorrection (Y α)) w (Icc (-t) 0 ×ˢ U) →
      (∀ z ∈ Icc (-t) 0 ×ˢ U, 0 ≤ w z.1 z.2) →
      ∀ s ∈ Icc (-r) (-a), ∀ y ∈ B, ∀ z ∈ B,
        w s y + (∑ j, |VectorForm.horizontal (Y α j) (w s) y|) ≤ C * w 0 z := by
  have E (α : P) : ∃ f, α ∈ A → Evolution ν (Y α) f := by
    by_cases h : α ∈ A
    · obtain ⟨f,j₁⟩ := evolution ν (H α h) (b α h)
      exact ⟨_,fun _ => j₁⟩
    exact ⟨0,fun j₁ => (h j₁).elim⟩
  choose p ep using E
  obtain ⟨B,m,k₁,v,d,p₁,g⟩ := delay k c b ep u i (half_pos j) l
  obtain ⟨R,R₁,R₂⟩ := nhds_basis_closedBall.mem_iff.mp
    (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr m))
  let G := Ioo (-t) (-(a/2)) ×ˢ _root_.interior B
  have o : IsOpen G := isOpen_Ioo.prod isOpen_interior
  have L : Icc (-r) (-a) ×ˢ closedBall x R ⊆ G :=
    Set.prod_mono (Icc_subset_Ioo (by linarith) (by linarith)) R₂
  obtain ⟨C,p,h⟩ :=
    gradient k c (Measure.prod (volume : Measure ℝ) ν) o (fun α hα z _ => b α hα z.2)
    (isCompact_Icc.prod (isCompact_closedBall _ _)) L
  let M := volume.real (Icc (-t) (-(a/2)))
  have P : 0 ≤ M := measureReal_nonneg
  have E := R₂.trans interior_subset
  refine ⟨_,closedBall_mem_nhds x R₁,E.trans v,C*M/d+1,by positivity,?_⟩
  intro α hα w H N s hs y hy z hz
  have W := slab_control k₁ v (half_pos j) p₁ (g α hα) H N (E hz)
  have f : G ⊆ Icc (-t) (-(a/2)) ×ˢ B := Set.prod_mono Ioo_subset_Icc_self interior_subset
  have D₀ : Icc (-t) (-(a/2)) ×ˢ B ⊆ Icc (-t) 0 ×ˢ U :=
    Set.prod_mono (Icc_subset_Icc_right (by linarith)) v
  have J₀ := (H.continuous.mono D₀).integrableOn_compact (μ:=Measure.prod (volume : Measure ℝ) ν)
    (isCompact_Icc.prod k₁)
  have e := h α hα w (H.mono (f.trans D₀)) (J₀.mono_set f) (s,y) ⟨hs,hy⟩
  have T₀ := (setIntegral_mono_set J₀.norm (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall fun _ j => f j)).trans W
  have Z : 0 ≤ w 0 z := N (0,z) ⟨right_mem_Icc.mpr (by linarith),v (E hz)⟩
  refine (add_le_add_left (le_abs_self (w s y)) _).trans (e.trans
    ((mul_le_mul_of_nonneg_left T₀ p.le).trans ?_))
  change C * (M * (w 0 z / d)) ≤ _
  rw [add_mul,one_mul]
  exact le_add_of_le_of_nonneg (by apply le_of_eq; ring) Z

end
end LiYau.Varying
