/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Varying.Extension

/-! # Uniform interior Harnack and horizontal estimates under bracket rank at one point -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Distributions ContDiff Manifold
namespace LiYau.Varying
noncomputable section
open VectorForm VectorForm.Parabolic
variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {Y : P → ι → LiYau.VectorForm.Field 𝓘(ℝ, X) X} {A : Set P}

local notation "J" => 𝓘(ℝ,X)
variable [Fintype ι] {x : X} {U : Set X} {r a t : ℝ}
variable (k : IsCompact A) (c : ∀ i, ContDiff ℝ ∞ (fun z : P × X => ((Y z.1 i).val z.2 : X)))

include k c

theorem harnack [Nontrivial X] (b : ∀ α ∈ A, BracketRank (Y α) x) (i : U ∈ 𝓝 x)
    (j : 0 < a) (l : 0 < t) (q : r < t) :
    ∃ B ∈ 𝓝 x, B ⊆ U ∧ ∃ C : ℝ, 0 < C ∧
      ∀ α ∈ A, ∀ w, Caloric (Y α) (euclideanCorrection (Y α)) w (Icc (-t) 0 ×ˢ U) →
      (∀ z ∈ Icc (-t) 0 ×ˢ U, 0 ≤ w z.1 z.2) →
      ∀ s ∈ Icc (-r) (-a), ∀ y ∈ B, ∀ z ∈ B,
        w s y + (∑ j, |VectorForm.horizontal (Y α j) (w s) y|) ≤ C * w 0 z := by
  let _ := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  let μ : Measure X := Measure.addHaar
  obtain ⟨W,ρ,p₀,d,u,j₀,e⟩ := extension k c b
  obtain ⟨R,R₁,R₂⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (ball_mem_nhds x p₀) i)
  have f := R₂.trans inter_subset_right
  have g := R₂.trans inter_subset_left
  obtain ⟨B,m,k,C,p,L⟩ := bounded k d μ u j₀ (isCompact_closedBall _ _)
    (closedBall_mem_nhds x R₁) j l q
  refine ⟨B,m,k.trans f,C,p,fun α hα w v n s hs y hy z hz => ?_⟩
  have h := e α
  have a₀ := Set.prod_mono (Subset.rfl : Icc (-t) 0 ⊆ _) f
  have w' := (h.caloric (D:=Icc (-t) 0 ×ˢ closedBall x R) isOpen_ball
    (h.correction isOpen_ball) (fun _ i => g i.2) w).mpr (v.mono a₀)
  have v₀ := L α hα w w' (fun z hz => n z (a₀ hz)) s hs y hy z hz
  rwa [h.first (g (k hy))] at v₀

end
end LiYau.Varying
