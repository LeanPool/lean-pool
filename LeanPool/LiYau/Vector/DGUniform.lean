/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.DG

/-! # Uniform backward estimates over compact sets of centers -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace VectorForm
variable {v : Field I X} [Fintype ι] {V : ι → Field I X}
  {f g : X → ℝ} {x : X}
variable {t s R : ℝ} {u w : ℝ → X → ℝ} {A : ι → X → ℝ}
local notation "P" => ModelWithCorners.prod 𝓘(ℝ,ℝ) I
local notation "S" => 𝓘(ℝ,ℝ)
variable {D T : Set (ℝ × X)} {m : ℝ}
variable {K : Set X} {r b C h θ : ℝ}

/-- Interior estimates on a neighborhood of each point. -/
def LocalInterior (V : ι → Field I X) (A : ι → X → ℝ) : Prop :=
  ∀ x : X, ∃ U r C, IsOpen U ∧ x ∈ U ∧ 0 < r ∧ 1 ≤ C ∧ InteriorEstimate V A U r C

theorem Backward.weaken {r' C' : ℝ} (p : Backward V A K r b C)
    (hb : 1 ≤ b) (j : r' ≤ r) (d : C ≤ C') : Backward V A K r' b C' := by
  intro y hy t h hh i u q n
  obtain ⟨l,s⟩ := p y hy t h hh (i.trans j) u q n
  have z : 0 ≤ u t y := n (t,y) (mem_cyl_self (mul_nonneg (by linarith) (sqrt_nonneg _)))
  exact ⟨l.trans (mul_le_mul_of_nonneg_right d z),
    s.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right d (sqrt_nonneg _)) z)⟩

theorem LocalInterior.backward (p : LocalInterior V A) (k : IsCompact K) :
    ∃ r C, 0 < r ∧ 1 ≤ C ∧ Backward V A K r dgScale C := by
  classical
  choose U r C o j a b h using p
  obtain ⟨T,s⟩ := k.elim_finite_subcover U o fun x _ => mem_iUnion.mpr ⟨x,j x⟩
  have i (S' : Finset X) : ∃ δ M, 0 < δ ∧ 1 ≤ M ∧ ∀ x ∈ S', δ ≤ r x ∧ C x ≤ M := by
    induction S' using Finset.induction_on with
    | empty => exact ⟨1,1,one_pos,le_rfl,by simp⟩
    | @insert x T _ ih =>
      obtain ⟨δ,M,j,l,w⟩ := ih
      refine ⟨min δ (r x),max M (C x),lt_min j (a x),l.trans (le_max_left _ _),?_⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl|e
      · exact ⟨min_le_right _ _,le_max_right _ _⟩
      exact ⟨(min_le_left _ _).trans (w _ e).1,(w _ e).2.trans (le_max_left _ _)⟩
  obtain ⟨δ,M,n,l,g⟩ := i T
  refine ⟨δ,M,n,l,?_⟩
  intro y hy
  obtain ⟨x,hx,m⟩ := mem_iUnion₂.mp (s hy)
  exact ((h x).backward.weaken dgScale_one (g _ hx).1 (g _ hx).2) y m

end VectorForm
end
end LiYau
