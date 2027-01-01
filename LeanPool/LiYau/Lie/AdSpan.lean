/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.Conjugate

/-! # Accessibility from the span of adjoint translates of horizontal vectors -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [Group X] [LieGroup I ∞ X]
  {v : GroupLieAlgebra I X} [Fintype ι] {V : ι → GroupLieAlgebra I X}
  {f g : X → ℝ} {x : X}
namespace Horizontal
variable {y z : X} {r s t : ℝ} {γ : ℝ → X} {a : ι → ℝ}


variable [I.Boundaryless] [FiniteDimensional ℝ E] [IsTopologicalGroup X]

/-- Adjoint translates of generating directions reached within the travel bound. -/
def directions (V : ι → GroupLieAlgebra I X) (r : ℝ) :=
  {w : E | ∃ x t, Travel V 1 x t ∧ 2*t < r ∧ ∃ i, adjoint x (V i) = w}

theorem ad_near (p : 0 < r) (h : Submodule.span ℝ (directions V r) = ⊤) :
    ∀ᶠ y in 𝓝 (1:X), ∃ t < 2*((Module.finrank ℝ E + 1:ℝ)*r), Travel V 1 y t := by
  classical
  obtain ⟨B,i,b,l⟩ := exists_linearIndependent ℝ (directions V r)
  have : Finite B := l.finite
  let : Fintype B := Fintype.ofFinite B
  have k (w : B) : ∃ γ, ArcBudget V γ r ∧ initial I γ = w.val := by
    obtain ⟨x,t,j,q,m,e⟩ := i w.property
    rw [← e]
    exact conjugate_arc j m q
  choose g a d using k
  have c : Submodule.span ℝ (range fun w => initial I (g w)) = ⊤ := by
    simp only [d,Subtype.range_coe,b,h]
  have u : (Fintype.card B : ℝ) ≤ Module.finrank ℝ E := by
    exact_mod_cast l.fintype_card_le_finrank
  filter_upwards [(word_rank g p a c).near] with y hy
  obtain ⟨t,j,m⟩ := hy
  exact ⟨t,j.trans_le (by gcongr),m⟩

theorem accessible_of_ad (h : ∀ r > 0, Submodule.span ℝ (directions V r) = ⊤) :
    Accessible V := by
  intro r p
  let b : ℝ := Module.finrank ℝ E + 1
  have j : 0 < b := by unfold b; positivity
  have q : 0 < r/(2*b) := by positivity
  have e : 2*(b*(r/(2*b))) = r := by field_simp
  have l := ad_near q (h _ q)
  change ∀ᶠ y in 𝓝 (1:X), ∃ t < 2*(b*(r/(2*b))), Travel V 1 y t at l
  rwa [e] at l

theorem Grading.accessible_of_ad {κ : Type*} [Fintype κ] (G : Grading V κ)
    (p : 0 < r) (h : Submodule.span ℝ (directions V r) = ⊤) : Accessible V :=
  G.accessible (by positivity) (ad_near p h)

end Horizontal
end
end LiYau
