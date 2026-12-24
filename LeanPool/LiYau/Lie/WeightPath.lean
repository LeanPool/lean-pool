/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.WeightSpeed

/-! # Confinement of concatenated subunit arcs in weighted coordinates -/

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


variable [I.Boundaryless]
variable [FiniteDimensional ℝ E]

local notation "T" => tangentSpaceCastModel I (1:X)
local notation "𝔤" => GroupLieAlgebra I X
local notation "U" => adLayer V
local notation "κ" => Fin (Module.finrank ℝ E)
namespace Weighted
variable {W : Weights (adLayer V)}
local notation "Op" => E →L[ℝ] E
variable {F G : ℝ → E → X} {J M K L : ℝ × E → E →L[ℝ] E} {A B : E →L[ℝ] E}
variable {P : E → X} {Q : X → E}
local notation "φ" => extChartAt I (1:X)
variable {ρ : ℝ} {N : Set X}

omit [I.Boundaryless]
omit [LieGroup I ∞ X] in
theorem Box.path (h : Box W P Q ρ N) (p : 0 < r) (l : r < ρ)
    {d : ℝ} (k : ∀ t < d, ∀ x, Travel V 1 x t → x ∈ N)
    (b : Travel V x y t) (j : Travel V 1 x s) (u : s + t < d)
    (m : ‖W.scale r⁻¹ (Q x)‖ + speedBound V / r * t < ρ) :
    ‖W.scale r⁻¹ (Q y)‖ ≤ ‖W.scale r⁻¹ (Q x)‖ + speedBound V / r * t := by
  induction b generalizing s with
  | @join x y z t v b₁ b₂ i₁ i₂ =>
    rw [mul_add,← add_assoc] at m ⊢
    have q := mul_nonneg (div_nonneg (speed_pos V).le p.le) b₂.nonneg
    have a := i₁ j (by linarith [b₂.nonneg]) (by linarith)
    exact (i₂ (j.join b₁) (by linarith) ((add_le_add a le_rfl).trans_lt m)).trans
      (add_le_add a le_rfl)
  | @arc t γ q c f =>
    have g (a) (i : a ∈ Icc 0 t) : γ a ∈ N := by
      have z : Travel V (γ 0) (γ a) a :=
        Travel.arc (γ:=γ) i.1 (c.mono (Icc_subset_Icc_right i.2))
          (fun w e => f w ⟨e.1,e.2.trans_le i.2⟩)
      exact k _ (by linarith [i.2] : s+a < d) _ (j.join z)
    refine path_barrier (f:=fun a => W.scale r⁻¹ (Q (γ a))) q
      (div_nonneg (speed_pos V).le p.le) ?_ m ?_
    · exact (W.scale r⁻¹).continuous.comp_continuousOn
        ((show ContinuousOn Q N from
          fun w i => (h.smooth w i).continuousAt.continuousWithinAt).comp c g)
    intro a i e
    obtain ⟨v,j₁,j₂⟩ := f a i
    have z := g a (Ioo_subset_Icc_self i)
    exact ⟨_,velocity_pull W j₂ (h.smooth _ z) p,
      control_norm W j₁ p _ (h.bounds r p l _ z e).1⟩

theorem travel_near [LocallyCompactSpace X] [SecondCountableTopology X]
    (b : Reachable V) (n : N ∈ 𝓝 1) :
    ∃ d > 0, ∀ t < d, ∀ x, Travel V 1 x t → x ∈ N := by
  obtain ⟨d,p,k⟩ := b.separate isOpen_interior (mem_interior_iff_mem_nhds.mpr n)
  exact ⟨d,p,fun t i x j => interior_subset
    (k x (((b.below 1 x).trans j.lower).trans_lt i))⟩

end Weighted
end Horizontal
end
end LiYau
