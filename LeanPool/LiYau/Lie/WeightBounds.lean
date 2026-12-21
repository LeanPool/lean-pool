/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.WeightPull
public import LeanPool.LiYau.PathCover

/-! # Uniform control of inverse charts and their composition with short families -/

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
variable (W : Weights (adLayer V))
local notation "Op" => E →L[ℝ] E
variable {F G : ℝ → E → X} {J M K L : ℝ × E → E →L[ℝ] E} {A B : E →L[ℝ] E}
variable {P : E → X} {Q : X → E}
local notation "φ" => extChartAt I (1:X)

omit [Fintype ι]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [LieGroup I ∞ X] in
theorem inverse_norm (A B : E →L[ℝ] E) (i : ‖A - 1‖ < 1 / 8) (l : B * A = 1) :
    ‖B‖ ≤ 2 ∧ ∀ C : E →L[ℝ] E, ‖C-1‖ < 1/8 → ‖B*C-1‖ ≤ 1/2 := by
  have b : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have j := (norm_mul_le B (A-1)).trans
    (mul_le_mul_of_nonneg_left i.le (norm_nonneg _))
  rw [mul_sub,l,mul_one,norm_sub_rev] at j
  have p := norm_le_norm_sub_add B (1 : E →L[ℝ] E)
  have q : ‖B‖ ≤ 2 := by linarith
  refine ⟨q,fun C k => ?_⟩
  have d := (norm_mul_le B (C-1)).trans
    (mul_le_mul_of_nonneg_left k.le (norm_nonneg _))
  rw [mul_sub,mul_one] at d
  linarith [norm_sub_le_norm_sub_add_norm_sub (B*C) B 1]

/-- A weighted coordinate box with a local inverse and uniform control on its image. -/
structure Box (W : Weights (adLayer V)) (P : E → X) (Q : X → E)
    (ρ : ℝ) (N : Set X) : Prop where
  chart : InverseChart I P Q
  pos : 0 < ρ
  near : N ∈ 𝓝 1
  smooth : ∀ x ∈ N, MDifferentiableAt I 𝓘(ℝ,E) Q x
  right : ∀ x ∈ N, P (Q x) = x
  left : ∀ r : ℝ, 0 < r → r < ρ → ∀ u : E, ‖u‖ < ρ → Q (P (W.scale r u)) = W.scale r u
  bounds : ∀ r : ℝ, 0 < r → r < ρ → ∀ x ∈ N, ‖W.scale r⁻¹ (Q x)‖ < ρ →
    ‖pull W Q r x‖ ≤ 2 ∧ ∀ C : E →L[ℝ] E, ‖C-1‖ < 1/8 → ‖pull W Q r x * C-1‖ ≤ 1/2

theorem box_exists : ∃ P Q ρ N, Box W P Q ρ N := by
  obtain ⟨P,J,M,i,j,c,d,e⟩ := coordinates W
  obtain ⟨Q,h⟩ := inverse_exists i j c
  obtain ⟨b,p,N,n,l⟩ := h.pull_at W d e
  have a : Tendsto (fun z : ℝ × E => W.scale z.1 z.2) (𝓝 (0,0)) (𝓝 0) := by
    simpa using! ((W.scale_continuous.comp continuous_fst).clm_apply continuous_snd).tendsto (0,0)
  obtain ⟨u,q,k⟩ := Metric.mem_nhds_iff.mp (a.eventually h.left)
  refine ⟨P,Q,min u b,_,h,lt_min q p,inter_mem n (h.smooth.and h.right),
    fun _ m => m.2.1,fun _ m => m.2.2,?_,?_⟩
  · intro r hr b y t
    apply @k (r,y)
    simpa [mem_ball,Prod.dist_eq,Real.dist_eq,abs_of_pos hr] using
      And.intro (lt_min_iff.mp b).1 (lt_min_iff.mp t).1
  intro r hr s x m g
  obtain ⟨A,z,f⟩ := l r hr (lt_min_iff.mp s).2 x m.1 (lt_min_iff.mp g).2
  exact inverse_norm _ _ z f

end Weighted
end Horizontal
end
end LiYau
