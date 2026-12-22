/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.Attain

/-! # Transport of a scaled family by a short conjugating path -/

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

variable {W : Weights (adLayer V)}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [Fintype ι] in
theorem Body.conjugate {P : E → X} {p : E} (h : Body I P p A) (x : X) :
    Body I (fun u => Horizontal.conjugate x (P u)) p (Ad I x * A) := by
  have b := ((body_const p x).mul h).mul (body_const p x⁻¹)
  rw [inv_inv,ContinuousLinearMap.comp_zero,zero_add,add_zero] at b
  exact b

omit [I.Boundaryless] [Fintype ι] in
theorem Family.conjugate [IsTopologicalGroup X] (h : Family W F J M)
    (b : Tendsto γ (𝓝 0) (𝓝 1)) (A B : ℝ → E →L[ℝ] E)
    (a₀ : ContinuousAt A 0) (b₀ : ContinuousAt B 0) (i : A 0 * B 0 = 1)
    (c : ∀ᶠ r in 𝓝 0, r ≠ 0 → Ad I (γ r) * W.scale r = W.scale r * A r ∧
      Ad I (γ r)⁻¹ * W.scale r = W.scale r * B r) :
    Family W (fun r u => Horizontal.conjugate (γ r) (F r u)) (fun z => A z.1 * J z)
      (fun z => A z.1 * (M z * B z.1)) := by
  have q : Tendsto (fun z : ℝ × E => γ z.1) (𝓝 (0,0)) (𝓝 1) := b.comp continuousAt_fst
  have l₀ : ContinuousAt (fun z : ℝ × E => A z.1) (0,0) := a₀.comp (f:=Prod.fst)
    (x:=((0:ℝ),(0:E))) continuousAt_fst
  have m₀ : ContinuousAt (fun z : ℝ × E => B z.1) (0,0) := b₀.comp (f:=Prod.fst)
    (x:=((0:ℝ),(0:E))) continuousAt_fst
  refine ⟨?_,?_,l₀.mul h.diff,
    l₀.mul (h.adj.mul m₀),by rw [h.adj_zero,one_mul,i],?_⟩
  · filter_upwards [h.center] with r j
    simp [Horizontal.conjugate,j]
  · simpa only [one_mul,inv_one] using! (q.mul h.small).mul q.inv
  filter_upwards [h.law,(continuousAt_fst (p:=((0:ℝ),(0:E)))).eventually c] with z k j p
  obtain ⟨l,m⟩ := k p
  obtain ⟨d,e⟩ := j p
  constructor
  · rw [← mul_assoc,← d,mul_assoc]
    exact l.conjugate _
  have g : (Horizontal.conjugate (γ z.1) (F z.1 z.2))⁻¹ =
      γ z.1 * ((F z.1 z.2)⁻¹ * (γ z.1)⁻¹) := by simp [Horizontal.conjugate,mul_assoc]
  have a (x y : X) : Ad I (x*y) = Ad I x * Ad I y := by ext w; exact Ad_mul ..
  rw [g,a,a,mul_assoc,mul_assoc,e,← mul_assoc (Ad I (F z.1 z.2)⁻¹),m,
    mul_assoc,← mul_assoc,d,mul_assoc]
end Weighted
end Horizontal
end
end LiYau
