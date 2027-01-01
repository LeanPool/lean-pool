/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.WeightFlow
public import LeanPool.LiYau.Lie.FrameProduct

/-! # Families of coordinate maps with a continuous rescaled differential -/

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
variable {F G : ℝ → E → X}

/-- J is the left-trivialized derivative in the rescaled frame and M the
inverse adjoint action in that frame. Only their limits at the origin are needed. -/
structure Family (W : Weights (adLayer V)) (F : ℝ → E → X)
    (J M : ℝ × E → (Op)) : Prop where
  center : ∀ᶠ r in 𝓝 (0:ℝ), F r 0 = 1
  small : Tendsto F.uncurry (𝓝 (0,0)) (𝓝 1)
  diff : ContinuousAt J (0,0)
  adj : ContinuousAt M (0,0)
  adj_zero : M (0,0) = 1
  law : ∀ᶠ z : ℝ × E in 𝓝 (0,0), z.1 ≠ 0 →
    Body I (F z.1) z.2 (W.scale z.1 * J z) ∧
    Ad I (F z.1 z.2)⁻¹ * W.scale z.1 = W.scale z.1 * M z

variable {W : Weights (adLayer V)}

omit [Fintype ι] [I.Boundaryless] [LieGroup I ∞ X] in
theorem Family.one (W : Weights (adLayer V)) :
    Family W (fun _ _ => 1) (fun _ => 0) (fun _ => 1) := by
  refine ⟨Eventually.of_forall fun _ => rfl,tendsto_const_nhds,continuousAt_const,
    continuousAt_const,rfl,Eventually.of_forall fun z _ => ?_⟩
  simp only [inv_one,Ad_one,mul_zero,mul_one]
  exact ⟨body_const z.2 (1 : X), one_mul _⟩

omit [Fintype ι] [I.Boundaryless] in
theorem Family.mul {J M K L : ℝ × E → E →L[ℝ] E} (h : Family W F J M) (k : Family W G K L) :
    Family W (fun r u => F r u * G r u) (fun z => L z * J z + K z) (fun z => L z * M z) := by
  have t : Tendsto (fun z : ℝ × E => F.uncurry z * G.uncurry z) (𝓝 (0,0)) (𝓝 ((1:X)*1)) :=
    (contMDiff_mul (I:=I) (n:=∞)).continuous.continuousAt.tendsto.comp
      (h.small.prodMk_nhds k.small)
  refine ⟨?_,by rw [one_mul] at t; exact t,(k.adj.mul h.diff).add k.diff,
    k.adj.mul h.adj,by rw [h.adj_zero,k.adj_zero,one_mul],?_⟩
  · filter_upwards [h.center,k.center] with r i l
    rw [i,l,one_mul]
  filter_upwards [h.law,k.law] with z i l p
  obtain ⟨a,b⟩ := i p
  obtain ⟨c,d⟩ := l p
  constructor
  · rw [mul_add,← mul_assoc,← d,mul_assoc]
    exact a.mul c
  rw [mul_inv_rev]
  have e : Ad I ((G z.1 z.2)⁻¹ * (F z.1 z.2)⁻¹) =
      Ad I (G z.1 z.2)⁻¹ * Ad I (F z.1 z.2)⁻¹ := by
    ext v;exact Ad_mul _ _ _
  rw [e,mul_assoc,b,← mul_assoc,d,mul_assoc]

end Weighted
end Horizontal
end
end LiYau
