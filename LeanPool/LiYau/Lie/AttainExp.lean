/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.FamilyConjugate

/-! # Conjugation realizes the exponential of each limiting horizontal adjoint -/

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

variable [IsTopologicalGroup X] {W : Weights (adLayer V)}

theorem Attain.exp (h : Attain W A) (i : ι) (u : ℝ) :
    Attain W (NormedSpace.exp (u • W.rescale (bracketOp (V i)) 1 0) * A) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let := NormedAlgebra.restrictScalars ℚ ℝ (E →L[ℝ] E)
  obtain ⟨γ,j⟩ := flow_exists (V i)
  obtain ⟨F,J,M,k,e,C,p,l⟩ := h
  let B := fun r => u • W.rescale (bracketOp (V i)) 1 r
  let a := fun r => NormedSpace.exp (B r)
  let b := fun r => NormedSpace.exp (-B r)
  have c : Continuous B := (continuous_const (y:=u)).smul (W.rescale_continuous (bracketOp (V i)) 1)
  have q : a 0 * b 0 = 1 := by
    unfold a b
    rw [← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl (B 0))),
      add_neg_cancel,NormedSpace.exp_zero]
  have d : Tendsto (fun r : ℝ => r*u) (𝓝 0) (𝓝 0) := by
    simpa using! (continuous_id.mul (continuous_const (y:=u))).tendsto (0:ℝ)
  have t := j.regular.continuousAt.tendsto
  rw [j.1] at t
  have y := k.conjugate (γ:=fun r => γ (r*u)) (t.comp d) a b
    (NormedSpace.exp_continuous.comp c).continuousAt
    (NormedSpace.exp_continuous.comp c.neg).continuousAt q (by
      filter_upwards [d.eventually (j.transport W (layer_basic V i)),
        d.eventually (j.transport_inv W (layer_basic V i))] with r m n z
      refine ⟨m r z u (by simp),?_⟩
      simpa only [b,B,neg_smul] using n r z u (by simp))
  refine ⟨_,_,_,y,by rw [e],C+2*|u|,by positivity,?_⟩
  have w : ∀ᶠ z : ℝ × E in 𝓝 (0,0), Travel V 1 (γ (z.1*u)) |z.1*u| :=
    (continuousAt_fst (p:=((0:ℝ),(0:E)))).eventually (d.eventually j.travel)
  filter_upwards [w,l] with z g m hr
  obtain ⟨s,r,f⟩ := m hr
  exact ⟨_,by rw [abs_mul,abs_of_pos hr];linarith,g.conjugate f⟩

end Weighted
end Horizontal
end
end LiYau
