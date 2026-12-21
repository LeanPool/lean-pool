/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.FamilyConjugate
public import LeanPool.LiYau.Lie.WeightInverse
public import LeanPool.LiYau.Lie.LargeScale

/-! # Local sections at arbitrary regular points of a product map -/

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
local notation "Op" => E →L[ℝ] E
local notation "κ" => Fin (Module.finrank ℝ E)
namespace Large
open Weighted
variable {N : ℕ} (W : Weights (layers V N))
variable {F G : ℝ → E → X} {J M K L : ℝ × E → E →L[ℝ] E} {A B : E →L[ℝ] E}

variable {P : E → X} {Q : X → E} {u : E} {ρ C : ℝ}


omit [Fintype ι] [I.Boundaryless]

omit [LieGroup I ∞ X] [FiniteDimensional ℝ E] in
theorem body_comp {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {φ : Z → E} {L : Z →L[ℝ] E} {z : Z}
    (b : Body I P (φ z) A) (d : HasFDerivAt φ L z) :
    Body I (P ∘ φ) z (A.comp L) := by
  refine ⟨b.1.comp z d.hasMFDerivAt.mdifferentiableAt,fun v => ?_⟩
  let direction : TangentSpace 𝓘(ℝ, Z) z := v
  change mfderiv 𝓘(ℝ, Z) I (P ∘ φ) z direction = _
  rw [mfderiv_comp_apply _ b.1 d.hasMFDerivAt.mdifferentiableAt, d.hasMFDerivAt.mfderiv]
  exact b.2 (L v)

theorem section_at (k : ContMDiffAt 𝓘(ℝ, E) I 1 P u) (b : Body I P u A)
    (a : Function.Injective A) :
    ∃ Q : X → E, Q (P u) = u ∧
      ∀ᶠ x in 𝓝 (P u), P (Q x) = x ∧ MDifferentiableAt I 𝓘(ℝ,E) Q x := by
  let L := LinearEquiv.ofBijective A.toLinearMap
    ⟨a,LinearMap.injective_iff_surjective.mp a⟩
  let B := L.symm.toLinearMap.toContinuousLinearMap
  let φ := fun z => u+B z
  have e : φ 0 = u := by simp [φ]
  have c : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) 1 φ 0 :=
    (contDiff_const.add B.contDiff).contMDiff.contMDiffAt
  have l := (body_comp (φ:=φ) (z:=0) (show Body I P (φ 0) A by rwa [e])
    ((B.hasFDerivAt).const_add u))
  rw [show A.comp B = 1 by ext z;exact L.apply_symm_apply z] at l
  let R := fun z => (P u)⁻¹*P (φ z)
  have i : R 0 = 1 := by simp [R,e]
  have j : ContMDiffAt 𝓘(ℝ,E) I 1 R 0 :=
    contMDiffAt_const.mul ((show ContMDiffAt 𝓘(ℝ,E) I 1 P (φ 0) by rwa [e]).comp _ c)
  have h := (body_const (I:=I) (0:E) (P u)⁻¹).mul l
  rw [ContinuousLinearMap.comp_zero,zero_add] at h
  obtain ⟨Q,q⟩ := inverse_exists (I:=I) (P:=R) i j h
  let D := fun x => (P u)⁻¹*x
  have y : D (P u) = 1 := inv_mul_cancel _
  have g : Tendsto D (𝓝 (P u)) (𝓝 1) := y ▸ (leftD (I:=I) (P u)⁻¹ (P u)).continuousAt.tendsto
  refine ⟨φ ∘ Q ∘ D,by simp [y,q.zero,e],?_⟩
  filter_upwards [g.eventually q.right,g.eventually q.smooth] with x hx hd
  refine ⟨mul_left_cancel (a:=(P u)⁻¹) hx,?_⟩
  exact ((contDiff_const.add B.contDiff).contMDiff.contMDiffAt.mdifferentiableAt
    (by simp : (∞:WithTop ℕ∞) ≠ 0)).comp x (hd.comp x (leftD (P u)⁻¹ x))

omit [LieGroup I ∞ X] [FiniteDimensional ℝ E] in
theorem almost_id (j : ‖A - 1‖ < 1 / 8) (v : E) :
    ‖v‖ ≤ 2*‖A v‖ ∧ ‖A v‖ ≤ 2*‖v‖ := by
  have q : ‖A v - v‖ ≤ 1/8*‖v‖ :=
    ((A-1).le_opNorm v).trans (mul_le_mul_of_nonneg_right j.le (norm_nonneg _))
  have b := norm_le_norm_sub_add (A v) v
  rw [norm_sub_rev] at q
  constructor <;> linarith [norm_le_norm_sub_add v (A v),norm_nonneg v,norm_sub_rev v (A v)]

theorem frame_inj (p : r ≠ 0) (j : ‖A - 1‖ < 1 / 8) :
    Function.Injective (scale W r * A) := by
  intro u v e
  have l := congrArg (scale W r⁻¹) e
  change scale W r⁻¹ (scale W r (A u)) = scale W r⁻¹ (scale W r (A v)) at l
  rw [cancel' W p,cancel' W p] at l
  have k := (almost_id j (u-v)).1
  rw [map_sub,l,sub_self,norm_zero,mul_zero] at k
  exact sub_eq_zero.mp (norm_le_zero_iff.mp k)

end Large
end Horizontal
end
end LiYau
