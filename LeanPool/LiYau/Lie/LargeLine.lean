/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.LargeFamily

/-! # Uniform normalized derivatives along long horizontal arcs -/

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


variable (nil : tower V (N + 1) = ⊥)
include nil
omit [Fintype ι]
open NormedSpace

theorem transport {i : ι} (h : Line (V i) γ) (p : r ≠ 0) (u : ℝ) :
    Ad I (γ (r⁻¹*u)) * scale W r = scale W r * exp (u • down W i r) ∧
    Ad I (γ (r⁻¹*u))⁻¹ * scale W r = scale W r * exp ((-u) • down W i r) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let := NormedAlgebra.restrictScalars ℚ ℝ (E →L[ℝ] E)
  have l := transport_exp (f:=Ad I ∘ γ) (convex_univ) isOpen_univ
    (mem_univ _) (mem_univ (r⁻¹*u)) (intertwines W nil i p)
    (by rw [Function.comp_apply,h.1,Ad_one];rfl)
    (fun s _ => derivative_Ad _ (h.2 s))
  rw [smul_smul,mul_comm r⁻¹,mul_assoc,inv_mul_cancel₀ p,mul_one,mul_comm u r⁻¹] at l
  let z := γ (r⁻¹*u)
  have a : Ad I z⁻¹ * Ad I z = 1 := by
    ext y
    change Ad I z⁻¹ (Ad I z y) = y
    rw [← Ad_mul,inv_mul_cancel,Ad_one]
    rfl
  change Ad I z * scale W r = _ at l
  have q := congrArg (Ad I z⁻¹ * ·) l
  rw [← mul_assoc,a,one_mul] at q
  let B := u • down W i r
  have e : exp B * exp (-B) = 1 := by
    rw [← exp_add_of_commute (Commute.neg_right (Commute.refl B)),add_neg_cancel,
      NormedSpace.exp_zero]
  refine ⟨l,?_⟩
  rw [neg_smul]
  change Ad I z⁻¹ * scale W r = scale W r * exp (-B)
  calc
    _ = Ad I z⁻¹ * (scale W r * (exp B * exp (-B))) := by rw [e,mul_one]
    _ = _ := by rw [← mul_assoc (scale W r),← mul_assoc,← q]

theorem line_family {i : ι} (h : Line (V i) γ) (l : E →L[ℝ] ℝ) :
    Family W (fun r u => γ (r⁻¹ * l u))
      (fun z => l.smulRight (W.normalized N z.1 (T (V i))))
      (fun z => exp ((-l z.2) • down W i z.1)) := by
  let := NormedAlgebra.restrictScalars ℚ ℝ (E →L[ℝ] E)
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  refine ⟨Eventually.of_forall (fun _ => by simp [h.1]),?_,?_,?_,?_,?_⟩
  · intro r u
    exact (h.regular _).comp u ((r⁻¹ • l).contDiff.contMDiff.contMDiffAt)
  · have j := W.normalized_continuous N
    apply Continuous.continuousAt
    fun_prop
  · apply NormedSpace.exp_continuous.continuousAt.comp
    have j := down_continuous W i
    fun_prop
  · simp [NormedSpace.exp_zero]
  refine Eventually.of_forall fun z p => ⟨?_,(transport W nil h p _).2⟩
  have q : scale W z.1 * (l.smulRight (W.normalized N z.1 (T (V i)))) =
      l.smulRight (z.1⁻¹ • T (V i)) := by
    ext w
    change scale W z.1 (l w • W.normalized N z.1 (T (V i))) = l w • _
    rw [map_smul,vector W p]
  rw [q]
  exact Moves.body l _ (h.2 _)

end Large
end Horizontal
end
end LiYau
