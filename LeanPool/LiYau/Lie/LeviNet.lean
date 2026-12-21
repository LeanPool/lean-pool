/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Balanced.Net
public import LeanPool.LiYau.Levi.Subgroup
public import LeanPool.LiYau.Lie.ConjugationControl
public import LeanPool.LiYau.Lie.BalancedChart
public import LeanPool.LiYau.Lie.Levi

/-! # Bounded covering numbers for the subgroup of lifted rotations -/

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
variable [I.Boundaryless] [FiniteDimensional ℝ E]
open FormData.IsDirichlet

local notation "T" => tangentSpaceCastModel I (1:X)

open LiYau.Levi LiYau.Balanced
variable [LocallyCompactSpace X] [SecondCountableTopology X] [IsTopologicalGroup X]
  {Z : Subgroup X} {U : Set X} {B : ℝ}
local notation "adG" => adjointDerivative I X

omit [I.Boundaryless] [IsTopologicalGroup X] in
theorem ControlDistance.subgroup_uniform (d : ControlDistance V)
    (b : ∀ x ∈ Z, ‖Ad I x‖ ≤ B) : UniformConjugation Z := by
  intro W w
  rw [nhds_subtype] at w
  obtain ⟨O,o,l⟩ := Filter.mem_comap.mp w
  have j := d.uniform_family b (show O ∈ 𝓝 (1:X) from o)
  filter_upwards [(continuous_subtype_val.tendsto (1:Z)).eventually j] with x i y
  exact l (show (y*x*y⁻¹) ∈ Subtype.val ⁻¹' O from i _ y.property)

theorem ControlDistance.rotation_net (d : ControlDistance V) {ι' : Type*}
    (A : ι' → E →L[ℝ] E) (a : Levi.Bounded A) :
    ∃ (Z : Subgroup X) (U : Set X) (B : ℝ), U ∈ 𝓝 (1:X) ∧ Net Z U ∧
      (∀ x ∈ Z, ‖Ad I x‖ ≤ B) ∧
      (∀ x : X, ∀ i, ∀ t : ℝ, Ad I x = NormedSpace.exp (t • A i) → x ∈ Z) := by
  obtain ⟨P,p,h⟩ := invariant_form a
  let D := adjointHom I X
  let Z := Levi.stabilizer D P
  have c : Continuous D := (smooth_Ad I).continuous
  have j : IsClosed (Z : Set X) := stabilizer_closed D P c
  let : LocallyCompactSpace Z := j.locallyCompactSpace
  let : IsIsometricSMul X X := d.isometric
  have b (x) (i : x ∈ Z) : ‖Ad I x‖ ≤ ‖P‖+1 := pull_bound p (M:=D x) i
  obtain ⟨f,s⟩ := local_cost I X
  obtain ⟨U,u,g⟩ := subgroup_net Z (d.subgroup_uniform b) (subgroup_cost Z f)
    (stabilizer_square D P c s)
  refine ⟨Z,U,_,u,g,b,fun x i t e => ?_⟩
  change pull (Ad I x) P = P
  rw [e]
  ext v w
  have z := h [(t,i)] v w
  rw [word_cons,word_nil,mul_one] at z
  exact z

end Horizontal
end
end LiYau
