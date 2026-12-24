/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.WeightInverse

/-! # Inverse differentials in rescaled frames -/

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

omit [Fintype ι] [I.Boundaryless] [LieGroup I ∞ X]

/-- The scaled pullback of a left-translated vector through the inverse chart. -/
def pull (W : Weights (adLayer V)) (Q : X → E) (r : ℝ) (x : X) :=
  (W.scale r⁻¹).comp ((mvfderiv I Q x).comp ((mfderiv I I (x * ·) 1).comp
    ((T).symm.toContinuousLinearMap.comp (W.scale r))))

theorem pull_apply (Q : X → E) (r : ℝ) (x : X) (v : E) :
    pull W Q r x v = W.scale r⁻¹ (mvfderiv I Q x
      (mulInvariantVectorField ((T).symm (W.scale r v)) x)) := rfl

theorem pull_chain {u : E} (h : Body I P u (W.scale r * A))
    (d : MDifferentiableAt I 𝓘(ℝ, E) Q (P u)) :
    HasFDerivAt (fun z => W.scale r⁻¹ (Q (P z))) (pull W Q r (P u) * A) u := by
  have b := (d.comp u h.1).hasMFDerivAt.hasFDerivAt
  have a := (W.scale r⁻¹).hasFDerivAt.comp (f:=Q ∘ P) u b
  apply a.congr_fderiv
  ext v
  let direction : TangentSpace 𝓘(ℝ, E) u := v
  change W.scale r⁻¹ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Q ∘ P) u direction) = _
  rw [mfderiv_comp_apply _ d h.1, h.2]
  rfl

theorem InverseChart.pull_equation (h : InverseChart I P Q)
    (b : Family W (fun r u => P (W.scale r u)) J M) :
    ∀ᶠ z : ℝ × E in 𝓝 (0,0), z.1 ≠ 0 →
      pull W Q z.1 (P (W.scale z.1 z.2)) * J z = 1 := by
  have c : Tendsto (fun z : ℝ × E => W.scale z.1 z.2) (𝓝 (0,0)) (𝓝 0) := by
    simpa using! ((W.scale_continuous.comp continuous_fst).clm_apply continuous_snd).tendsto (0,0)
  filter_upwards [b.law,b.small.eventually h.smooth,
    c.eventually (eventually_eventually_nhds.mpr h.left)]
    with z k j l p
  have a := pull_chain W (k p).1 j
  have i : (fun y => W.scale z.1⁻¹ (Q (P (W.scale z.1 y)))) =ᶠ[𝓝 z.2] id := by
    filter_upwards [((W.scale z.1).continuous.tendsto z.2).eventually l] with y m
    rw [m,W.cancel' p,id_eq]
  exact (a.congr_of_eventuallyEq i.symm).unique (hasFDerivAt_id _)

theorem InverseChart.pull_at (h : InverseChart I P Q)
    (b : Family W (fun r u => P (W.scale r u)) J M)
    (e : J (0, 0) = 1) :
    ∃ ρ > (0:ℝ), ∃ N ∈ 𝓝 (1:X), ∀ r : ℝ, 0 < r → r < ρ →
      ∀ x ∈ N, ‖W.scale r⁻¹ (Q x)‖ < ρ →
        ∃ A : E →L[ℝ] E, ‖A - 1‖ < 1/8 ∧ pull W Q r x * A = 1 := by
  have l : ∀ᶠ z in 𝓝 ((0:ℝ),(0:E)), ‖J z - 1‖ < 1/8 :=
    (b.diff.sub continuousAt_const).norm.eventually (gt_mem_nhds (by simp [e]))
  obtain ⟨ρ,p,k⟩ := Metric.mem_nhds_iff.mp ((h.pull_equation W b).and l)
  refine ⟨ρ,p,_,h.right,fun r j i x m a => ?_⟩
  have d : (r,W.scale r⁻¹ (Q x)) ∈ ball ((0:ℝ),(0:E)) ρ := by
    simpa [mem_ball,Prod.dist_eq,Real.dist_eq,abs_of_pos j] using And.intro i a
  refine ⟨_,(k d).2,?_⟩
  have v := (k d).1 j.ne'
  dsimp only at v
  rwa [W.cancel j.ne',show P (Q x) = x from m] at v

end Weighted
end Horizontal
end
end LiYau
