/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.GlobalFlow

/-! # Smoothness of complete invariant flows in time -/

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
namespace Integration
open Weighted Large
omit [Fintype ι]


omit [I.Boundaryless] [FiniteDimensional ℝ E]

open Function Bundle

/-- Smooth-order version of Mathlib's `contMDiff_mulInvariantVectorField`.
Differentiate multiplication at (x,1) in the second coordinate. -/
theorem field_smooth (v : GroupLieAlgebra I X) :
    ContMDiff I I.tangent ∞ (fun x : X => (mulInvariantVectorField v x : TangentBundle I X)) := by
  let a := fun x : X => (TotalSpace.mk' E x 0 : TangentBundle I X)
  let b := fun _ : X => (TotalSpace.mk' E 1 v : TangentBundle I X)
  let D := (equivTangentBundleProd I X I X).symm
  let P := tangentMap (I.prod I) I (fun z : X × X => z.1*z.2)
  have i : CMDiff ∞ a := contMDiff_zeroSection _ _
  have j : CMDiff ∞ b := contMDiff_const
  have k : CMDiff ∞ D := contMDiff_equivTangentBundleProd_symm
  have l : CMDiff ∞ P :=
    (contMDiff_mul I ∞).contMDiff_tangentMap (by simp)
  have q := (l.comp k).comp (i.prodMk j)
  convert! q with x
  · simp [P,D,a,b]
  · simp only [comp_apply,tangentMap,P,D,a,b]
    rw [mfderiv_prod_eq_add_apply ((contMDiff_mul I ∞).mdifferentiableAt (by simp))]
    change mfderiv I I (x * ·) (1 : X) v =
      mfderiv I I (· * (1 : X)) x (0 : TangentSpace I x) + mfderiv I I (x * ·) (1 : X) v
    rw [map_zero, zero_add]

theorem line_smooth (h : Line v γ) : ContMDiff 𝓘(ℝ,ℝ) I ∞ γ := by
  rw [contMDiff_infty]
  intro n
  induction n with
  | zero => exact fun t => (h.regular t).of_le (by simp)
  | succ n ih =>
    intro t
    let e := extChartAt I (γ t)
    let D := fun x => mvfderiv I e x (mulInvariantVectorField v x)
    have c := (h.regular t).continuousAt
    let U := γ ⁻¹' (chartAt H (γ t)).source
    have o : IsOpen U := (chartAt H (γ t)).open_source.preimage
      (continuous_iff_continuousAt.mpr fun s => (h.regular s).continuousAt)
    have k (s) (i : s ∈ U) : ContMDiffAt I 𝓘(ℝ,E) ∞ e (γ s) := contMDiffAt_extChartAt' i
    have d (s) (i : s ∈ U) : HasDerivAt (e ∘ γ) (D (γ s)) s := by
      exact VectorForm.hasDerivAt_comp_of_hasMFDerivAt (h.2 s)
        ((k s i).mdifferentiableAt (by simp))
    have b : ContDiffOn ℝ n (D ∘ γ) U := by
      intro s i
      have y : ContMDiffAt I 𝓘(ℝ,E) ∞ D (γ s) :=
        (k s i).mvfderiv (field_smooth v (γ s)) (by simp)
      exact ((y.of_le (by simp : (n:WithTop ℕ∞) ≤ ∞)).comp _ (ih s)).contDiffAt.contDiffWithinAt
    have w : ContDiffOn ℝ (n+1) (e ∘ γ) U :=
      (contDiffOn_succ_iff_deriv_of_isOpen o).mpr
        ⟨fun s i => (d s i).differentiableAt.differentiableWithinAt,by simp,
          b.congr fun s i => (d s i).deriv⟩
    refine contMDiffAt_iff.mpr ⟨c,?_⟩
    simpa [mfld_simps,e,contDiffWithinAt_univ] using
      w.contDiffAt (o.mem_nhds (show t ∈ U from mem_chart_source _ _))

end Integration
end Horizontal
end
end LiYau
