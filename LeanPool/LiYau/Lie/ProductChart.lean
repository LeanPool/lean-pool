/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.Mixed

/-! # Partial differentials of the local product at the identity -/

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


open VectorField
namespace Bracket
variable [I.Boundaryless]
omit [Fintype ι]
local notation "φ" => extChartAt I (1:X)
local notation "o" => (extChartAt I (1:X)) 1
local notation "ι₁" => tangentSpaceCastModel I (1:X)

/-- Group multiplication written in the extended chart at the identity. -/
def product (I : ModelWithCorners ℝ E H) (X : Type*) [MetricSpace X]
    [ChartedSpace H X] [Group X] (q : E × E) : E :=
  let e := extChartAt I (1:X)
  e (e.symm q.1 * e.symm q.2)

theorem product_smooth : ContDiffAt ℝ ∞ (product I X) (o,o) := by
  have b : ContMDiffAt 𝓘(ℝ,E) I ∞ (φ).symm o :=
    (contMDiffOn_extChartAt_symm _).contMDiffAt (extChartAt_target_mem_nhds _)
  have m : ContMDiffAt 𝓘(ℝ,E × E) I ∞ (fun p => (φ).symm p.1 * (φ).symm p.2) (o,o) :=
    (b.comp (f:=Prod.fst) (o,o) (contDiff_fst.contDiffAt.contMDiffAt)).mul
      (b.comp (f:=Prod.snd) (o,o) (contDiff_snd.contDiffAt.contMDiffAt))
  have c : ContMDiffAt I 𝓘(ℝ,E) ∞ φ ((φ).symm o * (φ).symm o) := by
    rw [(φ).left_inv (mem_extChartAt_source _),one_mul]
    exact contMDiffAt_extChartAt
  exact (c.comp (f:=fun p : E × E => (φ).symm p.1 * (φ).symm p.2) (o,o) m).contDiffAt

omit [LieGroup I ∞ X] in
theorem derivative {f : X → E} (h : MDifferentiableAt I 𝓘(ℝ, E) f 1)
    (w : GroupLieAlgebra I X) :
    fderiv ℝ (f ∘ (φ).symm) o (ι₁ w) = mvfderiv I f 1 w := by
  have j := h.hasMFDerivAt.2
  rw [I.range_eq_univ,hasFDerivWithinAt_univ] at j
  simp only [writtenInExtChartAt,extChartAt_model_space_eq_id] at j
  erw [j.fderiv]
  rfl

omit [I.Boundaryless] [LieGroup I ∞ X]
theorem partial_left {z : E} (k : DifferentiableAt ℝ (product I X) (z, o))
    (v : E) :
    fderiv ℝ (product I X) (z,o) (0,v) =
      fderiv ℝ ((φ ∘ ((φ).symm z * ·)) ∘ (φ).symm) o v := by
  have b := (hasFDerivAt_const (𝕜:=ℝ) z o).prodMk (hasFDerivAt_id (𝕜:=ℝ) o)
  exact congrArg (fun L : E →L[ℝ] E => L v) (k.hasFDerivAt.comp o b).fderiv.symm

theorem partial_right {z : E} (k : DifferentiableAt ℝ (product I X) (o, z))
    (v : E) :
    fderiv ℝ (product I X) (o,z) (v,0) =
      fderiv ℝ ((φ ∘ (· * (φ).symm z)) ∘ (φ).symm) o v := by
  have b := (hasFDerivAt_id (𝕜:=ℝ) o).prodMk (hasFDerivAt_const (𝕜:=ℝ) z o)
  exact congrArg (fun L : E →L[ℝ] E => L v)
    (k.hasFDerivAt.comp (f:=fun u => (u,z)) o b).fderiv.symm

end Bracket
end Horizontal
end
end LiYau
