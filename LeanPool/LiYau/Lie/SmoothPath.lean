/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import LeanPool.LiYau.Smooth.L2
public import LeanPool.LiYau.Lie.Generator

/-! # Smooth lifts into the closed horizontal Sobolev graph -/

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
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
namespace Horizontal
variable [I.Boundaryless] {J : Set ℝ} {U W K : Set X} {u : ℝ → X → ℝ} {t : ℝ}

omit [Group X] [LieGroup I ∞ X] [I.Boundaryless] [BorelSpace X] [MeasurableSpace X] in
theorem slice (c : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ u.uncurry (t, x)) :
    ContMDiffAt I 𝓘(ℝ,ℝ) ∞ (u t) x :=
  c.comp x (show ContMDiffAt I (𝓘(ℝ,ℝ).prod I) ∞ (fun y => (t,y)) x from
    contMDiffAt_const.prodMk contMDiffAt_id)

theorem path (μ : Measure X) [IsFiniteMeasureOnCompacts μ] (V : ι → GroupLieAlgebra I X)
    (o : IsOpen J) (k : IsCompact K)
    (c : ∀ s ∈ J, ∀ y, ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ u.uncurry (s, y))
    (z : ∀ s ∈ J, ∀ y ∉ K, u s y = 0) :
    ∃ a : ℝ → Space μ V, ContDiffOn ℝ ∞ a J ∧ ∀ s ∈ J, ⇑((form μ V).j (a s)) =ᵐ[μ] u s := by
  have h (s) (i : s ∈ J) : CMDiff ∞ (u s) := fun y => slice (c s i y)
  have m (s) (i : s ∈ J) : tsupport (u s) ⊆ K :=
    closure_minimal (fun y hy => by_contra fun j => hy (z s i y j)) k.isClosed
  choose! a r using fun s i => smooth_mem μ V (h s i)
    (k.of_isClosed_subset (isClosed_tsupport _) (m s i))
  refine ⟨a,?_,fun s i => r s i none⟩
  have l : ContDiffOn ℝ ∞ (fun s => (a s).val) J := by
    apply (contDiffOn_piLp 2).mpr
    intro j
    apply compact_L2_smooth (I:=I) (f:=fun s => component V (u s) j) o k _ _
      (fun s i => r s i j)
    · intro s i y
      cases j with
      | none => exact c s i y
      | some w => exact smooth_family (V w) (c s i y) (Filter.Eventually.mono (o.mem_nhds i) h)
    · intro s i y hy
      cases j with
      | none => exact z s i y hy
      | some w => exact off (V w) (mt (@m s i y) hy)
  exact ((graph μ V).orthogonalProjectionOnto.contDiff.comp_contDiffOn l).congr
    fun s _ => (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (a s)).symm

end Horizontal
end
end LiYau
