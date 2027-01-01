/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Group.UnitAverage
public import LeanPool.LiYau.Lie.Pointwise
public import LeanPool.LiYau.Lie.Probability

/-! # The intrinsic metric can be computed using smooth horizontal test functions -/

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
namespace FormData.IsDirichlet
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} {h : D.IsDirichlet} {p : ℝ → X → X → ℝ}
  {a b : F}
variable [FiniteDimensional ℝ E] [SecondCountableTopology X] [LocallyCompactSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
namespace HorizontalForm
variable (B : HorizontalForm D V)
include B
variable [I.Boundaryless] [IsTopologicalGroup X] [μ.IsMulLeftInvariant]
  [μ.IsOpenPosMeasure]

omit [I.Boundaryless] [IsTopologicalGroup X] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] in
theorem smooth_admissible (u : CMDiff ∞ f) (q : ∀ y, horizontalPair V f f y ≤ 1) :
    h.Admissible d f := by
  refine ⟨u.continuous,?_,(B.gamma_smooth d u).mono fun x hx => hx.trans_le (q x)⟩
  intro x _
  obtain ⟨φ,U,c,k,o,j,l⟩ := smooth_bump I (isCompact_singleton (x:=x))
  obtain ⟨a,e⟩ := B.mem _ (c.mul u) k.mul_right
  refine ⟨U,o,j (mem_singleton _),a,?_⟩
  filter_upwards [e] with y hy hz
  rw [hy,Pi.mul_apply,show φ y = 1 from l hz,one_mul]

theorem smooth_approx (a : h.Admissible d f) {M : ℝ} (b : ∀ x, |f x| ≤ M)
    (x y : X) {r : ℝ} (j : r < f x - f y) :
    ∃ g : X → ℝ, ContMDiff I 𝓘(ℝ,ℝ) ∞ g ∧ (∀ w, horizontalPair V g g w ≤ 1) ∧ r < g x - g y := by
  have i : Continuous (fun z : X => f (z⁻¹*x) - f (z⁻¹*y)) :=
    (a.1.comp (continuous_inv.mul continuous_const)).sub
      (a.1.comp (continuous_inv.mul continuous_const))
  obtain ⟨s,p,q⟩ := exists_between j
  have k : {z : X | s < f (z⁻¹*x) - f (z⁻¹*y)} ∈ 𝓝 (1:X) :=
    i.continuousAt.preimage_mem_nhds (lt_mem_nhds (by simpa using q))
  obtain ⟨ν,C,n,l,c,t,u⟩ := smooth_probability μ I k
  let g := fun w => ∫ z, f (z⁻¹*w) ∂ν
  have H : ContMDiff I 𝓘(ℝ,ℝ) ∞ g := u _ a.1
  refine ⟨g,H,?_,?_⟩
  · intro w
    obtain ⟨U,o,j,_,p⟩ := exists_open_between_and_isCompact_closure
      (isCompact_singleton (x:=w)) isOpen_univ (subset_univ _)
    have J := (B.left (h:=h)).unit_average h d a b o p l t
    exact B.pointwise (f:=g) (g:=fun _ => 1) (x:=w) d (o.mem_nhds (j (mem_singleton _)))
      (Eventually.of_forall fun y => H y)
      continuousAt_const J
  have A (w : X) : Integrable (fun z => f (z⁻¹*w)) ν :=
    (integrable_const M).mono' (a.1.comp (continuous_inv.mul continuous_const)).aestronglyMeasurable
      (Eventually.of_forall fun z => show ‖f (z⁻¹*w)‖ ≤ M from b _)
  unfold g
  rw [← integral_sub (A x) (A y)]
  apply p.trans_le
  simpa using integral_mono_ae (integrable_const s) ((A x).sub (A y))
    (t.mono fun z hz => (show s < f (z⁻¹*x) - f (z⁻¹*y) from c hz).le)

end HorizontalForm
end FormData.IsDirichlet
end
end LiYau
