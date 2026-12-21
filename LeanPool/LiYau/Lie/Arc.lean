/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.EndpointMap
public import LeanPool.LiYau.Vector.Control

/-! # Regularity and two-sided path budgets of horizontal flow arcs -/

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



/-- A horizontal curve with fixed controls is continuously differentiable near the base time. -/
theorem regular_velocity (h : ∀ᶠ s in 𝓝 t, Velocity V γ s a) :
    ContMDiffAt 𝓘(ℝ,ℝ) I 1 γ t := by
  have : LieGroup I (minSmoothness ℝ 3) X := LieGroup.of_le (n:=∞) (by simp)
  let v := ∑ i, a i • V i
  let e := extChartAt I (γ t)
  let D := fun x => mvfderiv I e x (mulInvariantVectorField v x)
  have c := HasMFDerivAt.continuousAt h.self_of_nhds
  have j : ∀ᶠ s in 𝓝 t, γ s ∈ (chartAt H (γ t)).source :=
    c.preimage_mem_nhds (chart_source_mem_nhds _ _)
  obtain ⟨U,l,o,p⟩ := _root_.mem_nhds_iff.mp (h.and j)
  have k (s) (i : s ∈ U) : ContMDiffAt I 𝓘(ℝ,E) ∞ e (γ s) :=
    contMDiffAt_extChartAt' (l i).2
  have d (s) (i : s ∈ U) : HasDerivAt (e ∘ γ) (D (γ s)) s := by
    exact VectorForm.hasDerivAt_comp_of_hasMFDerivAt (l i).1 ((k s i).mdifferentiableAt (by simp))
  have b : ContinuousOn (D ∘ γ) U := by
    intro s i
    exact (((k s i).mvfderiv (contMDiff_mulInvariantVectorField v (γ s))
      (by simp)).continuousAt.comp
      (HasMFDerivAt.continuousAt (l i).1)).continuousWithinAt
  have w : ContDiffOn ℝ (0+1) (e ∘ γ) U :=
    (contDiffOn_succ_iff_deriv_of_isOpen o).mpr
      ⟨fun s i => (d s i).differentiableAt.differentiableWithinAt,by simp,
        contDiffOn_zero.mpr (b.congr fun s i => (d s i).deriv)⟩
  refine contMDiffAt_iff.mpr ⟨c,?_⟩
  simpa [mfld_simps,e,contDiffWithinAt_univ] using w.contDiffAt (o.mem_nhds p)

theorem regular_arc (h : ∀ᶠ t in 𝓝 0, Velocity V γ t a) :
    ContMDiffAt 𝓘(ℝ, ℝ) I 1 γ 0 :=
  regular_velocity h

omit [LieGroup I ∞ X] in
/-- A two-sided horizontal arc admits travel for the absolute elapsed time near zero. -/
theorem travel_near_zero (h : ∀ᶠ t in 𝓝 0, Velocity V γ t a)
    (k : (∑ i, a i ^ 2) ≤ 1) :
    ∀ᶠ t in 𝓝 0, Travel V (γ 0) (γ t) |t| := by
  have j : ∀ᶠ t in 𝓝 0, Velocity V (fun w => γ (-w)) t (-a) := by
    filter_upwards [((continuous_neg.tendsto (0:ℝ)).eventually (by simpa using h :
      ∀ᶠ t in 𝓝 (-(0:ℝ)), Velocity V γ t a))] with t ht
    simpa using (Velocity.reverse (r:=0) (t:=t) (show Velocity V γ (0-t) a by simpa using ht))
  have v := short_arc j (by simpa using k)
  have d := eventually_nhdsWithin_iff.mp v
  have reflected : ∀ᶠ t : ℝ in 𝓝 (-(0 : ℝ)), t ∈ Ioi (0 : ℝ) →
      Travel V (γ (-0)) (γ (-t)) t := by
    simpa only [neg_zero] using d
  have e := (continuous_neg.tendsto (0 : ℝ)).eventually reflected
  filter_upwards [e, eventually_nhdsWithin_iff.mp (short_arc h k)] with t reversed forward
  rcases lt_trichotomy t 0 with negative | zero | positive
  · simpa only [neg_zero, neg_neg, abs_of_neg negative] using reversed (neg_pos.mpr negative)
  · subst t
    simpa only [abs_zero] using Travel.refl V (γ 0)
  · simpa only [abs_of_pos positive] using forward positive

omit [LieGroup I ∞ X] in
theorem arc_budget (h : ∀ᶠ t in 𝓝 0, Velocity V γ t a)
    (k : (∑ i, a i ^ 2) ≤ 1) (q : 0 < r) :
    ∀ᶠ t in 𝓝 0, ∃ s < r, Travel V (γ 0) (γ t) s := by
  filter_upwards [travel_near_zero h k, gt_mem_nhds q, lt_mem_nhds (neg_neg_of_pos q)]
    with t path upper lower
  exact ⟨|t|, abs_lt.mpr ⟨lower, upper⟩, path⟩

end Horizontal
end
end LiYau
