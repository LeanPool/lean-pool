/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.InnerProductSpace.Completion
public import LeanPool.LiYau.Symbol.Graph

/-! # The completed form domain and its canonical map into L² -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
open VectorForm
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace DiffusionSymbol
variable {f g : X → ℝ} {x : X} (A : DiffusionSymbol I X)
variable [MeasurableSpace X] {μ : Measure X}
variable {A} [BorelSpace X] [IsFiniteMeasureOnCompacts μ]
open UniformSpace

/-- The completion of smooth compactly supported tests in the graph norm. -/
abbrev Space (A : DiffusionSymbol I X) (μ : Measure X) [IsFiniteMeasureOnCompacts μ] :=
  Completion (A.Test μ)

/-- The continuous map from graph-norm tests into L². -/
def Test.embed : A.Test μ →L[ℝ] Lp ℝ 2 μ :=
  value.mkContinuous 1 (fun u => by simpa only [one_mul] using contract u)

/-- The form data on the graph-norm completion of the tests. -/
def form (A : DiffusionSymbol I X) (μ : Measure X) [IsFiniteMeasureOnCompacts μ] :
    FormData μ (A.Space μ) :=
  let j : A.Space μ →L[ℝ] Lp ℝ 2 μ := Test.embed.extend Completion.toComplL
  ⟨j,innerSL ℝ - (innerSL ℝ).bilinearComp j j⟩

theorem Test.read (u : A.Test μ) : (A.form μ).j u = value u :=
  embed.extend_eq (e:=Completion.toComplL) Completion.denseRange_coe
    (Completion.isUniformInducing_coe _) u

theorem Test.ae (u : A.Test μ) : ⇑((A.form μ).j u) =ᵐ[μ] u.val := by
  rw [u.read]
  exact u.value_ae

theorem energy (a b : A.Space μ) : (A.form μ).energy a b =
    inner ℝ a b - inner ℝ ((A.form μ).j a) ((A.form μ).j b) := rfl

theorem Test.energy_eq (u v : A.Test μ) : (A.form μ).energy u v =
    ∫ x, A.pair u.val v.val x ∂μ := by
  rw [energy,Completion.inner_coe,u.inner_eq,u.read,v.read,add_sub_cancel_left]

theorem graph_norm (a : A.Space μ) :
    ‖a‖^2 = ‖(A.form μ).j a‖^2 + (A.form μ).energy a a := by
  rw [energy,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,add_sub_cancel]

theorem seq (a : A.Space μ) :
    ∃ u : ℕ → A.Test μ, Tendsto (fun n => (u n : A.Space μ)) atTop (𝓝 a) := by
  obtain ⟨w,m,t⟩ := mem_closure_iff_seq_limit.mp (Completion.denseRange_coe a)
  choose u h using m
  exact ⟨u,t.congr (fun n => (h n).symm)⟩

theorem energy_nonneg (a : A.Space μ) : 0 ≤ (A.form μ).energy a a := by
  obtain ⟨u,t⟩ := seq a
  apply ge_of_tendsto' ((((A.form μ).energy.continuous.clm_apply continuous_id).tendsto a).comp t)
  intro n
  exact (integral_nonneg (A.pair_nonneg _)).trans_eq ((u n).energy_eq _).symm

end DiffusionSymbol
end
end LiYau
