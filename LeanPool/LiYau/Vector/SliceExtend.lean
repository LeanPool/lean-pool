/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.SliceMotion

/-! # A transverse generator increases the dimension of a reachable slice -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace VectorForm
variable {v : Field I X} [Fintype ι] {V : ι → Field I X}
  {f g : X → ℝ} {x : X}
variable {y z : X} {r s t : ℝ} {γ : ℝ → X} {a : ι → ℝ}
variable [FiniteDimensional ℝ E] {P : Submodule ℝ E} {u w : E} {ψ : E → X}
open VectorField
local notation "J" => 𝓘(ℝ,E)
local instance : IsManifold I (minSmoothness ℝ 2) X := IsManifold.of_le (n:=∞) (by simp)
local notation "T" => 𝓘(ℝ,ℝ)
local notation "K" => ModelWithCorners.prod T I
variable {F : ℝ × X → X} {L : E →L[ℝ] ℝ} {R : E →L[ℝ] E}

theorem Slice.extend (h : LocalFlows V) (p : s < r) (a : u ∈ P)
    (c : ∀ᶠ z in 𝓝 u, ContMDiffAt J I ∞ ψ z)
    (k : ∀ᶠ z in 𝓝 u, z ∈ P → Orbit V x s (ψ z))
    (i : ι) (o : mpullback J I ψ (V i).val u ∉ P) :
    ∃ Q, P < Q ∧ Slice V x r Q := by
  have b : (mfderiv J I ψ u).IsInvertible := by
    by_contra j
    apply o
    rw [mpullback_apply,ContinuousLinearMap.inverse_of_not_isInvertible j]
    exact P.zero_mem
  obtain ⟨L,R,l,m,n,j⟩ := slice_split (E:=E) (P:=P) o a
  obtain ⟨F,e,f⟩ := h i (ψ u)
  obtain ⟨t,t₁,t₂⟩ := exists_between p
  let G := fun z => (L z,ψ (R z))
  have g : G u = (0,ψ u) := by simp [G,m,n]
  have v : Tendsto R (𝓝 u) (𝓝 u) := by simpa [n] using R.continuous.continuousAt (x:=u) |>.tendsto
  have y : ∀ᶠ z in 𝓝 u, ContMDiffAt J K ∞ G z := by
    filter_upwards [v.eventually c] with z d
    exact (L.contDiff.contMDiff z).prodMk (d.comp z (R.contDiff.contMDiff z))
  have z : Tendsto G (𝓝 u) (𝓝 (0,ψ u)) := g ▸ y.self_of_nhds.continuousAt.tendsto
  refine ⟨_,l,s+(t-s),u,F ∘ G,by linarith,?_,?_,?_,?_⟩
  · change R u ∈ P
    rwa [n]
  · exact slice_derivative_extend (v:=V i) b c.self_of_nhds m n j
      f.self_of_nhds.1 e f.self_of_nhds.2
  · filter_upwards [y,z.eventually f] with w d j
    exact j.1.comp w d
  filter_upwards [v.eventually k,z.eventually (flow_orbit i e (sub_pos.mpr t₁) f)] with w d j
  intro o
  exact (d o).comp j

end VectorForm
end
end LiYau
