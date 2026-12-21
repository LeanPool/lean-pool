/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.Contract
public import LeanPool.LiYau.Lie.EndpointMap

/-! # One regular family of paths suffices on a graded group -/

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


variable {κ : Type*} [Fintype κ] (G : Grading V κ)
include G

theorem Grading.accessible (p : 0 < r)
    (b : ∀ᶠ y in 𝓝 (1 : X), ∃ t < r, Travel V 1 y t) : Accessible V := by
  have k (n : ℕ) : ∀ᶠ y in 𝓝 (1:X), ∃ t < (1/2:ℝ)^n * r, Travel V 1 y t := by
    induction n with
    | zero => simpa using b
    | succ n ih =>
      have t : Tendsto G.T (𝓝 1) (𝓝 1) := by
        have continuousAtOne := G.T.toHomeomorph.continuous.tendsto (1 : X)
        change Tendsto (fun y : X => G.T y) (𝓝 1) (𝓝 (G.T 1)) at continuousAtOne
        rw [map_one] at continuousAtOne
        exact continuousAtOne
      filter_upwards [t.eventually ih] with y hy
      obtain ⟨s,q,w⟩ := hy
      refine ⟨s/2,by rw [pow_succ]; linarith,?_⟩
      have i := w.contract G.first G.smooth G.inverse
      simpa using i
  intro s q
  obtain ⟨n,j⟩ := exists_pow_lt_of_lt_one (div_pos q p) (by norm_num : (1/2:ℝ) < 1)
  filter_upwards [k n] with y hy
  obtain ⟨u,l,w⟩ := hy
  exact ⟨u,l.trans ((lt_div_iff₀ p).mp j),w⟩

variable [IsTopologicalGroup X] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem Grading.endpoint (h : RegularEndpoint V F r) : Accessible V := by
  obtain ⟨s,l,w⟩ := h.near.self_of_nhds
  exact G.accessible (w.nonneg.trans_lt l) h.near

omit [FiniteDimensional ℝ E] in
theorem Grading.closed_cover [LocallyCompactSpace X] (K : ℕ → Set X) (c : ∀ n, IsClosed (K n))
    (u : ⋃ n, K n = univ) (l : ∀ n, ∃ r : ℝ, ∀ x ∈ K n, ∃ t < r, Travel V 1 x t) :
    Accessible V := by
  obtain ⟨n,x,i⟩ := nonempty_interior_of_iUnion_of_closed c u
  obtain ⟨M,b⟩ := l n
  obtain ⟨s,p,k⟩ := b x (interior_subset i)
  have j : Tendsto (fun y => x*y) (𝓝 (1:X)) (𝓝 x) := by
    simpa using! (continuous_const.mul continuous_id : Continuous (fun y : X => x*y)).tendsto 1
  apply G.accessible (show 0 < 2*M by linarith [k.nonneg])
  filter_upwards [j (mem_interior_iff_mem_nhds.mp i)] with y hy
  obtain ⟨t,q,w⟩ := b (x*y) hy
  exact ⟨s+t,by linarith,by simpa using (k.reverse.join w).shift x⁻¹⟩

end Horizontal
end
end LiYau
