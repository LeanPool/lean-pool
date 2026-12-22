/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.Graph

/-! # Smooth core and graph norm for the horizontal energy -/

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

omit [LieGroup I ∞ X] [MeasurableSpace X] [BorelSpace X] in
theorem compact (v : GroupLieAlgebra I X) (k : HasCompactSupport f) :
    HasCompactSupport (horizontal v f) :=
  HasCompactSupport.of_support_subset_isCompact k.isCompact fun _ h =>
    by_contra fun i => h (off v i)

theorem smooth_mem (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (V : ι → GroupLieAlgebra I X) (c : CMDiff ∞ f) (k : HasCompactSupport f) :
    ∃ a : Space μ V, ∀ j, ⇑(read μ V j a) =ᵐ[μ] component V f j := by
  have m (j : Option ι) : MemLp (component V f j) 2 μ := by
    cases j with
    | none => exact c.continuous.memLp_of_hasCompactSupport k
    | some i => exact (horizontal_continuous (V i) c).memLp_of_hasCompactSupport (compact _ k)
  let a : Ambient μ ι := WithLp.toLp 2 fun j => (m j).toLp _
  have s : a ∈ core μ V := ⟨f,c,k,fun j => (m j).coeFn_toLp⟩
  exact ⟨⟨a,(core μ V).le_topologicalClosure s⟩,fun j => (m j).coeFn_toLp⟩

omit [LieGroup I ∞ X] [BorelSpace X]

theorem seq (a : Space μ V) : ∃ u : ℕ → Space μ V,
    (∀ n, (u n).val ∈ core μ V) ∧ Tendsto u atTop (𝓝 a) := by
  obtain ⟨w,m,t⟩ := mem_closure_iff_seq_limit.mp
    (show a.val ∈ closure (core μ V : Set (Ambient μ ι)) from a.property)
  exact ⟨fun n => ⟨w n,(core μ V).le_topologicalClosure (m n)⟩,m,tendsto_subtype_rng.mpr t⟩

/-- The horizontal energy form on the closure of the graph of invariant derivatives. -/
def form (μ : Measure X) (V : ι → GroupLieAlgebra I X) : FormData μ (Space μ V) where
  j := read μ V none
  energy := ∑ i, (innerSL ℝ).bilinearComp (read μ V (some i)) (read μ V (some i))

theorem energy (a b : Space μ V) : (form μ V).energy a b =
    ∑ i, inner ℝ (read μ V (some i) a) (read μ V (some i) b) := by
  simp [form]

theorem energy_self (a : Space μ V) :
    (form μ V).energy a a = ∑ i, ‖read μ V (some i) a‖ ^ 2 := by
  simp only [energy,real_inner_self_eq_norm_sq]

theorem graph_norm (a : Space μ V) :
    ‖a‖^2 = ‖(form μ V).j a‖^2 + (form μ V).energy a a := by
  rw [energy_self]
  change ‖a.val‖^2 = _
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_option]
  rfl

end Horizontal
end
end LiYau
