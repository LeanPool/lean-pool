/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.Bump
public import LeanPool.LiYau.Vector.Direction

/-! # Subtracting a smooth test inside a relatively compact neighborhood -/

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
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
variable {α : ι → ℝ} {A χ : X → ℝ} {ψ : ℝ → ℝ} {M : ℝ}
variable [IsFiniteMeasureOnCompacts μ] [FiniteDimensional ℝ E] [LocallyCompactSpace X]
  [SecondCountableTopology X] {U : Set X} {r B δ : ℝ} {a : Space μ V}

theorem subtract_test (k : IsCompact (closure U)) (c : CMDiff ∞ g) (α : ι → ℝ)
    (e : ∀ᵐ z ∂μ, z ∈ U → read μ V none a z = f z) :
    ∃ b : Space μ V, (∀ᵐ z ∂μ, z ∈ U → read μ V none b z = (f-g) z) ∧
      ∀ᵐ z ∂μ, z ∈ U → direction μ V α b z = direction μ V α a z - horizontal (along V α) g z := by
  obtain ⟨ψ,d,l,_,_,p⟩ := bump I k isOpen_univ (subset_univ _)
  obtain ⟨w,j⟩ := smooth_mem μ V (d.mul c) l.mul_right
  have t (z) (hz : z ∈ U) : ψ*g =ᶠ[𝓝 z] g := by
    filter_upwards [p z (subset_closure hz)] with y hy
    rw [Pi.mul_apply,hy,Pi.one_apply,one_mul]
  have q : ⇑(read μ V none w) =ᵐ[μ] ψ*g := j none
  refine ⟨a-w,?_,?_⟩
  · rw [map_sub]
    filter_upwards [Lp.coeFn_sub (read μ V none a) (read μ V none w),e,q] with z h r s hz
    rw [h,Pi.sub_apply,r hz,s,(t z hz).self_of_nhds]
    rfl
  rw [map_sub]
  filter_upwards [Lp.coeFn_sub (direction μ V α a) (direction μ V α w),direction_core α j]
    with z h y hz
  rw [h,Pi.sub_apply,y,horizontal_congr _ (t z hz)]

omit [BorelSpace X] [IsFiniteMeasureOnCompacts μ] [FiniteDimensional ℝ E]
  [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem direction_unit (a : Space μ V) (j : (∑ i, α i ^ 2) ≤ 1) :
    ∀ᵐ z ∂μ, (∑ i, (read μ V (some i) a z)^2) ≤ 1 → direction μ V α a z ≤ 1 := by
  filter_upwards [direction_ae α a] with z h p
  rw [h]
  apply le_of_sq_le_sq _ zero_le_one
  rw [one_pow]
  exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ α
    (fun i => read μ V (some i) a z)).trans ((mul_le_of_le_one_left
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) j).trans p)

end VectorForm
end
end LiYau
