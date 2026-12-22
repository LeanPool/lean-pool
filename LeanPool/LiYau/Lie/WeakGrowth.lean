/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.DoublingIff

/-! # Weak Li–Yau and volume growth when the horizontal heat has a kernel -/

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
variable [I.Boundaryless] [IsTopologicalGroup X] [FiniteDimensional ℝ E]
  [LocallyCompactSpace X] [SecondCountableTopology X] [μ.IsHaarMeasure]
variable {J : Set ℝ} {U W K : Set X} {u : ℝ → X → ℝ} {t : ℝ}
open FormData.IsDirichlet FormData.IsDirichlet.Kernel FormData.IsDirichlet.HorizontalForm
variable {R c : ℝ} (A : ControlDistance V)
include A



theorem ControlDistance.weak_kernel {a b δ : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hd : 0 < δ) :
    KernelEstimate μ V a b δ ↔ (∃ p, (dirichlet μ V).Kernel p) ∧ WeakEstimate μ V a b δ := by
  let : IsIsometricSMul X X := A.isometric
  let : CompleteSpace X := complete_left X
  have m := (identify μ V).intrinsic (dirichlet μ V) A.metric
  constructor
  · rintro ⟨p,K,L⟩
    exact ⟨⟨p,K⟩,(K.weak_LY_iff _ m ha hb hd).mp L⟩
  rintro ⟨⟨p,K⟩,L⟩
  exact ⟨p,K,K.of_weak_LY _ L⟩

theorem ControlDistance.weak_global (μ : Measure X) [μ.IsHaarMeasure] :
    (∃ c ≥ 1, ∀ r > 0, VolumeBound μ r c) ↔
      (∃ p, (dirichlet μ V).Kernel p) ∧ ∃ a δ, 0 < a ∧ 1 ≤ δ ∧ WeakEstimate μ V a 0 δ := by
  rw [A.doubling_iff μ]
  constructor
  · rintro ⟨a,δ,h,d,l⟩
    obtain ⟨k,w⟩ := (A.weak_kernel h le_rfl (zero_lt_one.trans_le d)).mp l
    exact ⟨k,a,δ,h,d,w⟩
  rintro ⟨k,a,δ,h,d,l⟩
  exact ⟨a,δ,h,d,(A.weak_kernel h le_rfl (zero_lt_one.trans_le d)).mpr ⟨k,l⟩⟩

theorem ControlDistance.weak_local (μ : Measure X) [μ.IsHaarMeasure] :
    (∃ R > 0, ∃ c ≥ 1, VolumeBound μ R c) ↔
      (∃ p, (dirichlet μ V).Kernel p) ∧
      ∃ a b δ, 0 < a ∧ 0 ≤ b ∧ 1 ≤ δ ∧ WeakEstimate μ V a b δ := by
  constructor
  · intro q
    obtain ⟨a,b,δ,h,j,d,⟨p,K,_⟩,l,_⟩ := (A.local_iff μ).mp q
    exact ⟨⟨p,K⟩,a,b,δ,h,j,d,l⟩
  rintro ⟨k,a,b,δ,ha,hb,hd,l⟩
  exact A.local_of_kernel ha hb (zero_lt_one.trans_le hd)
    ((A.weak_kernel ha hb (zero_lt_one.trans_le hd)).mpr ⟨k,l⟩)

end Horizontal
end
end LiYau
