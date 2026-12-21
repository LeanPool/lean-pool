/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.GeneratedLY
public import LeanPool.LiYau.Lie.AdRank

/-! # Local and global doubling characterized by simultaneous heat estimates -/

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


theorem ControlDistance.local_of_kernel {a b δ : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hd : 0 < δ)
    (l₀ : KernelEstimate μ V a b δ) : ∃ R > 0, ∃ c ≥ 1, VolumeBound μ R c := by
  obtain ⟨p,K,L⟩ := l₀
  let : IsIsometricSMul X X := A.isometric
  let : CompleteSpace X := complete_left X
  let R := √(a/(b+1))
  have q : 0 < R := by unfold R; positivity
  have t : b ≤ a/R^2 := by
    unfold R
    rw [Real.sq_sqrt (by positivity),div_div_eq_mul_div,mul_div_cancel_left₀ _ ha.ne']
    linarith
  have m := (identify μ V).intrinsic (dirichlet μ V) A.metric
  let C := vg a δ (thetaA a) 2 (2 * √a)
  refine ⟨R,q,max 1 C,le_max_left _ _,?_⟩
  have l : KernelEstimate μ V a (a/R^2) δ := by
    refine ⟨p,K,fun s hs x => ?_⟩
    filter_upwards [L s hs x] with y hy
    exact hy.trans (add_le_add (add_le_add le_rfl t) le_rfl)
  obtain ⟨_,H,w⟩ := l
  intro x s hs j
  exact ((H.LY_to_doubling_wbe _ _ m ha hd q w).1 x s hs j).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right 1 C)) _)

theorem ControlDistance.local_iff (μ : Measure X) [μ.IsHaarMeasure] :
    (∃ R > 0, ∃ c ≥ 1, VolumeBound μ R c) ↔
      ∃ a b δ, 0 < a ∧ 0 ≤ b ∧ 1 ≤ δ ∧ Estimates μ V a b δ := by
  constructor
  · rintro ⟨R,p,c,j,l⟩
    exact ⟨_,_,_,localGroupA_pos j,div_nonneg (localGroupA_pos j).le (sq_nonneg _),
      localGroupDelta_one j,A.estimates j l p⟩
  rintro ⟨a,b,δ,ha,hb,hd,L⟩
  exact A.local_of_kernel ha hb (zero_lt_one.trans_le hd) L.1

theorem ControlDistance.global_iff (μ : Measure X) [μ.IsHaarMeasure] :
    (∃ c ≥ 1, ∀ r > 0, VolumeBound μ r c) ↔
      ∃ a δ, 0 < a ∧ 1 ≤ δ ∧ Estimates μ V a 0 δ := by
  constructor
  · rintro ⟨c,hc,k⟩
    exact ⟨_,_,localGroupA_pos hc,localGroupDelta_one hc,A.estimates_zero hc k⟩
  rintro ⟨a,δ,h,d,l⟩
  exact (A.doubling_iff μ).mpr ⟨a,δ,h,d,l.1⟩

omit A
variable [PreconnectedSpace X] (h : Generates V)
include h

theorem Generates.doubling (μ : Measure X) [μ.IsHaarMeasure] :
    let : MetricSpace X := h.metric
    ((∃ R > 0, ∃ c ≥ 1, VolumeBound μ R c) ↔
      ∃ a b δ, 0 < a ∧ 0 ≤ b ∧ 1 ≤ δ ∧ Estimates μ V a b δ) ∧
    ((∃ c ≥ 1, ∀ r > 0, VolumeBound μ r c) ↔
      ∃ a δ, 0 < a ∧ 1 ≤ δ ∧ Estimates μ V a 0 δ) := by
  have l := h.control
  intro
  have k : ControlDistance V := l
  exact ⟨k.local_iff μ,k.global_iff μ⟩

end Horizontal
end
end LiYau
