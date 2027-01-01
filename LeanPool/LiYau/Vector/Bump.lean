/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import LeanPool.LiYau.Vector.Core

/-! # Localized perturbations of smooth upper tests -/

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
variable {y z : X} {r : ℝ} {a : ι → ℝ}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {φ : X → F}
variable [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  {K U : Set X}

theorem bump (I : ModelWithCorners ℝ E H) [IsManifold I ∞ X]
    (k : IsCompact K) (o : IsOpen U) (s : K ⊆ U) :
    ∃ χ : X → ℝ, CMDiff ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      (∀ z, χ z ∈ Icc (0:ℝ) 1) ∧ ∀ z ∈ K, χ =ᶠ[𝓝 z] 1 := by
  obtain ⟨V,u,p,t,l⟩ := exists_open_between_and_isCompact_closure k o s
  obtain ⟨W,w,j,a,b⟩ := exists_open_between_and_isCompact_closure l o t
  obtain ⟨χ,c,h,e,m⟩ := exists_contMDiff_support_eq_eq_one_iff I w isClosed_closure j
  refine ⟨χ,c,by rw [HasCompactSupport,tsupport,e]; exact b,by rw [tsupport,e]; exact a,
    fun z => h (mem_range_self z),?_⟩
  intro z hz
  filter_upwards [u.mem_nhds (p hz)] with y hy
  exact (m y).mp (subset_closure hy)

omit [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem perturb_diff (v : Field I X) (c : CMDiff ∞ f) (b : CMDiff ∞ g) (r : ℝ) (x : X) :
    horizontal v (f - (fun _ => r)*g) x = horizontal v f x - r * horizontal v g x := by
  have t := horizontal_mul v (contMDiff_const (c:=r)) b x
  simp only [horizontal, mvfderiv_const, zero_apply, mul_zero, add_zero] at t
  unfold horizontal
  rw [mvfderiv_sub ((c x).mdifferentiableAt (by simp))
    (((contMDiff_const (c:=r)).mul b x).mdifferentiableAt (by simp))]
  change _ - mvfderiv I ((fun _ => r)*g) x (v.val x) = _
  rw [t]
  rfl

omit [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem shift_diff (v : Field I X) (c : CMDiff ∞ f) (r : ℝ) (x : X) :
    horizontal v (f + fun _ => r) x = horizontal v f x := by
  unfold horizontal
  rw [mvfderiv_add ((c x).mdifferentiableAt (by simp)) mdifferentiableAt_const,
    mvfderiv_const,add_zero]

end VectorForm
end
end LiYau
