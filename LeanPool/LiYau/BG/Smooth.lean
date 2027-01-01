/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import LeanPool.LiYau.BG.Limit

/-! # Nonnegative smooth compact test densities suffice for a kernel estimate -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)

variable {a : F} {C : ℝ}
  {p : ℝ → X → X → ℝ} (K : h.Kernel p) {s t : ℝ} {f : X → ℝ}

open Real Metric


namespace Kernel
variable {v : Lp ℝ 2 μ} {r α β : ℝ} {o : X}
include K


open scoped Manifold ContDiff
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [ChartedSpace H X] [IsManifold I ∞ X] [μ.IsOpenPosMeasure]


omit [SigmaFinite μ] in
theorem smooth_source (ht : 0 < t) (o : X) (hr : 0 < r) :
    ∃ (f : X → ℝ) (v : Lp ℝ 2 μ), CMDiff ∞ f ∧ HasCompactSupport f ∧ (∀ x, 0 ≤ f x) ∧
      (∫ x, f x ∂μ) = 1 ∧ ⇑v =ᵐ[μ] f ∧ ‖h.heat t v - K.row t o‖ ≤ r := by
  let S := K.row t ⁻¹' ball (K.row t o) r
  have a : IsOpen S := isOpen_ball.preimage (K.row_continuous ht)
  obtain ⟨U,u,b,l,j⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x:=o)) a (singleton_subset_iff.mpr (mem_ball_self (x:=K.row t o) hr))
  obtain ⟨g,c,k,s,_⟩ := exists_contMDiff_support_eq_eq_one_iff I u isClosed_singleton b
  have m : HasCompactSupport g := by rw [HasCompactSupport,tsupport,s]; exact j
  have n : 0 < ∫ x, g x ∂μ := (integral_pos_iff_support_of_nonneg
    (fun x => (k (mem_range_self x)).1) (c.continuous.integrable_of_hasCompactSupport m)).mpr
    (s.symm ▸ u.measure_pos μ ⟨o,b (mem_singleton _)⟩)
  let f := fun x => (∫ x, g x ∂μ)⁻¹ * g x
  have d : CMDiff ∞ f := contMDiff_const.mul c
  have y : HasCompactSupport f := m.mul_left
  have z : ∀ x, 0 ≤ f x := fun x => mul_nonneg (inv_nonneg.mpr n.le) (k (mem_range_self x)).1
  have w : ∫ x, f x ∂μ = 1 := by unfold f;rw [integral_const_mul,inv_mul_cancel₀ n.ne']
  have i : MemLp f 2 μ := d.continuous.memLp_of_hasCompactSupport y
  refine ⟨f,i.toLp _,d,y,z,w,i.coeFn_toLp,K.heat_test_norm h ht hr.le i.coeFn_toLp z w
    (d.continuous.integrable_of_hasCompactSupport y) ?_⟩
  intro x hx
  have h₁ : x ∈ Function.support g := right_ne_zero_of_mul hx
  rw [s] at h₁
  exact (mem_ball.mp (show K.row t x ∈ ball (K.row t o) r from l (subset_closure h₁))).le

theorem smooth_to_kernel (ht : 0 < t) (o : X)
    (b : ∀ f : X → ℝ, CMDiff ∞ f → HasCompactSupport f → (∀ x, 0 ≤ f x) →
      (∫ x, f x ∂μ) = 1 → DensityEstimate h d p t α β f) :
    ∀ᵐ x ∂μ, h.localGamma d (fun y => log (p t o y)) x ≤
      α * (deriv (fun s => p s o x) t / p t o x) + β := by
  obtain ⟨ε,_,a,l⟩ := exists_seq_strictAnti_tendsto_nhdsWithin (0:ℝ)
  choose g v c k j m e z using fun n => K.smooth_source h I (half_pos ht) o (a n)
  have w : Tendsto (fun n => h.heat (t/2) (v n)) atTop (𝓝 (K.row (t/2) o)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) z (tendsto_nhdsWithin_iff.mp l).1
  have u := K.density_limit h d (α:=α) (β:=β) (half_pos ht) e w
    (fun n => by rw [add_halves];exact b _ (c n) (k n) (j n) (m n))
  rwa [add_halves] at u

end Kernel
end
end LiYau.FormData.IsDirichlet
