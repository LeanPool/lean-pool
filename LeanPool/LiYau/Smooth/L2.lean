/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import LeanPool.LiYau.Smooth.L2Derivative
public import LeanPool.LiYau.Smooth.Parameter

/-! # Joint smoothness and common compact support give a smooth L² path -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
  {J : Set ℝ} {K : Set X} {f g : ℝ → X → ℝ} {t : ℝ}
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H X]
  [IsManifold I ∞ X]

/-- The scalar time derivative evaluated at a fixed spatial point. -/
def timeD (f : ℝ → X → ℝ) (t : ℝ) (x : X) := deriv (fun s => f s x) t

omit [MeasurableSpace X] [BorelSpace X] in
theorem timeD_smooth {x : X}
    (c : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ f.uncurry (t, x)) :
    ContMDiffAt (𝓘(ℝ,ℝ).prod I) 𝓘(ℝ,ℝ) ∞ (timeD f).uncurry (t,x) :=
  (smooth_partial c).clm_apply (contMDiffAt_const (c:=(1:ℝ)))

omit [MeasurableSpace X] [BorelSpace X] [IsManifold I ∞ X] in
theorem timeD_has {x : X}
    (c : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ f.uncurry (t, x)) :
    HasDerivAt (fun s => f s x) (timeD f t x) t := by
  have r : ContMDiffAt 𝓘(ℝ,ℝ) (𝓘(ℝ,ℝ).prod I) ∞ (fun s => (s,x)) t :=
    contMDiffAt_id.prodMk contMDiffAt_const
  exact ((contMDiffAt_iff_contDiffAt.mp (c.comp t r)).differentiableAt (by simp)).hasDerivAt

theorem compact_L2_smooth (o : IsOpen J) (k : IsCompact K)
    (c : ∀ t ∈ J, ∀ x, ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ f.uncurry (t, x))
    (z : ∀ t ∈ J, ∀ x ∉ K, f t x = 0)
    {v : ℝ → Lp ℝ 2 μ} (e : ∀ t ∈ J, ⇑(v t) =ᵐ[μ] f t) :
    ContDiffOn ℝ ∞ v J := by
  have step {g : ℝ → X → ℝ} {u : ℝ → Lp ℝ 2 μ}
      (a : ∀ t ∈ J, ∀ x, ContMDiffAt (𝓘(ℝ,ℝ).prod I) 𝓘(ℝ,ℝ) ∞ g.uncurry (t,x))
      (b : ∀ t ∈ J, ∀ x ∉ K, g t x = 0) (r : ∀ t ∈ J, ⇑(u t) =ᵐ[μ] g t) :
      DifferentiableOn ℝ u J ∧ (∀ t ∈ J, ∀ x ∉ K, timeD g t x = 0) ∧
        ∀ t ∈ J, ⇑(deriv u t) =ᵐ[μ] timeD g t := by
    have h (s) (i : s ∈ J) (x) (hx : x ∉ K) : timeD g s x = 0 :=
      (timeD_has (a s i x)).unique ((hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.mono (o.mem_nhds i) fun y hy => b y hy x hx))
    have l (s) (i : s ∈ J) : ∃ w, HasDerivAt u w s ∧ ⇑w =ᵐ[μ] timeD g s := by
      have y : Continuous (timeD g s) := continuous_iff_continuousAt.mpr fun x =>
        (timeD_smooth (a s i x)).continuousAt.comp_of_eq
          (show ContinuousAt (fun y => (s, y)) x from
            continuousAt_const.prodMk_nhds continuousAt_id) rfl
      have m : MemLp (timeD g s) 2 μ :=
        y.memLp_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact k
          (fun x hx => by_contra fun j => hx (h s i x j)))
      exact ⟨m.toLp _,compact_L2_deriv o i k (fun x _ => (timeD_smooth (a s i x)).continuousAt)
        (fun y hy x _ => timeD_has (a y hy x)) b (h s i) r m.coeFn_toLp,m.coeFn_toLp⟩
    refine ⟨fun s i => (l s i).choose_spec.1.differentiableAt.differentiableWithinAt,
      h, fun s i => ?_⟩
    rw [(l s i).choose_spec.1.deriv]
    exact (l s i).choose_spec.2
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing f v with
  | zero => simpa only [Nat.cast_zero,contDiffOn_zero] using (step c z e).1.continuousOn
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen o]
    obtain ⟨d,y,h⟩ := step c z e
    exact ⟨d,by simp,ih (fun s i x => timeD_smooth (c s i x)) y h⟩

end
end LiYau
