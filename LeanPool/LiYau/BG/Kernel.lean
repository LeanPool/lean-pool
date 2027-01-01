/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.BG.Smooth
public import LeanPool.LiYau.BGLY
public import LeanPool.LiYau.Form.IntrinsicAP

/-! # Li–Yau from a short-time semigroup estimate on positive test densities -/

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

variable (m : h.Intrinsic d) [CompleteSpace X] {δ ρ : ℝ} {a b : ℝ → ℝ}
include m


omit K m [FiniteDimensional ℝ E] [IsManifold I ∞ X] [CompleteSpace X] [μ.IsOpenPosMeasure] in
private theorem fix_coeff {g v : ℝ} (ht : 0 < t) (c : 0 ≤ C)
    (u : 1 ≤ α) (w : α ≤ δ) (k : β ≤ C / t)
    (i : 0 ≤ g) (j : g ≤ α * v + β) : g ≤ δ*v + δ*C/t := by
  have y : 0 < α := by linarith
  have q : 1 ≤ δ/α := (one_le_div y).mpr w
  have r : δ/α ≤ δ := div_le_self (by linarith) u
  calc
    _ ≤ δ/α * g := le_mul_of_one_le_left i q
    _ ≤ δ/α * (α*v + C/t) := mul_le_mul_of_nonneg_left (j.trans (by gcongr)) (by linarith)
    _ = δ*v + δ/α*(C/t) := by rw [mul_add,← mul_assoc,div_mul_cancel₀ _ y.ne']
    _ ≤ _ := by rw [mul_div_assoc];gcongr

omit [FiniteDimensional ℝ E] [IsManifold I ∞ X] in
theorem variable_kernel_LY (c : 0 < C) (q : 0 ≤ ρ) (j : 1 ≤ δ)
    (u : ∀ t > 0, ρ * t < 1 → 1 ≤ a t ∧ a t ≤ δ ∧ b t ≤ C / t)
    (l : ∀ t > 0, ρ * t < 1 → ∀ x : X,
      ∀ᵐ y ∂μ, h.localGamma d (fun z => log (p t x z)) y ≤
        a t * (deriv (fun s => p s x y) t / p t x y) + b t) :
    h.HasLY d p (δ*C) (δ*C*ρ) δ := by
  have k (t) (ht : 0 < t) (i : ρ*t < 1) (x : X) :
      ∀ᵐ y ∂μ, h.localGamma d (fun z => log (p t x z)) y ≤
        δ * (deriv (fun s => p s x y) t / p t x y) + δ*C/t := by
    obtain ⟨r,s,w⟩ := u t ht i
    filter_upwards [l t ht i x] with y hy
    exact fix_coeff ht c.le r s w (h.localGamma_nonneg d _ _) hy
  rcases q.eq_or_lt with e|e
  · subst ρ
    intro t ht x
    simpa using k t ht (by simp) x
  let : GeodesicSpace X := h.intrinsic_geodesic d m
  let G := K.intrinsicHeat h d m
  apply (K.intrinsicHeat_LY_iff h d m ..).mp
  have y : δ*C*ρ = 0 + δ*C/(1/ρ) := by field_simp;ring
  rw [y]
  apply G.LY_of_small_times (by have := zero_lt_one.trans_le j; positivity)
    (zero_lt_one.trans_le j) (by positivity)
  intro t ht ht₁ x
  have v := k t ht (by rw [mul_comm];exact (lt_div_iff₀ e).mp ht₁) x
  have z : G.logp x t = fun y => log (p t x y) := by
    unfold HeatKernelSpace.logp G
    rw [K.intrinsicHeat_pos_eq h d m ht]
  rw [z]
  refine ⟨K.log_local h d ht x,?_⟩
  filter_upwards [v] with y hy
  have d₁ : G.logp' x t y = deriv (fun s => p s x y) t / p t x y := by
    unfold HeatKernelSpace.logp' G
    rw [K.intrinsicHeat_pos_eq h d m ht]
    exact congrArg (· / p t x y) (congrFun (iteratedDeriv_one (f := fun s => p s x y)) t)
  rw [d₁,add_zero]
  exact hy

theorem semigroup_LY (c : 0 < C) (q : 0 ≤ ρ) (j : 1 ≤ δ)
    (u : ∀ t > 0, ρ * t < 1 → 1 ≤ a t ∧ a t ≤ δ ∧ b t ≤ C / t)
    (l : ∀ t > 0, ρ * t < 1 → ∀ f : X → ℝ, CMDiff ∞ f → HasCompactSupport f →
      (∀ x, 0 ≤ f x) → (∫ x, f x ∂μ) = 1 → DensityEstimate h d p t (a t) (b t) f) :
    h.HasLY d p (δ*C) (δ*C*ρ) δ := by
  exact K.variable_kernel_LY h d m c q j u
    (fun t ht i x => K.smooth_to_kernel h d I ht x (l t ht i))

end Kernel
end
end LiYau.FormData.IsDirichlet
