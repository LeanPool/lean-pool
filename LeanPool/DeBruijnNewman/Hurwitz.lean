/-
Copyright (c) 2026 Sebastião de Abreu Cavalcante. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastião de Abreu Cavalcante
-/
module

public import LeanPool.DeBruijnNewman.Defs
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Tactic.Lemma

/-!
# Hurwitz's theorem (milestone A5)

The form used by de Bruijn: a locally uniform limit of entire functions with only real zeros
that does not vanish at `0` has only real zeros.

Proof: if `f(z₀) = 0` with `Im z₀ ≠ 0`, the zero is isolated; on a small disk around `z₀`, away
from the real axis, the `F n` do not vanish, and the maximum modulus principle for `1/F n` gives
`|F n (z₀)| ≥ min_{∂D} |F n| ≥ m/2`, while `F n (z₀) → f (z₀) = 0`.
-/

@[expose] public section

open Complex Metric Set Filter Topology

noncomputable section

namespace DBN

/-- A locally uniform limit of entire functions is entire. -/
lemma differentiable_of_tendstoLocallyUniformly {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hF : ∀ n, Differentiable ℂ (F n)) (hlim : TendstoLocallyUniformly F f atTop) :
    Differentiable ℂ f := by
  have h := (tendstoLocallyUniformlyOn_univ.mpr hlim).differentiableOn
    (Eventually.of_forall fun n ↦ (hF n).differentiableOn) isOpen_univ
  exact differentiableOn_univ.mp h

/-- **A5 (Hurwitz).** -/
theorem onlyRealZeros_of_tendstoLocallyUniformly {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hF : ∀ n, Differentiable ℂ (F n)) (hzeros : ∀ n, OnlyRealZeros (F n))
    (hlim : TendstoLocallyUniformly F f atTop) (hf0 : f 0 ≠ 0) : OnlyRealZeros f := by
  intro z₀ hz₀
  by_contra him
  have hf : Differentiable ℂ f := differentiable_of_tendstoLocallyUniformly hF hlim
  -- The zero `z₀` is isolated (otherwise `f ≡ 0`, contradicting `f 0 ≠ 0`).
  have hiso : ∀ᶠ z in 𝓝[≠] z₀, f z ≠ 0 := by
    rcases (hf.analyticAt z₀).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exfalso
      have hA : AnalyticOnNhd ℂ f univ := fun z _ ↦ hf.analyticAt z
      exact hf0 (hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
        (mem_univ z₀) h (mem_univ 0))
    · exact h
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hiso
  -- A radius `ρ` smaller than both `r` and `|Im z₀|`.
  have himpos : 0 < |z₀.im| := abs_pos.mpr him
  have hmin0 : 0 < min r |z₀.im| := lt_min hr himpos
  set ρ := min r |z₀.im| / 2 with hρ_def
  have hρ : 0 < ρ := half_pos hmin0
  have hρr : ρ < r := (half_lt_self hmin0).trans_le (min_le_left _ _)
  have hρim : ρ < |z₀.im| := (half_lt_self hmin0).trans_le (min_le_right _ _)
  -- The closed disk does not meet the real axis, so the `F n` do not vanish on it.
  have hoff : ∀ z ∈ closedBall z₀ ρ, z.im ≠ 0 := by
    intro z hz h
    have h1 : |(z - z₀).im| ≤ ‖z - z₀‖ := abs_im_le_norm (z - z₀)
    rw [sub_im, h, zero_sub, abs_neg, ← dist_eq_norm] at h1
    linarith [mem_closedBall.mp hz]
  have hFne : ∀ n, ∀ z ∈ closedBall z₀ ρ, F n z ≠ 0 :=
    fun n z hz h ↦ hoff z hz (hzeros n z h)
  -- `f` does not vanish on the sphere `|z − z₀| = ρ`.
  have hsph : ∀ z ∈ sphere z₀ ρ, f z ≠ 0 := by
    intro z hz
    have hzb : z ∈ ball z₀ r := by
      rw [mem_ball, mem_sphere.mp hz]
      exact hρr
    have hzne : z ≠ z₀ := by
      rintro rfl
      rw [mem_sphere, dist_self] at hz
      linarith
    exact hsub ⟨hzb, hzne⟩
  -- The minimum `m > 0` of `|f|` on the sphere.
  obtain ⟨zm, hzm, hmin⟩ := (isCompact_sphere z₀ ρ).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hρ.le) hf.continuous.norm.continuousOn
  set m := ‖f zm‖ with hm_def
  have hm : 0 < m := norm_pos_iff.mpr (hsph zm hzm)
  -- Uniform convergence on the closed disk; choose `n` with error `< m/2`.
  have hunif := (tendstoLocallyUniformly_iff_forall_isCompact.mp hlim) _
    (isCompact_closedBall z₀ ρ)
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.mp hunif (m / 2) (half_pos hm)).exists
  -- The maximum modulus principle for `1/F n` on the disk.
  have hdiff : DiffContOnCl ℂ (F n)⁻¹ (ball z₀ ρ) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball z₀ hρ.ne']
    intro z hz
    exact ((hF n z).inv (hFne n z hz)).differentiableWithinAt
  have hbound : ∀ z ∈ frontier (ball z₀ ρ), ‖(F n)⁻¹ z‖ ≤ 2 / m := by
    rw [frontier_ball z₀ hρ.ne']
    intro z hz
    have h1 : m ≤ ‖f z‖ := isMinOn_iff.mp hmin z hz
    have h2 : dist (f z) (F n z) < m / 2 := hn z (sphere_subset_closedBall hz)
    rw [dist_eq_norm] at h2
    have h3 : m / 2 ≤ ‖F n z‖ := by
      have := norm_sub_norm_le (f z) (F n z)
      linarith
    rw [Pi.inv_apply, norm_inv]
    have := inv_anti₀ (half_pos hm) h3
    rwa [inv_div] at this
  have hcenter := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdiff hbound
    (subset_closure (mem_ball_self hρ))
  rw [Pi.inv_apply, norm_inv] at hcenter
  have hpos : 0 < ‖F n z₀‖ := norm_pos_iff.mpr (hFne n z₀ (mem_closedBall_self hρ.le))
  have hge : m / 2 ≤ ‖F n z₀‖ := by
    rw [inv_le_comm₀ hpos (div_pos two_pos hm), inv_div] at hcenter
    exact hcenter
  -- But `F n z₀` is close to `f z₀ = 0`.
  have hlt : ‖F n z₀‖ < m / 2 := by
    have := hn z₀ (mem_closedBall_self hρ.le)
    rwa [hz₀, dist_eq_norm, zero_sub, norm_neg] at this
  linarith

end DBN
