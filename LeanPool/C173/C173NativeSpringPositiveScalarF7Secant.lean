/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173SpringLocalization
public import LeanPool.C173.C173NativeProfileScaledSpringAnchor
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith

/-! # The genuine local F7 lower bound from a tested native anchor -/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology
namespace C173.SpringBridge
open C173.Call47

/-- Local physical-box F7 scalar secant, consuming positivity of the actual
tested reduced spring anchor.
The derivative
is required only on a neighborhood of the chart anchor with g>0; no
unphysical global derivative outside the compact chosen box is assumed. -/
theorem native_spring_local_F7_secant_from_positive_scalar_anchor
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {κ : ℝ} (F P P₁ P₂ : ℝ × ℝ → E)
    (probe : E →L[ℝ] ℝ)
    (hPos : 0 < probe ((1 / 2 : ℝ) • P₂ (0, κ)))
    (hC : ContinuousAt P₂ (0, κ))
    (hBase : ∀ᶠ k in 𝓝 κ, P (0, k) = 0 ∧ P₁ (0, k) = 0)
    (hDeriv : ∀ᶠ p in 𝓝 ((0, κ) : ℝ × ℝ),
      HasDerivAt (fun g : ℝ => P (g,p.2)) (P₁ p) p.1 ∧
      HasDerivAt (fun g : ℝ => P₁ (g,p.2)) (P₂ p) p.1)
    (hChart : ∀ᶠ p in 𝓝 ((0,κ):ℝ × ℝ), 0 < p.1 →
      HasDerivAt (fun k : ℝ => F (p.1,k)) (P p) p.2) :
    ∃ ε > 0, ∃ c > 0, ∀ g ∈ Icc 0 ε, ∀ k ∈ Icc (κ-ε) (κ+ε),
      c*g^2*|k-κ| ≤ |probe (F (g,k))-probe (F (g,κ))| := by
  let D (p : ℝ × ℝ) :=
    if 0 < p.1 then (p.1^2)⁻¹ • P p else (1/2:ℝ) • P₂ (0,p.2)
  have hD : ContinuousAt D (0,κ) ∧ D (0,κ) = (1/2:ℝ) • P₂ (0,κ) ∧
      ∀ p : ℝ × ℝ, 0 < p.1 → p.1^2 • D p = P p :=
    nativeProfile_joint_scaled_second_anchor P P₁ P₂ hC hBase hDeriv
  have hAnchor : 0 < probe (D (0,κ)) := by
    rw [hD.2.1]
    exact hPos
  let c := probe (D (0,κ))/2
  have hc : 0 < c := half_pos hAnchor
  have hC' : ContinuousAt (fun p => probe (D p)) (0,κ) :=
    probe.continuous.continuousAt.comp hD.1
  have hcE : ∀ᶠ p in 𝓝 ((0:ℝ),κ), c < probe (D p) :=
    hC'.eventually (Ioi_mem_nhds (half_lt_self hAnchor))
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff_ball.mp (hcE.and hChart)
  let ε := r/2
  have hε : 0 < ε := half_pos hr
  refine ⟨ε,hε,c,hc,?_⟩
  intro g hg k hk
  by_cases hg₀ : g = 0
  · rw [hg₀,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_mul]
    exact abs_nonneg _
  have hg' : 0 < g := lt_of_le_of_ne hg.1 (Ne.symm hg₀)
  have inBall (z : ℝ) (hz : z ∈ Icc (κ-ε) (κ+ε)) :
      (g,z) ∈ Metric.ball ((0:ℝ),κ) r := by
    rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,abs_of_nonneg hg.1]
    apply max_lt
    · exact hg.2.trans_lt (half_lt_self hr)
    · apply abs_lt.mpr
      constructor <;> linarith [hz.1,hz.2,show ε = r/2 from rfl]
  let f (z : ℝ) := probe (F (g,z))
  have dif (z : ℝ) (hz : z ∈ Icc (κ-ε) (κ+ε)) :
      HasDerivAt f (g^2*probe (D (g,z))) z := by
    have h := (hr' (g,z) (inBall z hz)).2 hg'
    have d := (probe.hasFDerivAt).comp_hasDerivAt z h
    rw [← hD.2.2 (g,z) hg',map_smul] at d
    exact d
  have fc : ContinuousOn f (Icc (κ-ε) (κ+ε)) :=
    fun z hz => (dif z hz).continuousAt.continuousWithinAt
  have fd : DifferentiableOn ℝ f (Ioo (κ-ε) (κ+ε)) :=
    fun z hz => (dif z ⟨hz.1.le,hz.2.le⟩).differentiableAt.differentiableWithinAt
  have fs : ∀ z ∈ Ioo (κ-ε) (κ+ε), c*g^2 ≤ deriv f z := by
    intro z hz
    have hz' : z ∈ Icc (κ-ε) (κ+ε) := ⟨hz.1.le,hz.2.le⟩
    rw [(dif z hz').deriv,mul_comm c]
    exact mul_le_mul_of_nonneg_left (hr' (g,z) (inBall z hz')).1.le (sq_nonneg _)
  exact C173.SpringProfile.probe_secant fc fd fs
    ⟨sub_le_self _ hε.le,le_add_of_nonneg_right hε.le⟩ hk

end C173.SpringBridge
