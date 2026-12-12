/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileMatchedF9Trial
public import LeanPool.C173.C173NativeProfileMovingSpringSecant
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! # Exact reduced spring anchor in the original profile directions -/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology
namespace C173.Call47

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The original matched spring anchor, tested against any measured
functional annihilating the two fixed regular columns, equals the
actual F9 sheared second spring coefficient. This avoids unneeded
third chain formulas for the optimizer. Only the local derivative
data of the genuine matched chart and the checked local matching
inverse are used; no F7 secant is assumed. -/
theorem nativeProfile_matched_F9_reduced_anchor {α κ T e L : ℝ}
    {fR : ℝ → F} {fS : NativeGraphParams → F} {A U K q : F}
    (hF9 : nativeProfileF9Uniform α κ T fR fS A U K q)
    (probe : F →L[ℝ] ℝ) (hA : probe A = 0) (hU : probe U = 0)
    (χ : ℝ × ℝ → NativeGraphParams) (P P₁ P₂ : ℝ × ℝ → F)
    (he : 0 < e) (hL : 0 ≤ L)
    (hMatch : ∀ᶠ z in 𝓝 ((0, κ) : ℝ × ℝ),
      χ z ∈ Metric.closedBall (α, κ, 0) e ∧ (χ z).2.1 = z.2 ∧
        nativeRegularReadout A U (fS (χ z)) = nativeRegularReadout A U (fR z.1))
    (hInv : ∀ x ∈ Metric.closedBall (α, κ, 0) e, ∀ y ∈ Metric.closedBall (α, κ, 0) e,
      x.2.1 = y.2.1 → nativeProfileRegularDist x y ≤
        L * ‖nativeRegularReadout A U (fS x) - nativeRegularReadout A U (fS y)‖)
    (hC : ContinuousAt P₂ (0, κ))
    (h0 : ∀ᶠ k in 𝓝 κ, P (0, k) = 0 ∧ P₁ (0, k) = 0)
    (hD : ∀ᶠ p in 𝓝 ((0, κ) : ℝ × ℝ),
      HasDerivAt (fun g : ℝ ↦ P (g, p.2)) (P₁ p) p.1 ∧
        HasDerivAt (fun g : ℝ ↦ P₁ (g, p.2)) (P₂ p) p.1)
    (hK : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, κ), 0 < p.1 →
      HasDerivAt (fun k ↦ fS (χ (p.1, k))) (P p) p.2) :
    probe ((1/2 : ℝ) • P₂ (0, κ)) = probe K := by
  have hApply (j : ℝ) := nativeProfile_matched_F9_scalar_at_trial hF9 probe hA hU χ j hL
  have hTrial (j : ℝ) :
      Tendsto (fun g ↦ probe ((g ^ 4)⁻¹ • (fR g-fS (χ (g, κ + j * g ^ 2))))) (𝓝[Ioi (0 : ℝ)] 0)
        (𝓝 (probe ((1/2 : ℝ) • q)-j * probe K)) := by
    let move (g : ℝ) := (g, κ + j * g ^ 2)
    let x (g : ℝ) := nativeProfileGradedPath α κ T g (0, 0, j)
    apply hApply j
    have hc : Continuous move := by unfold move; fun_prop
    have hm : Tendsto move (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (0, κ)) := by
      have eq : move 0 = (0, κ) := by simp [move]
      rw [← eq]
      exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hx : Continuous x := by unfold x nativeProfileGradedPath; fun_prop
    have hxt : Tendsto x (𝓝[Ioi (0 : ℝ)] 0) (𝓝 ((α, κ, 0) : NativeGraphParams)) := by
      have eq : x 0 = (α, κ, 0) := by simp [x, nativeProfileGradedPath]
      rw [← eq]
      exact hx.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    filter_upwards [hm.eventually hMatch, hxt.eventually (Metric.closedBall_mem_nhds _ he)]
      with g hm hx
    exact ⟨hm.2.1, hm.2.2, hInv (x g) hx (χ (move g)) hm.1 hm.2.1.symm⟩
  let F (p : ℝ × ℝ) := probe (fS (χ p))
  have hValue : Tendsto (fun g ↦ (F (g, κ + g ^ 2)-F (g, κ))/g ^ 4) (𝓝[Ioi (0 : ℝ)] 0) (𝓝
    (probe K)) := by
    have h := (hTrial 0).sub (hTrial 1)
    have hc : probe K = (probe ((1/2 : ℝ) • q)-0 * probe K) -
        (probe ((1/2 : ℝ) • q)-1 * probe K) := by ring
    rw [hc]
    apply h.congr'
    filter_upwards with t
    change probe ((t ^ 4)⁻¹ • (fR t-fS (χ (t, κ + 0 * t ^ 2))))-
        probe ((t ^ 4)⁻¹ • (fR t-fS (χ (t, κ + 1 * t ^ 2)))) =
      (probe (fS (χ (t, κ + t ^ 2)))-probe (fS (χ (t, κ))))/t ^ 4
    simp only [map_smul, smul_eq_mul, map_sub, zero_mul, add_zero, one_mul, div_eq_mul_inv]
    ring
  let D (p : ℝ × ℝ) := if 0 < p.1 then (p.1 ^ 2)⁻¹ • P p else (1/2 : ℝ) • P₂ (0, p.2)
  have core : ContinuousAt D (0, κ) ∧ D (0, κ) = (1/2 : ℝ) • P₂ (0, κ) ∧
      ∀ p : ℝ × ℝ, 0 < p.1 → p.1 ^ 2 • D p = P p :=
    nativeProfile_joint_scaled_second_anchor P P₁ P₂ hC h0 hD
  have hScaleD : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, κ), 0 < p.1 →
      HasDerivAt (fun k ↦ F (p.1, k)) (p.1 ^ 2 * probe (D p)) p.2 := by
    filter_upwards [hK] with p h hp
    have d := probe.hasFDerivAt.comp_hasDerivAt p.2 (h hp)
    rw [← core.2.2 p hp, map_smul, smul_eq_mul] at d
    exact d
  have hRead := nativeProfile_moving_spring_secant_tendsto F (fun p ↦ probe (D p))
    (probe.continuous.continuousAt.comp core.1) hScaleD
  have h := tendsto_nhds_unique hRead hValue
  change probe (D (0, κ)) = probe K at h
  simpa only [core.2.1] using h

end C173.Call47
