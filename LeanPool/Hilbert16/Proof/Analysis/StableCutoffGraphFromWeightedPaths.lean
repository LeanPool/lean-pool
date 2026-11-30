/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import LeanPool.Hilbert16.Proof.Analysis.WeightedPerronUnweight
public import LeanPool.Hilbert16.Proof.Analysis.StablePerronGraphDynamics

/-! Stable half of the cutoff graph construction. Source: §2.4, lines 265–267. -/

@[expose] public section

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace Hilbert16

/-- Evaluate a smooth weighted path at zero to obtain a smooth stable graph with
zero jet, confined extended orbits, bounded-orbit classification and local invariance.
Source: Hilbert16_PowerLowerBound_Proof.tex, §2.4, lines 265–267, G09A2F2 steps 1–4.
Proof: bounded linear evaluation and projection give smoothness and the supplied
pointwise derivative gives tangency. The norm bound gives ball containment.
Remove the exponential weight and apply stablePerronGraphDynamics pointwise in p. -/
theorem stableCutoffGraphFromWeightedPaths
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (V : Set Q) (m r : ℝ) (hm : 0 < m) (hr : 0 < r)
    (mu lam : Q → ℝ)
    (hrates : ∀ p ∈ V, m ≤ mu p ∧ m ≤ lam p)
    (N R : Q → (ℝ × ℝ) → (ℝ × ℝ))
    (hagree : ∀ p ∈ V, ∀ z ∈ Metric.ball (0 : ℝ × ℝ) r, R p z = N p z)
    (hRzero : ∀ p ∈ V, R p 0 = 0)
    (hlip : ∀ p ∈ V, LipschitzWith (Real.toNNReal (m / 16)) (R p))
    (y : Q → ℝ → BoundedContinuousFunction (Ici (0 : ℝ)) (ℝ × ℝ))
    (hysmooth : ContDiffOn ℝ ∞ (fun z : Q × ℝ ↦ y z.1 z.2) (V ×ˢ univ))
    (hynorm : ∀ p ∈ V, ∀ b, ‖y p b‖ ≤ (8 / 7 : ℝ) * |b|)
    (hyzero : ∀ p ∈ V, y p 0 = 0)
    (hyinitial : ∀ p ∈ V, ∀ b, (y p b ⟨0, show (0 : ℝ) ≤ 0 from le_rfl⟩).1 = b)
    (hyderiv : ∀ p ∈ V, ∀ t : Ici (0 : ℝ),
      HasDerivAt (fun b ↦ y p b t) (Real.exp (-(mu p - m / 2) * (t : ℝ)), 0) 0)
    (hyfixed : ∀ p ∈ V, ∀ b, ∀ t : Ici (0 : ℝ),
      let c : ℝ → Ici (0 : ℝ) := fun s ↦ ⟨max 0 s, le_max_left 0 s⟩
      let S : ℝ → ℝ × ℝ := fun s ↦
        Real.exp ((m / 2) * s) • R p (Real.exp (-(m / 2) * s) • y p b (c s))
      y p b t =
        (Real.exp (-(mu p - m / 2) * (t : ℝ)) * b +
          ∫ s in (0 : ℝ)..(t : ℝ),
            Real.exp (-(mu p - m / 2) * ((t : ℝ) - s)) * (S s).1,
         -(∫ s in Ioi (t : ℝ),
            Real.exp (-(lam p + m / 2) * (s - (t : ℝ))) * (S s).2))) :
    let hs : Q → ℝ → ℝ := fun p b ↦ (y p b ⟨0, show (0 : ℝ) ≤ 0 from le_rfl⟩).2
    let Y : Q → (ℝ × ℝ) → (ℝ × ℝ) := fun p z ↦ (-mu p * z.1, lam p * z.2) + N p z
    let J := Ioo (-(r / 4)) (r / 4)
    let B := Metric.ball (0 : ℝ × ℝ) r
    ContDiffOn ℝ ∞ (fun z : Q × ℝ ↦ hs z.1 z.2) (V ×ˢ J) ∧
    (∀ p ∈ V, hs p 0 = 0 ∧ deriv (hs p) 0 = 0) ∧
    (∀ p ∈ V, ∀ b ∈ J, (b, hs p b) ∈ B) ∧
    (∀ p ∈ V, ∀ b ∈ J, ∃ (ε : ℝ) (γ : ℝ → ℝ × ℝ),
      0 < ε ∧ γ 0 = (b, hs p b) ∧
      (∀ t ∈ Ioi (-ε), γ t ∈ B ∧ HasDerivAt γ (Y p (γ t)) t) ∧
      (∀ t, 0 ≤ t → ‖γ t‖ ≤ 2 * |b| * Real.exp (-(m / 2) * t)) ∧
      Tendsto γ atTop (𝓝 0)) ∧
    (∀ p ∈ V, ∀ γ : ℝ → ℝ × ℝ, IsIntegralCurveOn γ (fun _ ↦ Y p) (Ici 0) →
      (∀ t, 0 ≤ t → γ t ∈ B) → (γ 0).1 ∈ J → (γ 0).2 = hs p (γ 0).1) ∧
    (∀ p ∈ V, ∀ b ∈ J, ∀ γ : ℝ → ℝ × ℝ,
      γ 0 = (b, hs p b) → IsIntegralCurveAt γ (fun _ ↦ Y p) 0 →
      ∀ᶠ t in 𝓝 0, γ t ∈ B ∧ (γ t).1 ∈ J ∧ (γ t).2 = hs p (γ t).1) := by
  dsimp only
  let t0 : Ici (0 : ℝ) := ⟨0, show (0 : ℝ) ≤ 0 from le_rfl⟩
  have heval := (BoundedContinuousFunction.evalCLM ℝ t0).contDiff.comp_contDiffOn hysmooth
  have hdynamics : ∀ p ∈ V,
      let w : ℝ → ℝ → ℝ × ℝ := fun b t ↦
        Real.exp (-(m / 2) * t) • y p b ⟨max 0 t, le_max_left 0 t⟩
      let g : ℝ → ℝ := fun b ↦ (y p b t0).2
      let Y : (ℝ × ℝ) → ℝ × ℝ := fun z ↦ (-mu p * z.1, lam p * z.2) + N p z
      let J := Ioo (-(r / 4)) (r / 4)
      let B := Metric.ball (0 : ℝ × ℝ) r
      (∀ b ∈ J, ∃ (ε : ℝ) (γ : ℝ → ℝ × ℝ),
        0 < ε ∧ γ 0 = (b, g b) ∧
        (∀ t ∈ Ioi (-ε), γ t ∈ B ∧ HasDerivAt γ (Y (γ t)) t) ∧
        (∀ t, 0 ≤ t → ‖γ t‖ ≤ 2 * |b| * Real.exp (-(m / 2) * t)) ∧
        Tendsto γ atTop (𝓝 0)) ∧
      (∀ γ : ℝ → ℝ × ℝ, IsIntegralCurveOn γ (fun _ ↦ Y) (Ici 0) →
        (∀ t, 0 ≤ t → γ t ∈ B) → (γ 0).1 ∈ J → (γ 0).2 = g (γ 0).1) ∧
      (∀ b ∈ J, ∀ γ : ℝ → ℝ × ℝ,
        γ 0 = (b, g b) → IsIntegralCurveAt γ (fun _ ↦ Y) 0 →
        ∀ᶠ t in 𝓝 0, γ t ∈ B ∧ (γ t).1 ∈ J ∧ (γ t).2 = g (γ t).1) := by
    intro p hp
    have hw := fun b ↦ weightedPerronUnweight (mu p) (lam p) (m / 2) b
      (by positivity) (R p) (y p b) (hyfixed p hp b)
    have h := stablePerronGraphDynamics m r (mu p) (lam p) hm hr
      (hrates p hp).1 (hrates p hp).2 (N p) (R p) (hRzero p hp) (hlip p hp)
      (hagree p hp) (fun b t ↦ Real.exp (-(m / 2) * t) • y p b ⟨max 0 t, le_max_left 0 t⟩)
      (fun b ↦ (hw b).1)
      (fun b t _ ↦ ((hw b).2.2.1 t).trans (mul_le_mul_of_nonneg_right
        (hynorm p hp b) (Real.exp_pos _).le))
      (fun b ↦ by simpa using hyinitial p hp b) (fun b ↦ (hw b).2.2.2.2)
    simpa only [mul_zero, neg_zero, Real.exp_zero, one_smul, max_self] using h
  refine ⟨heval.snd.mono (fun _ hz ↦ ⟨hz.1, mem_univ _⟩), ?_, ?_,
    fun p hp ↦ (hdynamics p hp).1, fun p hp ↦ (hdynamics p hp).2.1,
    fun p hp ↦ (hdynamics p hp).2.2⟩
  · intro p hp
    exact ⟨by simp [hyzero p hp],
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 (hyderiv p hp t0)).deriv⟩
  · intro p hp b hb
    have he : y p b t0 = (b, (y p b t0).2) := Prod.ext (hyinitial p hp b) rfl
    have hn := (y p b).norm_coe_le_norm t0
    rw [he] at hn
    have hab : |b| < r / 4 := abs_lt.mpr hb
    have hnorm := hn.trans (hynorm p hp b)
    change dist (b, (y p b t0).2) 0 < r
    rw [dist_zero_right]
    linarith

end Hilbert16
