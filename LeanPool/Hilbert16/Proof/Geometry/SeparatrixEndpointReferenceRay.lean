/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.ConnectionData
public import LeanPool.Hilbert16.Proof.Analysis.FixedFrameGraphRay

/-!
# The reference connection fills a signed endpoint graph ray

Source: §2.3, lines 232–249. This is the zero-parameter part of endpoint graph
identification, including reversal of time at the outgoing saddle.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16.Melnikov
open Hilbert16Target (Plane)
open ConnectionData

/-- The reference orbit fills a signed ray of any supplied fixed-frame graph.
Source: §2.3, lines 232–249. The positive time factor cancels at parameter zero.
Apply the graph confinement and intermediate-value argument to gamma in forward
time at the incoming endpoint and to gamma(-t) at the outgoing endpoint. The
regular reference orbit avoids each equilibrium, and its image lies in F = 0. -/
theorem separatrixEndpointReferenceRay {I : Type*} [Fintype I]
    (D : ConnectionData I) (T : ℝ) (hT : 0 ≤ T) (stable : Bool)
    (L : (ℝ × ℝ) ≃L[ℝ] Plane)
    (W : Set (I → ℝ)) (a r : ℝ) (g : (I → ℝ) → ℝ → ℝ)
    (G : FixedFrameStableGraphData D.domain
      (fun q x ↦ (if stable then (1 : ℝ) else -1) • D.dividedField T q x)
      (if stable then D.pointPlus else D.pointMinus) L W a r g) :
    let l : Filter ℝ := if stable then atTop else atBot
    let p := if stable then D.pointPlus else D.pointMinus
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      (∃ b : ℝ, 0 < b ∧ ∀ x : ℝ,
        0 < σ * x → |x| < b → D.F (p + L (x, g 0 x)) = 0) ∧
      ∀ᶠ t in l,
        D.gamma t = p + L ((L.symm (D.gamma t - p)).1,
          g 0 (L.symm (D.gamma t - p)).1) ∧
        0 ≤ σ * (L.symm (D.gamma t - p)).1 := by
  have hmem (t : ℝ) : D.gamma t ∈ D.domain := by
    obtain ⟨x, hx, hxeq⟩ := D.gamma_range ▸ mem_range_self t
    rw [← hxeq]
    exact D.curve_mem_domain x (D.interval_subset_arcDomain ⟨hx.1.le, hx.2.le⟩)
  have hF (t : ℝ) : D.F (D.gamma t) = 0 := by
    obtain ⟨x, hx, hxeq⟩ := D.gamma_range ▸ mem_range_self t
    rw [← hxeq]
    exact D.F_zero x ⟨hx.1.le, hx.2.le⟩
  have hbase (t : ℝ) : D.dividedField T 0 (D.gamma t) = D.X0 (D.gamma t) := by
    have hpos : 0 < D.timeFactor T (D.gamma t) := by
      have := mul_nonneg hT (D.Z_nonneg _ (hmem t))
      dsimp [timeFactor]
      linarith
    simp [dividedField, field, smul_smul, hpos.ne']
  cases stable
  · have hcurve : IsIntegralCurve (fun t ↦ D.gamma (-t))
        (fun _ x ↦ (-1 : ℝ) • D.dividedField T 0 x) := by
      intro t
      have hd := (D.gamma_integralCurve (-t)).scomp t (hasDerivAt_neg t)
      simpa only [Function.comp_def, hbase] using hd
    obtain ⟨σ, hσ, hvanish, htail⟩ := G.reference_ray (fun t ↦ D.gamma (-t)) hcurve
      (D.gamma_atBot.comp tendsto_neg_atTop_atBot)
      (fun t heq ↦ D.gamma_regular (-t) (heq ▸ D.X0_minus)) D.F (fun t ↦ hF (-t))
    refine ⟨σ, hσ, hvanish, ?_⟩
    simpa only [Bool.false_eq_true, ↓reduceIte, neg_neg] using
      tendsto_neg_atBot_atTop.eventually htail
  · have hcurve : IsIntegralCurve D.gamma
        (fun _ x ↦ (1 : ℝ) • D.dividedField T 0 x) := by
      intro t
      simpa only [one_smul, hbase] using D.gamma_integralCurve t
    exact G.reference_ray D.gamma hcurve D.gamma_atTop
      (fun t heq ↦ D.gamma_regular t (heq ▸ D.X0_plus)) D.F hF

end Hilbert16.Melnikov
