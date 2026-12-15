/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Upper.Frame.Defs
public import LeanPool.FPPFluctuations.Curvature.Upper.Local.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import LeanPool.FPPFluctuations.Curvature.Upper.Tight.Kernel
import LeanPool.FPPFluctuations.Curvature.Upper.Tight.Minimum
import LeanPool.FPPFluctuations.Curvature.Upper.Local.Tail
import LeanPool.FPPFluctuations.Lattice.CorChart.PassageTime
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! Compact-open versions of the penalized crossing minimum (pl:1087–1096). -/

public section

namespace FPPCurvature

open MeasureTheory CurvatureVariance FPPLattice
open scoped NNReal ENNReal

theorem upper_tight_strip_representative (P : Measure (Config 1)) (μ : PtNorm 1)
    (σ : ℤ) (hσ : |σ| ≤ 1) (n t Q w p c H : ℝ) (N : ℕ) (hN : 2 ≤ N)
    (hn : 0 < n) (hQ : 0 < Q) (hc : 0 ≤ c) (hH : 0 ≤ H)
    (hΛ : 0 < 1 + (σ : ℝ) * t) (hW : 0 < w / (1 + (σ : ℝ) * t))
    (hNH : (N : ℝ) / ((1 + σ * t) * n) ≤ H) (φ : Fin 2 → ℝ → ℝ)
    (K : ℝ≥0) (hφ : ∀ l s, |s| / 2 ≤ φ l s)
    (hLip : ∀ l s u, |φ l s - φ l u| ≤ (K : ℝ) * |s - u|)
    (hJ : (∫⁻ ω, upperLocalShortfall μ σ n t Q w p c (1 / 4) H 0 ω ∂P) ≠ ⊤) :
    ∃ U : Config 1 → C(EuclideanSpace ℝ (Fin 2), ℝ),
      Measurable U ∧ (∀ ω, LipschitzWith (2 * K) (U ω : _ → ℝ)) ∧
      ∀ᵐ ω ∂P, ∀ z, upperPenalized μ σ t p Q w 0 N (φ 0) (φ 1) ω (z 0) (z 1) = (U ω z : EReal) := by
  let J := upperLocalShortfall μ σ n t Q w p c (1 / 4) H 0
  let G := {ω | J ω < ⊤}
  have hmeas : Measurable J := measurable_upperLocalShortfall μ σ n t Q w p c (1 / 4) H 0
  let f (ω : Config 1) (i k : ℤ) :=
    ((corTime σ 0 N ω (corVtx σ 0 i) (corVtx σ N k)).toReal -
      upperForm μ t p (point (corVtx σ N k - corVtx σ 0 i))) / Q
  have hf i k : Measurable (fun ω => f ω i k) :=
    (((measurable_corTimeIn (corStripEdges σ 0 N) _ _).ennreal_toReal).sub_const _).div_const _
  have he ω i k : upperStripKernel μ σ t p Q 0 N ω i k = (f ω i k : EReal) :=
    upper_tight_kernel_eq μ σ hσ t p Q N hN ω i k
  obtain ⟨U, hU, hULip, hUeq⟩ := upper_tight_grid_representative G
    (measurableSet_lt hmeas measurable_const) f hf _ hW (t * N / (1 + σ * t))
    (fun ω => (J ω).toReal) (fun ω hω i k => by
      have hh := upper_tight_kernel_lower μ σ hσ n t Q w p c H hn hQ hc hH hΛ N hN hNH ω hω i k
      rwa [he, EReal.coe_le_coe_iff] at hh) φ K hφ hLip
  refine ⟨U, hU, hULip, ?_⟩
  filter_upwards [ae_lt_top hmeas hJ] with ω hω
  intro z
  simpa only [upperPenalized, he, ← EReal.coe_add] using (hUeq ω hω z).1

end FPPCurvature
