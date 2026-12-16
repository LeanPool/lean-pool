/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Arr.Defs
public import LeanPool.FPPFluctuations.Cells.Ratio
public import LeanPool.FPPFluctuations.Tube.Ratio
import LeanPool.FPPFluctuations.Arr.Modulus.Compare

/-! # Spatial and temporal prelimit moduli for Lemma `arr`

Both estimates use the same rerouting comparison. The exceptional set is uniform over the spatial
endpoint boxes for each fixed choice of the real time pairs.
-/

public section

open IsotropicVariance.Paper MeasureTheory Set
open FPPFluctuations.Cells FPPFluctuations.Record FPPFluctuations.Tube
open scoped ENNReal

namespace FPPFluctuations.Arr

universe u

/-- The spatial modulus from the cell and tube estimates at bounded ratios. -/
theorem spatial_modulus_of_trialScale_of_cells (m M : ℝ)
    (hcell : cellEstimateRatio.{u} m M) (htube : tubeEstimateRatio.{u} m M) :
    ∀ d₀ d₁ N η ε : ℝ, 0 < d₀ → d₀ ≤ d₁ → 0 < η →
    0 < ε → ∃ δ ε₀ L₀ : ℝ, 0 < δ ∧ 0 < ε₀ ∧
    ∀ (X : Setting.{u} 1) (_ : X.IsNormalized) (_ : 0 < m)
    (_ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (L A : ℝ), L₀ ≤ L → TrialScale X L A → A ≤ ε₀ * L →
    ∀ u v : ℝ, d₀ ≤ v - u → v - u ≤ d₁ →
      X.P {ω | η < fieldModulus ⟨prelimReal X L A ω u v, continuous_prelimReal X L A ω u v⟩ N δ} ≤
        ENNReal.ofReal ε := by
  intro d₀ d₁ N η ε hd₀ hd₁ hη hε
  obtain ⟨δ, e, T, hδ, he, h⟩ :=
    modulus_compare_of_trialScale_of_cells m M hcell htube hd₀ hd₁ (le_max_right N 0) hη hε
  refine ⟨δ, e, T, hδ, he, ?_⟩
  intro X hX hm hρ L A hL hT hA u v huv hv
  obtain ⟨E, hE, hcompare⟩ :=
    h X hX hm hρ L A hL hT hA u v u v huv hv (by simpa using hδ.le) (by simpa using hδ.le)
  refine (measure_mono (t := E) ?_).trans hE
  intro ω hω
  by_contra hn
  have hbound :
      fieldModulus ⟨prelimReal X L A ω u v, continuous_prelimReal X L A ω u v⟩ N δ ≤ η := by
    unfold fieldModulus
    refine Real.iSup_le (fun z => Real.iSup_le (fun z' => Real.iSup_le (fun hd => ?_) hη.le)
      hη.le) hη.le
    have hz : (z : ℝ × ℝ).1 ∈ Icc (-N) N ∧ (z : ℝ × ℝ).2 ∈ Icc (-N) N := z.property
    have hz' : (z' : ℝ × ℝ).1 ∈ Icc (-N) N ∧ (z' : ℝ × ℝ).2 ∈ Icc (-N) N := z'.property
    have hx : |(z' : ℝ × ℝ).1 - (z : ℝ × ℝ).1| ≤ δ := by
      rw [abs_sub_comm, ← Real.dist_eq]
      exact (le_max_left _ _).trans hd
    have hy : |(z' : ℝ × ℝ).2 - (z : ℝ × ℝ).2| ≤ δ := by
      rw [abs_sub_comm, ← Real.dist_eq]
      exact (le_max_right _ _).trans hd
    exact hcompare ω hn _ _ _ _
      ((abs_le.mpr hz.1).trans (le_max_left _ _)) ((abs_le.mpr hz.2).trans (le_max_left _ _))
      ((abs_le.mpr hz'.1).trans (le_max_left _ _)) ((abs_le.mpr hz'.2).trans (le_max_left _ _)) hx
        hy
  exact not_lt_of_ge hbound hω

/-- The time modulus from the cell and tube estimates at bounded ratios. -/
theorem time_modulus_of_trialScale_of_cells (m M : ℝ)
    (hcell : cellEstimateRatio.{u} m M) (htube : tubeEstimateRatio.{u} m M) :
    ∀ d₀ d₁ N η ε : ℝ, 0 < d₀ → d₀ ≤ d₁ → 0 < η →
    0 < ε → ∃ δ ε₀ L₀ : ℝ, 0 < δ ∧ 0 < ε₀ ∧
    ∀ (X : Setting.{u} 1) (_ : X.IsNormalized) (_ : 0 < m)
    (_ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (L A : ℝ), L₀ ≤ L → TrialScale X L A → A ≤ ε₀ * L →
    ∀ u v u' v' x y : ℝ, d₀ ≤ v - u → v - u ≤ d₁ → |u' - u| ≤ δ → |v' - v| ≤ δ → |x| ≤ N →
      |y| ≤ N →
      X.P {ω | η < |prelimReal X L A ω u v (x, y) - prelimReal X L A ω u' v' (x, y)|} ≤
        ENNReal.ofReal ε := by
  intro d₀ d₁ N η ε hd₀ hd₁ hη hε
  obtain ⟨δ, e, T, hδ, he, h⟩ :=
    modulus_compare_of_trialScale_of_cells m M hcell htube hd₀ hd₁ (le_max_right N 0) hη hε
  refine ⟨δ, e, T, hδ, he, ?_⟩
  intro X hX hm hρ L A hL hT hA u v u' v' x y huv hv hu' hv' hx hy
  obtain ⟨E, hE, hcompare⟩ := h X hX hm hρ L A hL hT hA u v u' v' huv hv hu' hv'
  refine (measure_mono (t := E) ?_).trans hE
  intro ω hω
  by_contra hn
  have hx' := hx.trans (le_max_left N 0)
  have hy' := hy.trans (le_max_left N 0)
  exact not_lt_of_ge (hcompare ω hn x y x y hx' hy' hx' hy'
    (by simpa using hδ.le) (by simpa using hδ.le)) hω

/-- Spatial modulus: uniformly over durations in `[d₀, d₁]`, the prelimit field is equicontinuous
on `[−N, N]²` in probability. -/
theorem spatial_modulus_of_trialScale (m M : ℝ) : ∀ d₀ d₁ N η ε : ℝ, 0 < d₀ → d₀ ≤ d₁ → 0 < η →
    0 < ε → ∃ δ ε₀ L₀ : ℝ, 0 < δ ∧ 0 < ε₀ ∧
    ∀ (X : Setting.{u} 1) (_ : X.IsNormalized) (_ : 0 < m)
    (_ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (L A : ℝ), L₀ ≤ L → TrialScale X L A → A ≤ ε₀ * L →
    ∀ u v : ℝ, d₀ ≤ v - u → v - u ≤ d₁ →
      X.P {ω | η < fieldModulus ⟨prelimReal X L A ω u v, continuous_prelimReal X L A ω u v⟩ N δ} ≤
        ENNReal.ofReal ε :=
  spatial_modulus_of_trialScale_of_cells m M
    (lintegral_exp_cellDev_of_trialScale_ratio m M) (tube_of_trialScale_ratio m M)

/-- Time modulus (R2-2): a change of either endpoint time by at most `δ` changes the field at fixed
spatial points by at most `η` outside probability `ε`, uniformly over time pairs with durations in
`[d₀, d₁]` (real times, so the marginal argument can move the endpoint by `O(Q/L)`). -/
theorem time_modulus_of_trialScale (m M : ℝ) : ∀ d₀ d₁ N η ε : ℝ, 0 < d₀ → d₀ ≤ d₁ → 0 < η →
    0 < ε → ∃ δ ε₀ L₀ : ℝ, 0 < δ ∧ 0 < ε₀ ∧
    ∀ (X : Setting.{u} 1) (_ : X.IsNormalized) (_ : 0 < m)
    (_ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (L A : ℝ), L₀ ≤ L → TrialScale X L A → A ≤ ε₀ * L →
    ∀ u v u' v' x y : ℝ, d₀ ≤ v - u → v - u ≤ d₁ → |u' - u| ≤ δ → |v' - v| ≤ δ → |x| ≤ N →
      |y| ≤ N →
      X.P {ω | η < |prelimReal X L A ω u v (x, y) - prelimReal X L A ω u' v' (x, y)|} ≤
        ENNReal.ofReal ε :=
  time_modulus_of_trialScale_of_cells m M
    (lintegral_exp_cellDev_of_trialScale_ratio m M) (tube_of_trialScale_ratio m M)

end FPPFluctuations.Arr
