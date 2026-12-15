/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187Eq11RowAction

/-! Dominated convergence of actual harmonic Mehler rows as a terminal
forcing cutoff is removed. -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace C187.PassB

variable {N M : ℕ}
local notation "X" => Configuration N M

theorem tendsto_configurationHarmonicMehler_row_cutoff {ωx ωy t : ℝ}
    (hx : 0 < ωx) (hy : 0 < ωy) (ht : 0 < t)
    {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (F : ℕ → X → ℝ) (U : X → ℝ)
    (hFm : ∀ n, AEStronglyMeasurable (F n) volume)
    {B : ℝ}
    (hBound : ∀ n, ∀ᵐ y ∂volume, |F n y| ≤ B * |@configurationPairWeight N M w y|)
    (hLim : ∀ᵐ y ∂volume, Tendsto (fun n => F n y) atTop (𝓝 (U y)))
    (x : X) :
    Tendsto (fun n => ∫ y, @configurationHarmonicMehler N M ωx ωy t x y * F n y)
      atTop (𝓝 (∫ y, @configurationHarmonicMehler N M ωx ωy t x y * U y)) := by
  obtain ⟨S, C, hS, hC, hK⟩ :=
    @configurationHarmonicMehler_centerDensity_bound N M ωx ωy t hx hy ht
  let K (y : X) := @configurationHarmonicMehler N M ωx ωy t x y
  let G (y : X) := @centerConfigurationDensity N M S y
  let H (y : X) := G y * |@configurationPairWeight N M w y|
  have hH : Integrable H := integrable_centerFreeDensity_mul_abs_configurationPairWeight hw hKato hS
  have hKcont : Continuous K := @continuous_configurationHarmonicMehler_right N M ωx ωy t x
  apply tendsto_integral_of_dominated_convergence (fun y => (C * B * G x) * H y)
  · exact fun n => hKcont.aestronglyMeasurable.mul (hFm n)
  · exact hH.const_mul _
  · intro n
    filter_upwards [hBound n] with y hy'
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (configurationHarmonicMehler_nonneg _ _ _ _ _)]
    calc
      _ ≤ C * (G x * G y) * (B * |@configurationPairWeight N M w y|) :=
        mul_le_mul (hK x y) hy' (abs_nonneg _) (mul_nonneg hC
          (mul_nonneg (centerConfigurationDensity_nonneg _ _)
              (centerConfigurationDensity_nonneg _ _)))
      _ = _ := by dsimp [H]; ring
  · filter_upwards [hLim] with y hy'
    exact tendsto_const_nhds.mul hy'

end C187.PassB
