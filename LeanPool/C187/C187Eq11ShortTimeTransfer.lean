/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187Eq11RowCutoffLimit
public import LeanPool.C187.C187NativeHeatShortTimeForcing
public import LeanPool.C187.C187PhysicalCutoffPathSign

/-! The integrated short-time estimate transfers to the literal Mehler rows
once the positive-time cutoff paths and rows have been matched. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace C187.PassB

variable {N M : ℕ}
local notation "X" => Configuration N M
local notation "Z" => KatoConfiguration (N + M)

attribute [local irreducible] continuousConfigBrownianFeynmanKacValue in
theorem harmonicRow_short_bound_of_cutoff_path_match
    {ωx ωy : ℝ} (hx : 0 < ωx) (hy : 0 < ωy)
    {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    {V : Z → ℝ} (hVm : Measurable V) (hV : ∀ a, 0 ≤ V a)
    (F : ℕ → X → ℝ) (P : ℕ → Z → ℝ) (u : X → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hFm : ∀ n, AEStronglyMeasurable (F n) volume)
    (hPm : ∀ n, Measurable (P n))
    (hF : ∀ n, ∀ᵐ y ∂volume, |F n y| ≤ B * |@configurationPairWeight N M w y|)
    (hP : ∀ n a, |P n a| ≤ B * |pairPotential w a|)
    (hLim : ∀ᵐ y ∂volume, Tendsto (fun n => F n y) atTop (𝓝 (u y)))
    (hMatch : ∀ (t : ℝ), 0 < t → ∀ (n : ℕ) (a : Z),
      continuousConfigBrownianFeynmanKacValue a t V (P n) =
        ∫ y : X, @configurationHarmonicMehler N M ωx ωy t ((labeledPositionEquiv N M).symm a) y
            * F n y) :
    ∀ (x : X) (δ : ℝ),
      (∫⁻ t in Ioc 0 δ, ENNReal.ofReal |∫ y : X,
        @configurationHarmonicMehler N M ωx ωy t x y * u y|) ≤
        ENNReal.ofReal B * configurationKato (N + M) w δ := by
  let e : X ≃ᵐ Z := labeledPositionEquiv N M
  let q (t : ℝ) (a : Z) : ℝ :=
    ∫ y : X, @configurationHarmonicMehler N M ωx ωy t (e.symm a) y * u y
  have hPoint (t : ℝ) (ht : 0 < t) (a : Z) :
      Tendsto (fun n => continuousConfigBrownianFeynmanKacValue a t V (P n))
        atTop (𝓝 (q t a)) := by
    apply (@tendsto_configurationHarmonicMehler_row_cutoff N M ωx ωy t
      hx hy ht w hw hKato F u hFm B hF hLim (e.symm a)).congr'
    exact Eventually.of_forall (fun n => (hMatch t ht n a).symm)
  intro x δ
  have h := path_heat_forcing_limit_short_bound hw hVm hV hB P hPm hP q hPoint (e x) δ
  simpa only [q, e.symm_apply_apply] using h

end C187.PassB
