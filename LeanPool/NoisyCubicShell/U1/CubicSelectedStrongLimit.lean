/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicSelectedPhysicalRisk

/-! # Cubic Selected Strong Limit -/

@[expose] public section

namespace U1.Chi
open Finset Filter U1.OpenFace
open scoped Topology
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Actual shell-only Bayes choice for the finite selected product model. -/
def selectedBestRule {Z G : Type*} [Fintype Z] [Fintype G] {R : ℕ} (Q : Z → Site) (z : Z)
    (a : ↥(sites R) → Z) (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1) (δ : ℝ) (ν : G → ℝ)
    (g : G → RF →+ Bit) : CubeOutput R → Bit :=
  (selected_physical_risk_has_min Q z a u hu hs δ ν g).choose

/-- Minimized physical target loss when the heat is hidden from the decision. -/
def selectedBayesRisk {Z G : Type*} [Fintype Z] [Fintype G] {R : ℕ} (Q : Z → Site) (z : Z)
    (a : ↥(sites R) → Z) (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1) (δ : ℝ) (ν : G → ℝ)
    (g : G → RF →+ Bit) : ℝ :=
  selectedPhysicalRisk Q z a u hu hs δ ν g (selectedBestRule Q z a u hu hs δ ν g)

theorem selectedBestRule_min {Z G : Type*} [Fintype Z] [Fintype G] {R : ℕ} (Q : Z → Site)
    (z : Z) (a : ↥(sites R) → Z) (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1) (δ : ℝ)
    (ν : G → ℝ) (g : G → RF →+ Bit) (d : CubeOutput R → Bit) :
    selectedBayesRisk Q z a u hu hs δ ν g ≤ selectedPhysicalRisk Q z a u hu hs δ ν g d :=
  (selected_physical_risk_has_min Q z a u hu hs δ ν g).choose_spec d

/-- Verified strong-side asymptote at the inverse-radius detection scale, with
actual native selected heat hidden and the threshold constants explicit.
The independent clean factor may be any law supported on the actual ground
label functionals, so in particular the native Haar factor qualifies. -/
theorem selectedBayesRisk_strong_inverse_radius {Z G : ℕ → Type} [∀ R, Fintype (Z R)]
    [∀ R, Fintype (G R)] (hDet : NativeDetectorContest) (Q : ∀ R, Z R → Site) (z : ∀ R, Z R)
    (a : ∀ R, ↥(sites R) → Z R) (hz : ∀ R, Q R (z R) = 0) (hQ : ∀ R p, Q R (a R p) = p.val)
    (u B : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1)
    (hAct : 157464 * (u * Real.exp (8 * 3 * B)) ≤ 1 / 9) (hB : 131072 ≤ B) (δ : ℕ → ℝ)
    (hδ₀ : ∀ R, 0 ≤ δ R) (hδ₁ : ∀ R, δ R ≤ 1)
    (hScale : ∀ᶠ R : ℕ in atTop, 52428800 ≤ (δ R) ^ 2 * (R : ℝ)) (ν : ∀ R, G R → ℝ)
    (hν : ∀ R g, 0 ≤ ν R g) (hN : ∀ R, ∑ g, ν R g = 1) (g : ∀ R, G R → RF →+ Bit) :
    Tendsto (fun R => selectedBayesRisk (Q R) (z R) (a R) u hu hs (δ R) (ν R) (g R)) atTop
      (𝓝 ((1 - selectedMagnetization u hu hs) / 2)) :=
  by
  let m := selectedMagnetization u hu hs
  let e (R : ℕ) := (629856 * u) ^ (R / 4) / (1 - 629856 * u)
  let q := (1 - m) / 2
  let E (R : ℕ) := faceErrorEnvelope R ((δ R) ^ 2) B
  have hIdx : Tendsto (fun R : ℕ => R / 4) atTop atTop :=
    by
    apply tendsto_atTop.mpr
    intro r
    exact eventually_atTop.mpr ⟨4 * r, fun n hn => by omega⟩
  have he : Tendsto e atTop (𝓝 0) :=
    by
    have hh :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ 629856 * u by positivity) hs).comp
            hIdx).div_const
        (1 - 629856 * u)
    simpa only [e, Function.comp_apply, zero_div] using hh
  have hEnv : Tendsto E atTop (𝓝 0) :=
    faceErrorEnvelope_tendsto (fun R => (δ R) ^ 2) B 52428800 (by linarith) (by norm_num)
      hScale
  have hConst : Tendsto (fun _ : ℕ => q) atTop (𝓝 q) := tendsto_const_nhds
  have hL : Tendsto (fun R => q - e R) atTop (𝓝 q) := by
    simpa only [sub_zero] using hConst.sub he
  have hU : Tendsto (fun R => q + m * E R + e R) atTop (𝓝 q) := by
    simpa only [mul_zero, add_zero] using (hConst.add (hEnv.const_mul m)).add he
  have hb :
    ∀ᶠ R : ℕ in atTop,
      q - e R ≤ selectedBayesRisk (Q R) (z R) (a R) u hu hs (δ R) (ν R) (g R) ∧
        selectedBayesRisk (Q R) (z R) (a R) u hu hs (δ R) (ν R) (g R) ≤ q + m * E R + e R :=
    by
    filter_upwards [hScale, eventually_ge_atTop (6400 : ℕ)] with R hR hBig
    let A := (faceLayout_exists R hBig).some
    exact
      selected_physical_risk_sandwich hDet A (Q R) (z R) (a R) (hz R) (hQ R) (R / 4)
        (by omega) u B (δ R) hu hs hAct hB (hδ₀ R) (hδ₁ R) hR (ν R) (hν R) (hN R) (g R)
        (selectedBestRule (Q R) (z R) (a R) u hu hs (δ R) (ν R) (g R))
        (selectedBestRule_min (Q R) (z R) (a R) u hu hs (δ R) (ν R) (g R)
          (faceCenterDecode A))
  exact
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU (hb.mono fun _ h => h.1)
      (hb.mono fun _ h => h.2)

end
end U1.Chi
