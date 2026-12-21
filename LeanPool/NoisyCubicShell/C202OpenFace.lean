/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.C202RiskBinding
public import LeanPool.NoisyCubicShell.C202OpenFaceGeometry

/-! # Open Face -/

public section

namespace C202
open Finset Filter U1.Chi U1.OpenFace
open scoped Topology
noncomputable section

private def faceRule (R : ℕ) : OpenFaceWord R → Bit := by
  classical
    exact if h : 6400 ≤ R then openFaceDecoder (faceLayout_exists R h).some else fun _ => 0

theorem decisionRisk_face_tendsto (u B : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1)
    (hAct : 157464 * (u * Real.exp (8 * 3 * B)) ≤ 1 / 9) (hB : 131072 ≤ B) (δ : ℕ → ℝ)
    (hδ₀ : ∀ R, 0 ≤ δ R) (hδ₁ : ∀ R, δ R ≤ 1)
    (hScale : ∀ᶠ R : ℕ in atTop, 52428800 ≤ (δ R) ^ 2 * (R : ℝ)) :
    ∃ D : ∀ R, OpenFaceWord R → Bit,
      Tendsto (fun R => decisionRisk R u (δ R) (D R ∘ observeOpenFace R)) atTop
        (𝓝 ((1 - magnetization u) / 2)) :=
  by
  refine ⟨faceRule, ?_⟩
  let q := (1 - magnetization u) / 2
  let M (R : ℕ) := R / 4
  let e (R : ℕ) := (629856 * u) ^ (M R) / (1 - 629856 * u)
  let E (R : ℕ) := faceErrorEnvelope R ((δ R) ^ 2) B
  have hM : Tendsto M atTop atTop :=
    by
    apply tendsto_atTop.mpr
    intro r
    exact eventually_atTop.mpr ⟨4 * r, fun R hR => by dsimp [M]; omega⟩
  have he : Tendsto e atTop (𝓝 0) :=
    by
    have h :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ 629856 * u by positivity) hs).comp
            hM).div_const
        (1 - 629856 * u)
    simpa only [e, Function.comp_apply, zero_div] using h
  have hE : Tendsto E atTop (𝓝 0) :=
    faceErrorEnvelope_tendsto (fun R => (δ R) ^ 2) B 52428800 (by linarith) (by norm_num)
      hScale
  have hq : Tendsto (fun _ : ℕ => q) atTop (𝓝 q) := tendsto_const_nhds
  have hL : Tendsto (fun R => q - e R) atTop (𝓝 q) := by simpa only [sub_zero] using hq.sub he
  have hU : Tendsto (fun R => q + magnetization u * E R + e R) atTop (𝓝 q) := by
    simpa only [mul_zero, add_zero] using (hq.add (hE.const_mul (magnetization u))).add he
  have hBounds :
    ∀ᶠ R : ℕ in atTop,
      q - e R ≤ decisionRisk R u (δ R) (faceRule R ∘ observeOpenFace R) ∧
        decisionRisk R u (δ R) (faceRule R ∘ observeOpenFace R) ≤
          q + magnetization u * E R + e R :=
    by
    filter_upwards [hScale, eventually_ge_atTop (6400 : ℕ)] with R hR hBig
    let A := (faceLayout_exists R hBig).some
    have hD : faceRule R ∘ observeOpenFace R = faceCenterDecode A :=
      by
      funext y
      change faceRule R (observeOpenFace R y) = faceCenterDecode A y
      unfold faceRule
      rw [dite_eq_left hBig]
      exact openFaceDecoder_readback A y
    rw [hD, decisionRisk_eq_native R u hu hs]
    have hFar : 3 * M R < R := by dsimp [M]; omega
    have h :=
      selected_physical_risk_sandwich nativeDetectorContest_verified A Subtype.val
        (cubicPacketCenter R) (cubicPacketShell R) rfl (fun _ => rfl) (M R) hFar u B (δ R) hu
        hs hAct hB (hδ₀ R) (hδ₁ R) hR (cubicHaarMass (cubicPredictionPacket R))
        (cubicHaarMass_nonneg (cubicPredictionPacket R))
        (cubicHaarMass_total (cubicPredictionPacket R))
        (cubicHaarExtend (cubicPredictionPacket R)) (faceCenterDecode A) le_rfl
    simpa only [q, e, E, magnetization_eq_native u hu hs, cubicHaarDecisionRisk] using h
  exact
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU (hBounds.mono fun _ h => h.1)
      (hBounds.mono fun _ h => h.2)

end
end C202
