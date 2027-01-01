/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Ratio.Setup
public import LeanPool.SolaUnique.Paper.Ratio.Je
public import LeanPool.SolaUnique.Paper.Ratio.PiN
public import LeanPool.SolaUnique.Paper.Ratio.RatioId.BandTest
public import LeanPool.SolaUnique.Paper.Ratio.RatioId.Pointwise

/-!
# Ratio identity (`lem:ratio-id`)

"Assume (L) with `I ≥ 2`, `m_{i,j} ≥ 0`,
and that `m` is carried by a polar set. Then
`∫_{Q'} η χ_N(S) e_b dx + ∫_{Q'} χ_N(S) J_{t₀}·Dη dx = (1/N) ∫_{D_N} η J_{t₀}·DS dx`
holds for every `N ≥ 1`, every `t₀ ∈ [0,1]` and every Lipschitz function `η` with compact support
in `Q'`. Moreover, almost everywhere in `Q'`, it holds that
`e_b ≥ ν|Z|^p/(2S) - (c/S)(|E(ξ)|^{p'} + |E(ζ)|^{p'})`,
`|J_{t₀}| ≤ |t - t₀|(|b(ξ)| + |b(ζ)|) ≤ Λ 𝒢^{p-1}`, with `c ≡ c(p, ν)`."

Reading in Lean.
* The setting is that of Subsection `sratiosec-setup` (`IsRatioSetting`, `eq:UVS`), with the
  section's standing assumption that `b = A + E` is a centered field with recession rate.
  `A` and `E` are named by `IsRecessionDecomposition`; the constants `ν`, `Λ`
  of `(bstruc)` for `b` and `(hom)` for `A` (Definition `def:centered`: one pair of
  constants) are named by `SatisfiesCenteredStructure` and `SatisfiesHomogeneity`.
* `c ≡ c(p, ν)`: the statement begins with `p` and `ν`, then `∃ c`.
* `m` is the measure of (L2) (`IsLocalFluxLimitMeasure`); "carried by a polar set": `|m|`
  vanishes off a polar Borel set.
* `e_b`, `J_{t₀}` are `ratioEnergy`, `ratioFluxJ` (`eq:Je`); `χ_N` is `evenCutoffN N`,
  `DS = ξ + ζ`, `Dη` the a.e. gradient `smoothGradient η`; `p'` is `conjExponent`.
* The identity includes the integrability of its three integrands (as in the paper's proof).
* The pointwise bounds are stated with one null set for all `t₀ ∈ [0,1]` (the stronger reading;
  the paper's proof gives it, since Lemma `lem:jc`(i) holds for all `t₀`, `τ`).
-/

public section

open Filter MeasureTheory Topology

namespace PLaplace.Paper

/-- `lem:ratio-id`: under (L) with `I ≥ 2`, `m_{i,j} ≥ 0` and `m` carried
by a polar set, the ratio identity `(eq:ratio-id)` holds for all `N ≥ 1`, `t₀ ∈ [0,1]` and
Lipschitz `η` with compact support in `Q'`, and the pointwise bounds `(eq:eb-lower)` hold a.e. in
`Q'`, with `c ≡ c(p, ν)`. -/
theorem lem_ratio_id (p : ℝ) (hp : 2 < p) (ν : ℝ) (hν : 0 < ν) :
    letI : Fact (1 ≤ p) := ⟨by linarith⟩
    ∃ c : ℝ, ∀ {n : ℕ} (hpn : p < n) (Q : TopologicalSpace.Opens (Fin n → ℝ)) (Λ : ℝ)
      (hνΛ : ν < Λ) (b A E : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (I : ℕ) (hI : 2 ≤ I)
      (mSeq : Fin I → ℕ → Radon.LocalSigned Q) (vSeq : Fin I → ℕ → (Fin n → ℝ) → ℝ)
      (v₁ v₂ : (Fin n → ℝ) → ℝ) (H₁ H₂ : (Fin n → ℝ) → (Fin n → ℝ))
      (Q' : TopologicalSpace.Opens (Fin n → ℝ)) (u₁ u₂ : (Fin n → ℝ) → EReal) (cStar : ℝ),
      IsRatioSetting Q p hp hpn b I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar →
      SatisfiesCenteredStructure Q p hp hpn ν Λ b →
      SatisfiesHomogeneity Q p hp hpn ν Λ hν hνΛ A →
      IsRecessionDecomposition Q p hp hpn b A E →
      ∀ m : Radon.LocalSigned Q, IsLocalFluxLimitMeasure Q mSeq m →
      (∃ N : Set Q, MeasurableSet N ∧ IsPolar p (Subtype.val '' N) ∧
        m.pos Nᶜ = 0 ∧ m.neg Nᶜ = 0) →
      -- `(eq:ratio-id)`
      (∀ (N : ℝ) (hN : 1 ≤ N) (t₀ : unitInterval) (η : (Fin n → ℝ) → ℝ),
        (∃ K : NNReal, LipschitzWith K η) → HasCompactSupport η →
        tsupport η ⊆ (Q' : Set (Fin n → ℝ)) →
          let χ : ℝ → ℝ := evenCutoffN N (zero_lt_one.trans_le hN)
          IntegrableOn
              (fun x => η x * χ (ratioS v₁ v₂ cStar x) * ratioEnergy p hp b v₁ v₂ cStar H₁ H₂ x)
              (Q' : Set (Fin n → ℝ)) ∧
          IntegrableOn
              (fun x => χ (ratioS v₁ v₂ cStar x) *
                dot (ratioFluxJ p hp b v₁ v₂ cStar H₁ H₂ t₀ x) (WithLp.ofLp (smoothGradient η x)))
              (Q' : Set (Fin n → ℝ)) ∧
          IntegrableOn
              (fun x => η x *
                dot (ratioFluxJ p hp b v₁ v₂ cStar H₁ H₂ t₀ x) (ratioXi H₁ x + ratioZeta H₂ x))
              (ratioBand Q' v₁ v₂ cStar N hN) ∧
          (∫ x in (Q' : Set (Fin n → ℝ)),
              η x * χ (ratioS v₁ v₂ cStar x) * ratioEnergy p hp b v₁ v₂ cStar H₁ H₂ x) +
            (∫ x in (Q' : Set (Fin n → ℝ)), χ (ratioS v₁ v₂ cStar x) *
              dot (ratioFluxJ p hp b v₁ v₂ cStar H₁ H₂ t₀ x) (WithLp.ofLp (smoothGradient η x))) =
            (1 / N) * ∫ x in ratioBand Q' v₁ v₂ cStar N hN, η x *
              dot (ratioFluxJ p hp b v₁ v₂ cStar H₁ H₂ t₀ x) (ratioXi H₁ x + ratioZeta H₂ x)) ∧
      -- `(eq:eb-lower)`
      (∀ᵐ x ∂volume.restrict (Q' : Set (Fin n → ℝ)),
        ν * len (ratioZ v₁ v₂ cStar H₁ H₂ x) ^ p / (2 * ratioS v₁ v₂ cStar x) -
            c / ratioS v₁ v₂ cStar x *
              (len (E x (ratioXi H₁ x)) ^ conjExponent n p hp hpn +
                len (E x (ratioZeta H₂ x)) ^ conjExponent n p hp hpn) ≤
          ratioEnergy p hp b v₁ v₂ cStar H₁ H₂ x ∧
        ∀ t₀ : unitInterval,
          len (ratioFluxJ p hp b v₁ v₂ cStar H₁ H₂ t₀ x) ≤
              |ratioT v₁ v₂ cStar x - t₀| *
                (len (b x (ratioXi H₁ x)) + len (b x (ratioZeta H₂ x))) ∧
            |ratioT v₁ v₂ cStar x - t₀| *
                (len (b x (ratioXi H₁ x)) + len (b x (ratioZeta H₂ x))) ≤
              Λ * ratioGradSum H₁ H₂ x ^ (p - 1)) := by
  dsimp only
  obtain ⟨c, hpointwise⟩ := lem_ratio_id.pointwise p hp ν hν
  refine ⟨c, ?_⟩
  intro n hpn Q Λ hνΛ b A E I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar
    hset hb hA hAE m hm hpolar
  refine ⟨?_, hpointwise hpn Q Λ hνΛ b A E I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar
    hset hb hA hAE⟩
  intro N hN t₀ η hη hc hs
  exact (lem_ratio_id.band_test p hp ν hpn Q Λ b I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar
    hset hb m hm hpolar N hN t₀ η hη hc hs).2.2

end PLaplace.Paper

end
