/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Ratio.CvLocal
import LeanPool.SolaUnique.Paper.Ratio.Setup.Test
import LeanPool.SolaUnique.Paper.Ratio.Setup.PolarTest
import LeanPool.SolaUnique.Paper.Ratio.Setup.BandEnergy
import LeanPool.SolaUnique.Paper.Ratio.Setup.RatioDerivative

/-!
# Setting for the ratio (`lem:setup`)

"In the above setting [`eq:UVS`] the
following hold. (i) For every compact set `K ⊂ Q'` there exists a constant `C_K`
such that `∫_{K ∩ {S < 2H}} 𝒢^p dx ≤ C_K H` holds for all `H ≥ 1`. (ii) `t ∈ W^{1,s}_loc(Q')` for
every `1 ≤ s < s*`, and `S Dt = Z` holds almost everywhere in `Q'`. (iii) Let `N ≥ 1`, let `η` be a
Lipschitz function with compact support in `Q'`, and let `ℓ : [0,1] → ℝ` and `Θ : ℝ → ℝ` be
Lipschitz functions. Then `ψ := η χ_N(S) ℓ(t) Θ(U - V)` belongs to `W^{1,p}(Q') ∩ L^∞(Q')`, has
compact support in `Q'`, and `(eq:Dpsi)` holds. Moreover, if `m` is carried by a polar set, then
`∫_{Q'} b(ξ)·Dψ dx = 0` and `∫_{Q'} b(ζ)·Dψ dx = 0`."

Reading in Lean.
* The setting is `IsRatioSetting` (`eq:UVS`); `m` is the measure of (L2)
  (`IsLocalFluxLimitMeasure`), which enters only the last sentence, so it is quantified there.
* (i) is stated with the lower Lebesgue integral, so that it includes the finiteness of the
  integral.
* (ii): the weak gradient of `t` is given as `Z / S`, i.e. `S Dt = Z` (`S ≥ 2` a.e. in `Q'`).
* (iii): `ℓ` is a function `ℝ → ℝ` Lipschitz on `[0,1]`; only its values on `[0,1]` enter, since
  `0 < t < 1` a.e. in `Q'`. `ℓ'`, `Θ'` are Lean's `deriv`, the a.e. derivatives of the Lipschitz
  functions; `χ_N` is `evenCutoffN N`, `𝟙_{D_N}` the indicator of `ratioBand`, `DS = ξ + ζ`, and
  `Dη` the a.e. gradient `smoothGradient η`. "`ψ ∈ W^{1,p}(Q')` with `Dψ` given by `(eq:Dpsi)`" is
  `MemSobolev Q' p ψ Dψ`; compact support in `Q'` is `HasCompactSupport ψ ∧ tsupport ψ ⊆ Q'`.
* "`m` carried by a polar set": `|m|` vanishes off a polar Borel set. The two identities include
  the integrability of their integrands.
-/

public section

open Filter MeasureTheory Topology

namespace PLaplace.Paper

/-- `lem:setup`: in the setting `eq:UVS`, (i) the energy bound
`(eq:G-bound)` on sublevel sets of `S`, (ii) `t ∈ W^{1,s}_loc(Q')` for `1 ≤ s < s*` with
`S Dt = Z`, (iii) the test functions `ψ = η χ_N(S) ℓ(t) Θ(U - V)` with gradient `(eq:Dpsi)`, and,
if `m` is carried by a polar set, the identities `(eq:test-UV)`. -/
theorem lem_setup {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ) (hp : 2 < p)
    (hpn : p < n) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (I : ℕ) (hI : 2 ≤ I)
    (mSeq : Fin I → ℕ → Radon.LocalSigned Q) (vSeq : Fin I → ℕ → (Fin n → ℝ) → ℝ)
    (v₁ v₂ : (Fin n → ℝ) → ℝ) (H₁ H₂ : (Fin n → ℝ) → (Fin n → ℝ))
    (Q' : TopologicalSpace.Opens (Fin n → ℝ)) (u₁ u₂ : (Fin n → ℝ) → EReal) (cStar : ℝ)
    (hset : IsRatioSetting Q p hp hpn b I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar) :
    letI : Fact (1 ≤ p) := ⟨by linarith⟩
    -- (i), `(eq:G-bound)`
    (∀ K : Set (Fin n → ℝ), IsCompact K → K ⊆ (Q' : Set (Fin n → ℝ)) →
      ∃ C : ℝ, ∀ H : ℝ, 1 ≤ H →
        ∫⁻ x in K ∩ {x | ratioS v₁ v₂ cStar x < 2 * H},
            ENNReal.ofReal (ratioGradSum H₁ H₂ x ^ p) ≤ ENNReal.ofReal (C * H)) ∧
    -- (ii)
    (∀ (s : ℝ) (hs : 1 ≤ s), s < sStar n p hp hpn →
      MemSobolevLoc Q' s hs (ratioT v₁ v₂ cStar)
        (fun x => (ratioS v₁ v₂ cStar x)⁻¹ • ratioZ v₁ v₂ cStar H₁ H₂ x)) ∧
    -- (iii)
    (∀ (N : ℝ) (hN : 1 ≤ N) (η : (Fin n → ℝ) → ℝ), (∃ K : NNReal, LipschitzWith K η) →
      HasCompactSupport η → tsupport η ⊆ (Q' : Set (Fin n → ℝ)) →
      ∀ ℓ : ℝ → ℝ, (∃ K : NNReal, LipschitzOnWith K ℓ (Set.Icc 0 1)) →
      ∀ Θ : ℝ → ℝ, (∃ K : NNReal, LipschitzWith K Θ) →
        let χ : ℝ → ℝ := evenCutoffN N (zero_lt_one.trans_le hN)
        let ψ : (Fin n → ℝ) → ℝ := fun x =>
          η x * χ (ratioS v₁ v₂ cStar x) * ℓ (ratioT v₁ v₂ cStar x) *
            Θ (ratioU v₁ cStar x - ratioV v₂ cStar x)
        let Dψ : (Fin n → ℝ) → (Fin n → ℝ) := fun x =>
          (χ (ratioS v₁ v₂ cStar x) * ℓ (ratioT v₁ v₂ cStar x) *
              Θ (ratioU v₁ cStar x - ratioV v₂ cStar x)) • WithLp.ofLp (smoothGradient η x) -
            ((1 / N) * (ratioBand Q' v₁ v₂ cStar N hN).indicator (fun _ => (1 : ℝ)) x * η x *
              ℓ (ratioT v₁ v₂ cStar x) * Θ (ratioU v₁ cStar x - ratioV v₂ cStar x)) •
              (ratioXi H₁ x + ratioZeta H₂ x) +
            (η x * χ (ratioS v₁ v₂ cStar x)) •
              ((deriv ℓ (ratioT v₁ v₂ cStar x) * Θ (ratioU v₁ cStar x - ratioV v₂ cStar x)) •
                  ((ratioS v₁ v₂ cStar x)⁻¹ • ratioZ v₁ v₂ cStar H₁ H₂ x) +
                (ℓ (ratioT v₁ v₂ cStar x) * deriv Θ (ratioU v₁ cStar x - ratioV v₂ cStar x)) •
                  (ratioXi H₁ x - ratioZeta H₂ x))
        MemSobolev Q' p (by linarith) ψ Dψ ∧
        MemLp ψ ⊤ (volume.restrict (Q' : Set (Fin n → ℝ))) ∧
        HasCompactSupport ψ ∧ tsupport ψ ⊆ (Q' : Set (Fin n → ℝ)) ∧
        -- `(eq:test-UV)`
        (∀ m : Radon.LocalSigned Q, IsLocalFluxLimitMeasure Q mSeq m →
          (∃ E : Set Q, MeasurableSet E ∧ IsPolar p (Subtype.val '' E) ∧
            m.pos Eᶜ = 0 ∧ m.neg Eᶜ = 0) →
          (IntegrableOn (fun x => dot (b x (ratioXi H₁ x)) (Dψ x)) (Q' : Set (Fin n → ℝ)) ∧
            ∫ x in (Q' : Set (Fin n → ℝ)), dot (b x (ratioXi H₁ x)) (Dψ x) = 0) ∧
          (IntegrableOn (fun x => dot (b x (ratioZeta H₂ x)) (Dψ x)) (Q' : Set (Fin n → ℝ)) ∧
            ∫ x in (Q' : Set (Fin n → ℝ)), dot (b x (ratioZeta H₂ x)) (Dψ x) = 0))) := by
  dsimp only
  refine ⟨lem_setup.band_energy Q p hp hpn b I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar hset,
    lem_setup.ratio_derivative Q p hp hpn b I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar hset, ?_⟩
  intro N hN η hη hηc hηQ ℓ hℓ Θ hΘ
  obtain ⟨hψ, hψTop, hψc, hψQ⟩ :=
    lem_setup.test Q p hp hpn b I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar hset
      N hN η hη hηc hηQ ℓ hℓ Θ hΘ
  exact ⟨hψ, hψTop, hψc, hψQ,
    lem_setup.polar_test Q p hp hpn b I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar hset
      N hN η hη hηc hηQ ℓ hℓ Θ hΘ⟩

end PLaplace.Paper

end
