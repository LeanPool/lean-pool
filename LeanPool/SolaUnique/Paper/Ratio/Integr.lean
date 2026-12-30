/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Ratio.RatioId
import LeanPool.SolaUnique.Paper.Ratio.Integr.Step1
import LeanPool.SolaUnique.Paper.Ratio.Integr.Step2
import LeanPool.SolaUnique.Paper.Ratio.Integr.Step3

/-!
# Weighted energy of the ratio (`lem:integr`)

"Under the assumptions of Lemma
`lem:ratio-id`, the functions `(|E(ξ)|^{p'} + |E(ζ)|^{p'})/S`, `e_b`, `|Z|^p/S = S^{p-1}|Dt|^p`
belong to `L¹_loc(Q')`. In particular, `t ∈ W^{1,p}_loc(Q')`, and
`lim_{N→∞} (1/N) ∫_{K ∩ D_N} (|Z|^p + |E(ξ)|^{p'} + |E(ζ)|^{p'}) dx = 0`
holds for every compact set `K ⊂ Q'`."

Reading in Lean.
* The assumptions of Lemma `lem:ratio-id`: the setting `IsRatioSetting` (`eq:UVS`, with the
  recession rate of Section 4), `b = A + E` named by `IsRecessionDecomposition`, `m` the
  measure of (L2) (`IsLocalFluxLimitMeasure`), carried by a polar set (`|m|` vanishes off a polar
  Borel set).
* `L¹_loc(Q')` is `MemLpLoc Q' 1`. `Dt = Z/S` (Lemma `lem:setup`(ii)), so `t ∈ W^{1,p}_loc(Q')` is
  stated with this weak gradient, and the identity `|Z|^p/S = S^{p-1}|Dt|^p` a.e. in `Q'` is kept
  as a clause.
* `N ≥ 1` ranges over `Set.Ici 1` (the band `D_N` is `ratioBand`, defined for `N ≥ 1`), and
  `N → ∞` is `atTop` there. The band integral is a lower Lebesgue integral, so that the limit
  includes its finiteness for large `N`.
-/

public section

open Filter MeasureTheory Topology

namespace PLaplace.Paper

/-- `lem:integr`: under the assumptions of Lemma `lem:ratio-id`,
`(|E(ξ)|^{p'} + |E(ζ)|^{p'})/S`, `e_b` and `|Z|^p/S = S^{p-1}|Dt|^p` belong to `L¹_loc(Q')`,
`t ∈ W^{1,p}_loc(Q')`, and the band integral `(eq:band-small)` tends to zero on every compact
`K ⊂ Q'`. -/
theorem lem_integr {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ) (hp : 2 < p)
    (hpn : p < n) (b A E : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (I : ℕ) (hI : 2 ≤ I)
    (mSeq : Fin I → ℕ → Radon.LocalSigned Q) (vSeq : Fin I → ℕ → (Fin n → ℝ) → ℝ)
    (v₁ v₂ : (Fin n → ℝ) → ℝ) (H₁ H₂ : (Fin n → ℝ) → (Fin n → ℝ))
    (Q' : TopologicalSpace.Opens (Fin n → ℝ)) (u₁ u₂ : (Fin n → ℝ) → EReal) (cStar : ℝ)
    (hset : IsRatioSetting Q p hp hpn b I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar)
    (hAE : IsRecessionDecomposition Q p hp hpn b A E)
    (m : Radon.LocalSigned Q) (hm : IsLocalFluxLimitMeasure Q mSeq m) :
    letI : Fact (1 ≤ p) := ⟨by linarith⟩
    (∃ N : Set Q, MeasurableSet N ∧ IsPolar p (Subtype.val '' N) ∧
      m.pos Nᶜ = 0 ∧ m.neg Nᶜ = 0) →
    MemLpLoc Q' 1 le_rfl (fun x =>
      (len (E x (ratioXi H₁ x)) ^ conjExponent n p hp hpn +
          len (E x (ratioZeta H₂ x)) ^ conjExponent n p hp hpn) / ratioS v₁ v₂ cStar x) ∧
    MemLpLoc Q' 1 le_rfl (ratioEnergy p hp b v₁ v₂ cStar H₁ H₂) ∧
    MemLpLoc Q' 1 le_rfl (fun x => len (ratioZ v₁ v₂ cStar H₁ H₂ x) ^ p / ratioS v₁ v₂ cStar x) ∧
    (∀ᵐ x ∂volume.restrict (Q' : Set (Fin n → ℝ)),
      len (ratioZ v₁ v₂ cStar H₁ H₂ x) ^ p / ratioS v₁ v₂ cStar x =
        ratioS v₁ v₂ cStar x ^ (p - 1) *
          len ((ratioS v₁ v₂ cStar x)⁻¹ • ratioZ v₁ v₂ cStar H₁ H₂ x) ^ p) ∧
    MemSobolevLoc Q' p (by linarith) (ratioT v₁ v₂ cStar)
      (fun x => (ratioS v₁ v₂ cStar x)⁻¹ • ratioZ v₁ v₂ cStar H₁ H₂ x) ∧
    -- `(eq:band-small)`
    ∀ K : Set (Fin n → ℝ), IsCompact K → K ⊆ (Q' : Set (Fin n → ℝ)) →
      Tendsto (fun N : Set.Ici (1 : ℝ) =>
          ENNReal.ofReal (1 / (N : ℝ)) *
            ∫⁻ x in K ∩ ratioBand Q' v₁ v₂ cStar N N.property,
              ENNReal.ofReal (len (ratioZ v₁ v₂ cStar H₁ H₂ x) ^ p +
                len (E x (ratioXi H₁ x)) ^ conjExponent n p hp hpn +
                len (E x (ratioZeta H₂ x)) ^ conjExponent n p hp hpn))
        atTop (𝓝 0) := by
  intro hpolar
  obtain ⟨ν, Λ, hν, hνΛ, hb, ω, heq, hAc, hEc, hA, hbounded, hanti, hω, hrate, hdini⟩ := hAE
  have hAhalf : SatisfiesHomogeneity Q p hp hpn (ν / 2) Λ (half_pos hν)
      ((half_lt_self hν).trans_le (hb.2.2.1.trans hb.2.2.2.1)) A := by
    filter_upwards [hA] with x hx z z₁ z₂ t ht
    obtain ⟨hmono, hhom, hgrowth⟩ := hx z z₁ z₂ t ht
    exact ⟨(mul_le_mul_of_nonneg_right (half_lt_self hν).le
      (Real.rpow_nonneg (len_nonneg _) _)).trans hmono, hhom, hgrowth⟩
  have hAsharp : ∀ᵐ x ∂volume.restrict (Q : Set (Fin n → ℝ)), ∀ z₁ z₂,
      ν * len (z₁ - z₂) ^ p ≤ dot (A x z₁ - A x z₂) (z₁ - z₂) := by
    filter_upwards [hA] with x hx z₁ z₂
    exact (hx 0 z₁ z₂ 0 le_rfl).1
  have hdata : fieldlem.RecessionData Q p hp hpn ν Λ hb.2.1 (hb.2.2.1.trans hb.2.2.2.1)
      b A E ω :=
    ⟨heq, hAc, hEc, hAhalf, hAsharp, hbounded, hanti, hω, hrate, hdini⟩
  have hAE : IsRecessionDecomposition Q p hp hpn b A E :=
    ⟨ν, Λ, hν, hνΛ, hb, ω, heq, hAc, hEc, hA, hbounded, hanti, hω, hrate, hdini⟩
  have h₁ := lem_integr.step1 Q p hp hpn ν Λ b A E ω hb hdata I hI mSeq vSeq v₁ v₂ H₁ H₂
    Q' u₁ u₂ cStar hset m hm hpolar
  have hR K hK hKQ := (h₁ K hK hKQ).2
  obtain ⟨_, h₂⟩ := lem_integr.step2 p hp ν hν
  obtain ⟨_, _, hloc, hweighted, ht⟩ :=
    h₂ hpn Q Λ hνΛ b A E I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar
      hset hb hA hAE m hm hpolar hR
  refine ⟨?_, ?_, ?_, hweighted, ht, ?_⟩
  · intro V hV hVQ
    rw [ENNReal.ofReal_one, memLp_one_iff_integrable]
    exact (hR _ hV hVQ).mono_set subset_closure
  · intro V hV hVQ
    rw [ENNReal.ofReal_one, memLp_one_iff_integrable]
    exact ((hloc _ hV hVQ).1).mono_set subset_closure
  · intro V hV hVQ
    rw [ENNReal.ofReal_one, memLp_one_iff_integrable]
    exact ((hloc _ hV hVQ).2).mono_set subset_closure
  · intro K hK hKQ
    exact (lem_integr.step3 Q p hp hpn b A E I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar
      hset hAE m hm hpolar K hK hKQ (hR K hK hKQ) (hloc K hK hKQ).2).2

end PLaplace.Paper

end
