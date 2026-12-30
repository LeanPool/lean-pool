/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Ratio.Integr
public import LeanPool.SolaUnique.Paper.Ratio.Ratiop.Step4
public import LeanPool.SolaUnique.Paper.Ratio.Ratiop.Step6

/-!
# Concentration of the ratio (`ratiop`)

"Assume (L) with `I ≥ 2`, where `b = A + E`
is a centered field with recession rate. Assume that `m_{i,j} ≥ 0` holds for all `i, j` and that
`m` is carried by a polar set. Let `Q' ⋐ Q` be an open set and let `U, V, S, t, D_N` be as in
Subsection `sratiosec-setup`. Then `Π_N ⇀ 2^{p-1} (m⌞Q') ⊗ δ_{1/2}` vaguely on `Q' × [0,1]` as
`N → ∞`, and `lim_{N→∞} (1/N) ∫_{K ∩ D_N} |DU - DV|^p dx = 0` holds for every compact set
`K ⊂ Q'`."

Reading in Lean.
* The setting is `IsRatioSetting` (`eq:UVS`: (L) with `I ≥ 2`, `m_{i,j} ≥ 0`, the recession
  rate, `Q' ⋐ Q`, `U, V, S, t, D_N`); `A`, `E` are named by `IsRecessionDecomposition`; `m` is the
  measure of (L2) (`IsLocalFluxLimitMeasure`), carried by a polar set (`|m|` vanishes off a polar
  Borel set).
* `Π_N` (`eq:PiN`) is given by the predicate `IsBandMeasure`; the statement holds for every
  family `N ↦ Π_N` of band measures, `N ≥ 1` ranging over `Set.Ici 1` and `N → ∞` being `atTop`.
* Vague convergence on `Q' × [0,1]` is convergence of `∫ φ dΠ_N` for every
  `φ ∈ C_c(Q' × [0,1])`; the limit is `2^{p-1} ∫_{Q'} φ(x, 1/2) dm(x)`, the integral of `φ`
  against `2^{p-1} (m⌞Q') ⊗ δ_{1/2}`, written on `Q` with `φ(·, 1/2)` extended by zero off `Q'`.
* `DU - DV = ξ - ζ`. The band integral is a lower Lebesgue integral, so that the limit includes
  its finiteness for large `N`.
-/

public section

open Filter MeasureTheory Topology
open scoped CompactlySupported

namespace PLaplace.Paper

open Classical in
/-- `ratiop`: under (L) with `I ≥ 2`, the recession rate, `m_{i,j} ≥ 0` and
`m` carried by a polar set, `Π_N → 2^{p-1} (m⌞Q') ⊗ δ_{1/2}` vaguely on `Q' × [0,1]`
(`(eq:Pi-limit)`), and `(1/N) ∫_{K ∩ D_N} |DU - DV|^p → 0` for every compact `K ⊂ Q'`
(`(eq:grad-diff)`). -/
theorem ratiop {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ) (hp : 2 < p)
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
    -- `(eq:Pi-limit)`
    (∀ Pi : Set.Ici (1 : ℝ) → Measure (↥Q' × unitInterval),
      (∀ N : Set.Ici (1 : ℝ),
        IsBandMeasure Q p hp hpn b I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar hset A E hAE
          N N.property (Pi N)) →
      ∀ φ : C_c(↥Q' × unitInterval, ℝ),
        Tendsto (fun N : Set.Ici (1 : ℝ) => ∫ z, φ z ∂(Pi N)) atTop
          (𝓝 ((2 : ℝ) ^ (p - 1) *
            ((∫ x : Q, (if hx : (x : Fin n → ℝ) ∈ (Q' : Set (Fin n → ℝ)) then
                  φ (⟨x, hx⟩, Set.projIcc 0 1 zero_le_one (1 / 2)) else 0) ∂m.pos) -
              ∫ x : Q, (if hx : (x : Fin n → ℝ) ∈ (Q' : Set (Fin n → ℝ)) then
                  φ (⟨x, hx⟩, Set.projIcc 0 1 zero_le_one (1 / 2)) else 0) ∂m.neg)))) ∧
    -- `(eq:grad-diff)`
    ∀ K : Set (Fin n → ℝ), IsCompact K → K ⊆ (Q' : Set (Fin n → ℝ)) →
      Tendsto (fun N : Set.Ici (1 : ℝ) =>
          ENNReal.ofReal (1 / (N : ℝ)) *
            ∫⁻ x in K ∩ ratioBand Q' v₁ v₂ cStar N N.property,
              ENNReal.ofReal (len (ratioXi H₁ x - ratioZeta H₂ x) ^ p))
        atTop (𝓝 0) := by
  intro hpol
  have hn : 1 < (n : ℝ) / ((n : ℝ) - 1) := by
    rw [lt_div_iff₀ (by linarith)]
    linarith
  obtain ⟨q, hq, hqn⟩ := exists_between hn
  have hcv (Pi : Set.Ici (1 : ℝ) → Measure (↥Q' × unitInterval))
      (hPi : ∀ N : Set.Ici (1 : ℝ),
        IsBandMeasure Q p hp hpn b I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar hset A E hAE
          N N.property (Pi N)) :=
    (ratiop.step5 hset hAE hm hpol hPi (fun _ hs _ _ hv =>
      ratiop.step4 hset hAE hm hpol hPi hs hv q hq hqn)).2
  refine ⟨hcv, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, hA, _⟩ := id hAE
  obtain ⟨Pi, hPi⟩ := (ratiop.step1 hset hAE hA).1
  exact fun K hk hq' => (ratiop.step6 hset hAE hm hpol hPi (hcv Pi hPi) K hk hq').2

end PLaplace.Paper

end
