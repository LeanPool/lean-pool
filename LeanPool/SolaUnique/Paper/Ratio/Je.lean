/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Ratio.Gh
public import LeanPool.SolaUnique.Paper.Ratio.UVS

/-!
# Paired flux and weighted ratio energy (`eq:Je`)

Subsection "The ratio identity": with `t₀ ∈ [0,1]` and the functions
`g_{t₀}`, `h_{t₀}` of `eq:gh` (`ratioG`, `ratioH`), "almost everywhere in `Q'`,
`J_{t₀} := g_{t₀}(t) b(ξ) + h_{t₀}(t) b(ζ)` and
`e_b := S⁻¹ [(1-t)^{p-1} b(ξ) - t^{p-1} b(ζ)] · Z`", where `b(ξ)` stands for `b(x, ξ(x))`
and `U, V, S, t, ξ, ζ, Z` are those of `eq:UVS` (`ratioS`, `ratioT`, `ratioXi`,
`ratioZeta`, `ratioZ`).

Both are pointwise formulas; the paper uses them almost everywhere in `Q'` in the setting
`IsRatioSetting`, where `0 < t < 1` and `S ≥ 2` (`IsRatioSetting.ae_bounds`). Since `ratioG`
and `ratioH` take arguments in `[0,1]`, `t(x)` enters them through the projection
`Set.projIcc 0 1`, which is the identity on the values that `t` takes a.e. in `Q'`. The dot product
is the frozen `dot`.
-/

@[expose] public section

namespace PLaplace.Paper

/-- `eq:Je`: the paired flux `J_{t₀} = g_{t₀}(t) b(ξ) + h_{t₀}(t) b(ζ)`. -/
noncomputable def ratioFluxJ {n : ℕ} (p : ℝ) (hp : 2 < p)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (v₁ v₂ : (Fin n → ℝ) → ℝ) (cStar : ℝ)
    (H₁ H₂ : (Fin n → ℝ) → (Fin n → ℝ)) (t₀ : unitInterval) : (Fin n → ℝ) → (Fin n → ℝ) :=
  fun x =>
    let τ : unitInterval := Set.projIcc 0 1 zero_le_one (ratioT v₁ v₂ cStar x)
    ratioG p hp t₀ τ • b x (ratioXi H₁ x) + ratioH p hp t₀ τ • b x (ratioZeta H₂ x)

/-- `eq:Je`: the weighted ratio energy
`e_b = S⁻¹ [(1-t)^{p-1} b(ξ) - t^{p-1} b(ζ)] · Z`. -/
noncomputable def ratioEnergy {n : ℕ} (p : ℝ) (_hp : 2 < p)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (v₁ v₂ : (Fin n → ℝ) → ℝ) (cStar : ℝ)
    (H₁ H₂ : (Fin n → ℝ) → (Fin n → ℝ)) : (Fin n → ℝ) → ℝ :=
  fun x =>
    (1 / ratioS v₁ v₂ cStar x) *
      dot ((1 - ratioT v₁ v₂ cStar x) ^ (p - 1) • b x (ratioXi H₁ x) -
          ratioT v₁ v₂ cStar x ^ (p - 1) • b x (ratioZeta H₂ x))
        (ratioZ v₁ v₂ cStar H₁ H₂ x)

end PLaplace.Paper

end
