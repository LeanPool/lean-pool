/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Ratio.UVS
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Topology.UnitInterval

/-!
# Band measures `Π_N` (`eq:PiN`)

Subsection "Concentration of the ratio": "With `N ≥ 1` we define the
positive Radon measure `Π_N` on `Q' × [0,1]` by
`∫_{Q'×[0,1]} φ dΠ_N := (1/N) ∫_{D_N} φ(x, t(x)) A(x, DS) · DS dx`, `φ ∈ C_c(Q' × [0,1])`. …
We denote by `τ` the variable in `[0,1]` and by `π(x, τ) := x` the projection onto `Q'`." Here
`U, V, S, t, D_N` are those of `eq:UVS`, in its setting (`IsRatioSetting`), and `A` is the principal
field of `b = A + E`.

The measure is given by its action, so the definition is the predicate `IsBandMeasure`: `Π` is a
locally finite (Radon) measure on `↥Q' × [0,1]`, and its integral of every `φ ∈ C_c(Q' × [0,1])` is
the right-hand side above. The right-hand side is required to be an integral of an integrable
function, so that the identity is not met through Lean's value `0` for non-integrable functions.
Existence of `Π_N` (the Riesz representation of a positive functional) is the separate fact
`eq:PiN#radon`; Riesz uniqueness makes `Π_N` unique. `DS = ξ + ζ` is the sum of the weak gradients
`H₁ + H₂` (`eq:UVS`). The value `t(x)` enters `φ` through `Set.projIcc 0 1`, the
identity on the values that `t` takes a.e. in `Q'` (`IsRatioSetting.ae_bounds`); `φ` is evaluated
at points of `D_N ⊆ Q'`, and the integrand is set to `0` off `Q'`.

The principal field is named through `IsRecessionDecomposition`, the body of
`IsCenteredFieldWithRecessionRate` for given `A` and `E`
(`isCenteredFieldWithRecessionRate_iff`).
-/

@[expose] public section

open MeasureTheory
open scoped CompactlySupported

namespace PLaplace.Paper

/-- `def:centered`, with the fields named: `b = A + E` is a centered field
with recession rate in `Q` with principal field `A` and error `E`. This is the body of
`IsCenteredFieldWithRecessionRate` with `A` and `E` given. -/
def IsRecessionDecomposition {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ)
    (hp : 2 < p) (hpn : p < n) (b A E : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  ∃ (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ),
    SatisfiesCenteredStructure Q p hp hpn ν Λ b ∧
    ∃ ω : ℝ → ℝ,
      (∀ x ∈ (Q : Set (Fin n → ℝ)), ∀ z, b x z = A x z + E x z) ∧
      IsCaratheodory Q A ∧ IsCaratheodory Q E ∧
      SatisfiesHomogeneity Q p hp hpn ν Λ hν hνΛ A ∧
      BddAbove (ω '' Set.Ici 1) ∧ AntitoneOn ω (Set.Ici 1) ∧
      (∀ r : ℝ, 1 ≤ r → 0 ≤ ω r) ∧
      (∀ᵐ x ∂volume.restrict (Q : Set (Fin n → ℝ)), ∀ z : Fin n → ℝ, 1 ≤ len z →
        len (E x z) ≤ Λ + len z ^ (p - 1) * ω (len z)) ∧
      ∫⁻ r in Set.Ioi (1 : ℝ), ENNReal.ofReal (ω r ^ conjExponent n p hp hpn / r) < ⊤

/-- A centered field with recession rate is one with a named decomposition `b = A + E`. -/
theorem isCenteredFieldWithRecessionRate_iff {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (p : ℝ) (hp : 2 < p) (hpn : p < n) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :
    IsCenteredFieldWithRecessionRate Q p hp hpn b ↔
      ∃ A E, IsRecessionDecomposition Q p hp hpn b A E := by
  constructor
  · rintro ⟨ν, Λ, hν, hνΛ, hs, A, E, ω, hrest⟩
    exact ⟨A, E, ν, Λ, hν, hνΛ, hs, ω, hrest⟩
  · rintro ⟨A, E, ν, Λ, hν, hνΛ, hs, ω, hrest⟩
    exact ⟨ν, Λ, hν, hνΛ, hs, A, E, ω, hrest⟩

open Classical in
/-- The integrand `φ(x, t(x)) A(x, DS) · DS` of `(eq:PiN)`, with `DS = H₁ + H₂`, set to `0`
off `Q'`. -/
noncomputable def bandIntegrand {n : ℕ} (Q' : TopologicalSpace.Opens (Fin n → ℝ))
    (A : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (v₁ v₂ : (Fin n → ℝ) → ℝ) (cStar : ℝ)
    (H₁ H₂ : (Fin n → ℝ) → (Fin n → ℝ)) (φ : C_c(↥Q' × unitInterval, ℝ)) :
    (Fin n → ℝ) → ℝ :=
  fun x =>
    (if hx : x ∈ (Q' : Set (Fin n → ℝ)) then
        φ (⟨x, hx⟩, Set.projIcc 0 1 zero_le_one (ratioT v₁ v₂ cStar x))
      else 0) *
      dot (A x (ratioXi H₁ x + ratioZeta H₂ x)) (ratioXi H₁ x + ratioZeta H₂ x)

/-- `eq:PiN`: `Π` is the band measure `Π_N`, `N ≥ 1`: a positive Radon
measure on `Q' × [0,1]` with
`∫ φ dΠ = (1/N) ∫_{D_N} φ(x, t(x)) A(x, DS) · DS dx` for every `φ ∈ C_c(Q' × [0,1])`. -/
structure IsBandMeasure {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ) (hp : 2 < p)
    (hpn : p < n) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (I : ℕ) (hI : 2 ≤ I)
    (mSeq : Fin I → ℕ → Radon.LocalSigned Q) (vSeq : Fin I → ℕ → (Fin n → ℝ) → ℝ)
    (v₁ v₂ : (Fin n → ℝ) → ℝ) (H₁ H₂ : (Fin n → ℝ) → (Fin n → ℝ))
    (Q' : TopologicalSpace.Opens (Fin n → ℝ)) (u₁ u₂ : (Fin n → ℝ) → EReal) (cStar : ℝ)
    (_hset : IsRatioSetting Q p hp hpn b I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar)
    (A E : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (_hAE : IsRecessionDecomposition Q p hp hpn b A E) (N : ℝ) (hN : 1 ≤ N)
    (Pi : Measure (↥Q' × unitInterval)) : Prop where
  /-- `Π_N` is a positive Radon measure on `Q' × [0,1]`. -/
  locallyFinite : IsLocallyFiniteMeasure Pi
  /-- The right-hand side of `(eq:PiN)` is the integral of an integrable function. -/
  integrableOn : ∀ φ : C_c(↥Q' × unitInterval, ℝ),
    IntegrableOn (bandIntegrand Q' A v₁ v₂ cStar H₁ H₂ φ) (ratioBand Q' v₁ v₂ cStar N hN)
  /-- The action `(eq:PiN)`. -/
  action : ∀ φ : C_c(↥Q' × unitInterval, ℝ),
    ∫ z, φ z ∂Pi = (1 / N) * ∫ x in ratioBand Q' v₁ v₂ cStar N hN,
      bandIntegrand Q' A v₁ v₂ cStar H₁ H₂ φ x

/-- `eq:PiN`: the projection `π(x, τ) = x` of `Q' × [0,1]` onto `Q'`. -/
def bandProjection {n : ℕ} (Q' : TopologicalSpace.Opens (Fin n → ℝ)) :
    ↥Q' × unitInterval → ↥Q' :=
  Prod.fst

end PLaplace.Paper

end
