/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Basic.IsLipschitzDomain
public import LeanPool.SolaUnique.Frozen.Structure.IsCaratheodory
public import LeanPool.SolaUnique.Frozen.Structure.SatisfiesGrowth
public import LeanPool.SolaUnique.Frozen.Structure.SatisfiesHomogeneity
public import LeanPool.SolaUnique.Paper.Prelim.Centered
import LeanPool.SolaUnique.Paper.Prelim.Centerlem.Step4
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic

/-!
# Centering (`centerlem`)

The constants `ν₁, Λ₁, C_P` and the enlarged
constants `ν₂, Λ₂` of the recession clause are chosen before the dimension, the domain and the
field, so they depend only on `p, ν, Λ`. For a fixed weight `H`, the fields are given as a choice
`ξ ↦ (b ξ, P ξ)` for every admissible shift `ξ` (measurable, `|ξ| ≤ H` on `Ω`), so that (sc3)
compares the choices for `ξ_j` and for `ξ`, as in its use in Section 10.2. (sc1) and (sc2)
hold outside one null set of `x`, for all `z, z₁, z₂`. The recession clause is
for `ξ ≡ 0` and `H ≡ 1`: the rate function `ω` of (rate) is an argument, and `E = b - A` satisfies
`(eq:bAE)` with the same `ω`.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace.Paper

/-- `centerlem`: the decomposition `a(x, ξ(x) + z) = b_ξ(x, z) + P_ξ(x, z)`
into a centered field and a perturbation bounded by `C_P H^{p-1}`, its stability (sc3) under a.e.
convergence of the shifts, and, for `ξ ≡ 0`, `H ≡ 1`, the recession structure of `b = A + E`. -/
theorem centerlem (p : ℝ) (hp : 2 < p) (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ) :
    ∃ ν₁ Λ₁ C_P : ℝ, 0 < ν₁ ∧ ν₁ ≤ 1 ∧ 1 ≤ Λ₁ ∧ 1 ≤ C_P ∧
    ∃ (ν₂ Λ₂ : ℝ) (hν₂ : 0 < ν₂) (hνΛ₂ : ν₂ < Λ₂),
      ∀ {n : ℕ} (hpn : p < n) (Ω : TopologicalSpace.Opens (Fin n → ℝ)),
      Bornology.IsBounded (Ω : Set (Fin n → ℝ)) → IsConnected (Ω : Set (Fin n → ℝ)) →
      IsLipschitzDomain (Ω : Set (Fin n → ℝ)) →
      ∀ (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)),
        IsCaratheodory Ω a → SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a →
      ∀ H : (Fin n → ℝ) → ℝ, AEMeasurable H (volume.restrict (Ω : Set (Fin n → ℝ))) →
        (∀ x ∈ (Ω : Set (Fin n → ℝ)), 1 ≤ H x) →
      ∃ b P : ((Fin n → ℝ) → (Fin n → ℝ)) → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ),
        -- (sc1), (sc2)
        (∀ ξ : (Fin n → ℝ) → (Fin n → ℝ),
          AEMeasurable ξ (volume.restrict (Ω : Set (Fin n → ℝ))) →
          (∀ x ∈ (Ω : Set (Fin n → ℝ)), len (ξ x) ≤ H x) →
          IsCaratheodory Ω (b ξ) ∧ IsCaratheodory Ω (P ξ) ∧
          ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ∀ z z₁ z₂ : Fin n → ℝ,
            a x (ξ x + z) = b ξ x z + P ξ x z ∧
            len (b ξ x z) ≤ Λ₁ * len z ^ (p - 1) ∧
            ν₁ * len (z₁ - z₂) ^ p ≤ dot (b ξ x z₁ - b ξ x z₂) (z₁ - z₂) ∧
            len (P ξ x z) ≤ C_P * H x ^ (p - 1)) ∧
        -- (sc3)
        (∀ (ξ : (Fin n → ℝ) → (Fin n → ℝ)) (ξs : ℕ → (Fin n → ℝ) → (Fin n → ℝ)),
          AEMeasurable ξ (volume.restrict (Ω : Set (Fin n → ℝ))) →
          (∀ x ∈ (Ω : Set (Fin n → ℝ)), len (ξ x) ≤ H x) →
          (∀ j, AEMeasurable (ξs j) (volume.restrict (Ω : Set (Fin n → ℝ)))) →
          (∀ j, ∀ x ∈ (Ω : Set (Fin n → ℝ)), len (ξs j x) ≤ H x) →
          (∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
            Tendsto (fun j => ξs j x) atTop (𝓝 (ξ x))) →
          ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
            ∀ (zs : ℕ → Fin n → ℝ) (z : Fin n → ℝ), Tendsto zs atTop (𝓝 z) →
              Tendsto (fun j => b (ξs j) x (zs j)) atTop (𝓝 (b ξ x z)) ∧
              Tendsto (fun j => P (ξs j) x (zs j)) atTop (𝓝 (P ξ x z))) ∧
        -- `ξ ≡ 0`, `H ≡ 1`: `a = b + P`, `P` bounded, and the recession structure
        ((∀ x ∈ (Ω : Set (Fin n → ℝ)), H x = 1) →
          (∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ∀ z : Fin n → ℝ,
            len (P (fun _ => 0) x z) ≤ C_P) ∧
          ∀ A : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ),
            IsCaratheodory Ω A → SatisfiesHomogeneity Ω p hp hpn ν Λ hν hνΛ A →
          ∀ ω : ℝ → ℝ, BddAbove (ω '' Set.Ici 1) → AntitoneOn ω (Set.Ici 1) →
            (∀ r : ℝ, 1 ≤ r → 0 ≤ ω r) →
            (∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ∀ z : Fin n → ℝ, 1 ≤ len z →
              len (a x z - A x z) ≤ Λ + len z ^ (p - 1) * ω (len z)) →
            ∫⁻ r in Set.Ioi (1 : ℝ), ENNReal.ofReal (ω r ^ (p / (p - 1)) / r) < ⊤ →
            SatisfiesCenteredStructure Ω p hp hpn ν₂ Λ₂ (b (fun _ => 0)) ∧
            IsCaratheodory Ω (fun x z => b (fun _ => 0) x z - A x z) ∧
            SatisfiesHomogeneity Ω p hp hpn ν₂ Λ₂ hν₂ hνΛ₂ A ∧
            (∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ∀ z : Fin n → ℝ, 1 ≤ len z →
              len (b (fun _ => 0) x z - A x z) ≤ Λ₂ + len z ^ (p - 1) * ω (len z)) ∧
            IsCenteredFieldWithRecessionRate Ω p hp hpn (b (fun _ => 0))) := by
  let Λ' : ℝ := (2 : ℝ) ^ (p - 1) * Λ
  let cStar : ℝ := 2 * Λ' * (1 + (3 : ℝ) ^ (p - 1))
  let M₁ : ℝ := max ((2 : ℝ) ^ p * cStar) 1
  let ν₁ : ℝ := (2 : ℝ) ^ (2 - p) * min ν (min cStar 1)
  let Λ₁ : ℝ := 3 * Λ' + (3 : ℝ) ^ (p - 1) * M₁
  obtain ⟨C_P, hν₁, hν₁one, hΛ₁, hC_P, Λ₂, hν₂, hνΛ₂, hStep4⟩ :=
    centerlem.step4 p hp ν Λ hν hνΛ
  refine ⟨ν₁, Λ₁, C_P, hν₁, hν₁one, hΛ₁, hC_P, ν₁, Λ₂, hν₂, hνΛ₂, ?_⟩
  intro n hpn Ω hΩb hΩc hΩL a ha haGrowth H hHm hH
  let aScaled := fun (ξ : (Fin n → ℝ) → (Fin n → ℝ)) x z => H x ^ (1 - p) • a x (ξ x + H x • z)
  let bScaled := fun ξ x z =>
    centerlem.cutoff (len z) • (aScaled ξ x z - aScaled ξ x 0) + M₁ • centerlem.cappedPower p z
  let PScaled := fun ξ x z => aScaled ξ x z - bScaled ξ x z
  let b := fun ξ x z => H x ^ (p - 1) • bScaled ξ x ((H x)⁻¹ • z)
  let P := fun ξ x z => H x ^ (p - 1) • PScaled ξ x ((H x)⁻¹ • z)
  obtain ⟨hEst, hMoving, hRecession⟩ := hStep4 hpn Ω hΩb hΩc hΩL a ha haGrowth H hHm hH
  refine ⟨b, P, ?_, hMoving, ?_⟩
  · intro ξ hξm hξ
    obtain ⟨_, _, _, _, _, _, _, hb, hP, hDecomp⟩ :=
      centerlem.construction p hp ν Λ hν hνΛ hpn Ω hΩb hΩc hΩL a ha haGrowth H ξ hHm hξm
        (fun x hx => ⟨hH x hx, hξ x hx⟩) M₁ (le_max_right _ _)
    refine ⟨hb, hP, ?_⟩
    filter_upwards [hDecomp, hEst ξ hξm hξ] with x hx hSize z z₁ z₂
    exact ⟨(hx z).1, hSize z z₁ z₂⟩
  · intro hHone
    obtain ⟨hP, hRate⟩ := hRecession hHone
    exact ⟨hP, fun A hA hHom ω hωb hωanti hωnonneg hω hDini =>
      (hRate A hA hHom ω hωb hωanti hωnonneg hω hDini).2⟩

end PLaplace.Paper

end
