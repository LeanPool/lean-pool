/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Pure.BPsi
public import LeanPool.SolaUnique.Paper.Prelim.Centered
public import LeanPool.SolaUnique.Frozen.Sobolev.MemSobolev
public import LeanPool.SolaUnique.Frozen.Solution.SatisfiesEnergyEquation
public import LeanPool.SolaUnique.Frozen.Measure.IsEnergyMeasure
public import LeanPool.SolaUnique.Frozen.Capacity.IsPolar
public import LeanPool.SolaUnique.Frozen.Capacity.IsQuasiContinuousOn
public import LeanPool.SolaUnique.Frozen.Capacity.IsQuasiRepOn
public import LeanPool.SolaUnique.Frozen.Capacity.QuasiEverywhereOn
public import LeanPool.SolaUnique.Library.Sobolev.ACL.Defs
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.Defs
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.MeasureTheory.VectorMeasure.Integral

public import LeanPool.SolaUnique.Paper.Pure.Foldlem.Sobolev
public import LeanPool.SolaUnique.Paper.Pure.Foldlem.Field
public import LeanPool.SolaUnique.Paper.Pure.Foldlem.Pairing
public import LeanPool.SolaUnique.Paper.Pure.Foldlem.Equation
public import LeanPool.SolaUnique.Paper.Pure.Foldlem.Capacity
public import LeanPool.SolaUnique.Paper.Pure.Foldlem.Vague

/-!
# Folding (`foldlem`)

Lemma `foldlem`, with the notation of Subsection
`ssec:fold` (`eq:BPsi`): a boundary chart `(𝒰, Ψ)` (`IsBoundaryChart`),
`J = DΨ` (`chartJacobian`), a relatively open `O ⊂ 𝒰 ∩ Ω̄` (`IsFoldPatch`), the folded patch
`O_Ψ = Ψ⁻¹(O) ∪ R(Ψ⁻¹(O))` (`foldedPatch`), `R = reflectLast`, and the folds `w_Ψ`
(`foldFunction`), `α_Ψ` (`foldMeasure`), `B_Ψ` (`foldField`). The open sets `O ∩ Ω` and `O_Ψ` are
given as `Opens` `OΩ`, `OΨ` with these carriers; `𝒬 = (-1, 1)ⁿ` is `openBox`, `𝒬⁺ = 𝒬 ∩ {y_n > 0}`.

* (fo1) For `r ≥ 1` there is `c` (depending on the fixed chart, patch and `r`) such that for
  `w ∈ W^{1,r}(O ∩ Ω)` with gradient `Dw`, `w_Ψ ∈ W^{1,r}(O_Ψ)` with a gradient `Dw_Ψ` satisfying
  `‖w_Ψ‖ ≤ c ‖w‖` (norms `‖v‖_{Lʳ} + ‖Dv‖_{Lʳ}`), `Dw_Ψ(y) = J(y)ᵀ Dw(Ψ(y))` for a.e.
  `y ∈ O_Ψ ∩ 𝒬⁺`, and `Dw_Ψ(Ry) = R Dw_Ψ(y)` for a.e. `y ∈ O_Ψ`. Folding commutes with compositions
  with Lipschitz functions and with products (pointwise on `O_Ψ`; off `O_Ψ` the fold is `0`).
* (fo2) Folding preserves centered fields, and centered fields with recession rate with the folded
  decomposition `b_Ψ = A_Ψ + E_Ψ`; "the new constants and the new function `ω_Ψ` depend only on
  `n, p, ν, Λ, ω` and the bi-Lipschitz constant of `Ψ`": they are chosen after these (the
  bi-Lipschitz constant is an `L` with `LipPair Ψ L L`) and before the domain, the chart and the
  field. The structure of a centered field with recession rate with given constants, decomposition
  and rate is the body of `IsCenteredFieldWithRecessionRate`, written out (`RecessionData`).
* (fo3) For every field `B` and `w, φ ∈ W^{1,1}(O ∩ Ω)` and every weak gradients `Dw_Ψ, Dφ_Ψ` of the
  folds on `O_Ψ`: the pointwise identity (eq:fold-pair) a.e. on `O_Ψ ∩ 𝒬⁺`, the invariance of its
  left side under `R` a.e. on `O_Ψ`, and (eq:fold-int) for every (Lebesgue) measurable `f` on
  `O ∩ Ω` "whenever one side is defined": if one of the two integrands is integrable, both are,
  and the identity holds.
* (fo4) For a Carathéodory `B` with `(growth)₁` (`|B(x, z)| ≤ Λ(1 + |z|^{p-1})`), an energy measure
  `α` on `Ω̄` and `U ∈ W^{1,p}(Ω)` solving the Neumann equation with `B` and `α` (the frozen
  equation, test space `W^{1,p}(Ω)`): the restriction of `α_Ψ` to every ball `B' ⋐ O_Ψ` is in
  `(W^{1,p}_0(B'))'` (the inequality of the frozen `IsEnergyMeasure` for the Dirichlet problem on
  `B'`, tested with `C_c^∞(B')`), and the folded equation holds on `O_Ψ` for every weak gradient of
  `U_Ψ` and every `Φ ∈ C_c^∞(O_Ψ)`, with its integrand integrable.
* (fo5) `E ⊂ O` is polar iff `Ψ⁻¹(E) ∪ R(Ψ⁻¹(E))` is polar; `α_Ψ` does not charge polar sets if
  `α ⌞ O` does not, and is carried by a polar set if `α ⌞ O` is (read with total variations); for
  `w ∈ W^{1,p}(Ω) ∩ L^∞(Ω)`, every quasi-continuous representative of `w_Ψ` on `O_Ψ` agrees q.e. on
  `O_Ψ` with the fold of every quasi-continuous representative of `w` on `Ω̄` (`IsQuasiRepOn`).
* (fo6) If `α_j → α` weakly on `C(Ω̄)`, then `(α_j)_Ψ → α_Ψ` vaguely on `O_Ψ` (tested with
continuous
  compactly supported functions with support in `O_Ψ`).
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace.Paper

/-- `foldlem`: the folding lemma, clauses (fo1)–(fo6). -/
theorem foldlem {k : ℕ} (Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin (k + 1) → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin (k + 1) → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin (k + 1) → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < ((k + 1 : ℕ) : ℝ))
    (Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ))
    (O : Set (Fin (k + 1) → ℝ)) (hO : IsFoldPatch Ω Ψ O)
    (OΩ : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (hOΩ : (OΩ : Set (Fin (k + 1) → ℝ)) = O ∩ (Ω : Set (Fin (k + 1) → ℝ)))
    (OΨ : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (hOΨ : (OΨ : Set (Fin (k + 1) → ℝ)) = foldedPatch Ω Ψ O hO) :
    let 𝒬 : TopologicalSpace.Opens (Fin (k + 1) → ℝ) :=
      openBox (n := k + 1) (fun _ => -1) (fun _ => 1)
    let upper : Set (Fin (k + 1) → ℝ) := {y | 0 < y (Fin.last k)}
    -- a centered field with recession rate with constants `ν, Λ`, decomposition `A, E`, rate `ω`
    let RecessionData : (Q : TopologicalSpace.Opens (Fin (k + 1) → ℝ)) → (ν Λ : ℝ) →
        0 < ν → ν < Λ → ((Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ)) →
        ((Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ)) →
        ((Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ)) → (ℝ → ℝ) → Prop :=
      fun Q ν Λ hν hνΛ b A E rate =>
        SatisfiesCenteredStructure Q p hp hpn ν Λ b ∧
        (∀ x ∈ (Q : Set (Fin (k + 1) → ℝ)), ∀ z, b x z = A x z + E x z) ∧
        IsCaratheodory Q A ∧ IsCaratheodory Q E ∧
        SatisfiesHomogeneity Q p hp hpn ν Λ hν hνΛ A ∧
        BddAbove (rate '' Set.Ici 1) ∧ AntitoneOn rate (Set.Ici 1) ∧
        (∀ r : ℝ, 1 ≤ r → 0 ≤ rate r) ∧
        (∀ᵐ x ∂volume.restrict (Q : Set (Fin (k + 1) → ℝ)), ∀ z : Fin (k + 1) → ℝ, 1 ≤ len z →
          len (E x z) ≤ Λ + len z ^ (p - 1) * rate (len z)) ∧
        ∫⁻ r in Set.Ioi (1 : ℝ), ENNReal.ofReal (rate r ^ conjExponent (k + 1) p hp hpn / r) < ⊤
    -- (fo1); the constant depends on the chart, `p` and `r`, and serves every patch `O'`
    (∀ (r : ℝ) (hr : 1 ≤ r), ∃ c : ℝ,
      ∀ (O' : Set (Fin (k + 1) → ℝ)) (hO' : IsFoldPatch Ω Ψ O')
        (OΩ' OΨ' : TopologicalSpace.Opens (Fin (k + 1) → ℝ)),
        (OΩ' : Set (Fin (k + 1) → ℝ)) = O' ∩ (Ω : Set (Fin (k + 1) → ℝ)) →
        (OΨ' : Set (Fin (k + 1) → ℝ)) = foldedPatch Ω Ψ O' hO' →
      ∀ (w : (Fin (k + 1) → ℝ) → ℝ) (Dw : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ)),
        MemSobolev OΩ' r hr w Dw →
        ∃ DwΨ : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ),
          MemSobolev OΨ' r hr (foldFunction Ω Ψ O' hO' w) DwΨ ∧
          eLpNorm (foldFunction Ω Ψ O' hO' w) (ENNReal.ofReal r)
              (volume.restrict (OΨ' : Set (Fin (k + 1) → ℝ))) +
            eLpNorm DwΨ (ENNReal.ofReal r) (volume.restrict (OΨ' : Set (Fin (k + 1) → ℝ))) ≤
            ENNReal.ofReal c *
              (eLpNorm w (ENNReal.ofReal r) (volume.restrict (OΩ' : Set (Fin (k + 1) → ℝ))) +
                eLpNorm Dw (ENNReal.ofReal r) (volume.restrict (OΩ' : Set (Fin (k + 1) → ℝ)))) ∧
          (∀ᵐ y ∂volume.restrict ((OΨ' : Set (Fin (k + 1) → ℝ)) ∩ upper),
            DwΨ y = (chartJacobian Ψ y).transpose.mulVec (Dw (Ψ y))) ∧
          ∀ᵐ y ∂volume.restrict (OΨ' : Set (Fin (k + 1) → ℝ)),
            DwΨ (reflectLast y) = reflectLast (DwΨ y)) ∧
    (∀ (F : ℝ → ℝ) (K : NNReal), LipschitzWith K F → ∀ (w : (Fin (k + 1) → ℝ) → ℝ),
      ∀ y ∈ foldedPatch Ω Ψ O hO, foldFunction Ω Ψ O hO (F ∘ w) y = F (foldFunction Ω Ψ O hO w y)) ∧
    (∀ (w v : (Fin (k + 1) → ℝ) → ℝ), ∀ y ∈ foldedPatch Ω Ψ O hO,
      foldFunction Ω Ψ O hO (fun x => w x * v x) y =
        foldFunction Ω Ψ O hO w y * foldFunction Ω Ψ O hO v y) ∧
    -- (fo2)
    (∀ (ν Λ : ℝ) (L : NNReal), ∃ ν' Λ' : ℝ,
      ∀ (Ω' : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
        (Ψ' : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ))
        (hΨ' : IsBoundaryChart Ω' Ψ'), LipPair Ψ' L L →
        ∀ B : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ),
          SatisfiesCenteredStructure Ω' p hp hpn ν Λ B →
          SatisfiesCenteredStructure 𝒬 p hp hpn ν' Λ' (foldField Ω' Ψ' hΨ' B)) ∧
    (∀ (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ) (rate : ℝ → ℝ) (L : NNReal),
      ∃ (ν' Λ' : ℝ) (hν' : 0 < ν') (hνΛ' : ν' < Λ') (rate' : ℝ → ℝ),
      ∀ (Ω' : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
        (Ψ' : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ))
        (hΨ' : IsBoundaryChart Ω' Ψ'), LipPair Ψ' L L →
        ∀ b A E : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ),
          RecessionData Ω' ν Λ hν hνΛ b A E rate →
          RecessionData 𝒬 ν' Λ' hν' hνΛ' (foldField Ω' Ψ' hΨ' b) (foldField Ω' Ψ' hΨ' A)
            (foldField Ω' Ψ' hΨ' E) rate') ∧
    -- (fo3)
    (∀ (B : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ))
      (w φ : (Fin (k + 1) → ℝ) → ℝ) (Dw Dφ : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ)),
      MemSobolev OΩ 1 le_rfl w Dw → MemSobolev OΩ 1 le_rfl φ Dφ →
      ∀ DwΨ DφΨ : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ),
        HasWeakGradient OΨ (foldFunction Ω Ψ O hO w) DwΨ →
        HasWeakGradient OΨ (foldFunction Ω Ψ O hO φ) DφΨ →
        let pairΨ : (Fin (k + 1) → ℝ) → ℝ := fun y =>
          dot (foldField Ω Ψ hO.1 B y (DwΨ y)) (DφΨ y)
        (∀ᵐ y ∂volume.restrict ((OΨ : Set (Fin (k + 1) → ℝ)) ∩ upper),
          pairΨ y = |(chartJacobian Ψ y).det| * dot (B (Ψ y) (Dw (Ψ y))) (Dφ (Ψ y))) ∧
        (∀ᵐ y ∂volume.restrict (OΨ : Set (Fin (k + 1) → ℝ)), pairΨ (reflectLast y) = pairΨ y) ∧
        ∀ f : (Fin (k + 1) → ℝ) → ℝ,
          AEMeasurable f (volume.restrict (OΩ : Set (Fin (k + 1) → ℝ))) →
          (Integrable (fun y => foldFunction Ω Ψ O hO f y * pairΨ y)
              (volume.restrict (OΨ : Set (Fin (k + 1) → ℝ))) ∨
            Integrable (fun x => f x * dot (B x (Dw x)) (Dφ x))
              (volume.restrict (OΩ : Set (Fin (k + 1) → ℝ)))) →
          Integrable (fun y => foldFunction Ω Ψ O hO f y * pairΨ y)
              (volume.restrict (OΨ : Set (Fin (k + 1) → ℝ))) ∧
            Integrable (fun x => f x * dot (B x (Dw x)) (Dφ x))
              (volume.restrict (OΩ : Set (Fin (k + 1) → ℝ))) ∧
            ∫ y in (OΨ : Set (Fin (k + 1) → ℝ)), foldFunction Ω Ψ O hO f y * pairΨ y =
              2 * ∫ x in (OΩ : Set (Fin (k + 1) → ℝ)), f x * dot (B x (Dw x)) (Dφ x)) ∧
    -- (fo4)
    (∀ (B : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ)) (ΛB : ℝ),
      IsCaratheodory Ω B →
      (∀ᵐ x ∂volume.restrict (Ω : Set (Fin (k + 1) → ℝ)), ∀ z : Fin (k + 1) → ℝ,
        len (B x z) ≤ ΛB * (1 + len z ^ (p - 1))) →
      ∀ α : SignedMeasure ↥(Problem.neumann.carrier Ω),
        IsEnergyMeasure Problem.neumann Ω hΩb p α →
      ∀ U : SobolevSpace Ω p, SatisfiesEnergyEquation Problem.neumann Ω hΩb hΩL p B α 0 U →
        (∀ (x₀ : Fin (k + 1) → ℝ) (ρ : ℝ), 0 < ρ →
          closure (euclidBall x₀ ρ : Set (Fin (k + 1) → ℝ)) ⊆ OΨ →
          ∃ c : ℝ, ∀ Φ : (Fin (k + 1) → ℝ) → ℝ, ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
            tsupport Φ ⊆ (euclidBall x₀ ρ : Set (Fin (k + 1) → ℝ)) →
            ∃ v : SobolevSpace (euclidBall x₀ ρ) p,
              v.value =ᵐ[volume.restrict (euclidBall x₀ ρ : Set (Fin (k + 1) → ℝ))] Φ ∧
              (foldMeasure Ω Ψ O hO α).Integrable Φ ∧
              |∫ᵛ y, Φ y ∂<•(foldMeasure Ω Ψ O hO α)| ≤ c * ‖v‖) ∧
        ∀ DUΨ : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ),
          HasWeakGradient OΨ (foldFunction Ω Ψ O hO (fun x => U.value x)) DUΨ →
          ∀ Φ : (Fin (k + 1) → ℝ) → ℝ, ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
            tsupport Φ ⊆ (OΨ : Set (Fin (k + 1) → ℝ)) →
            Integrable (fun y => dot (foldField Ω Ψ hO.1 B y (DUΨ y))
                (fun i => fderiv ℝ Φ y (Pi.single i 1)))
              (volume.restrict (OΨ : Set (Fin (k + 1) → ℝ))) ∧
            ∫ y in (OΨ : Set (Fin (k + 1) → ℝ)),
                dot (foldField Ω Ψ hO.1 B y (DUΨ y)) (fun i => fderiv ℝ Φ y (Pi.single i 1)) =
              ∫ᵛ y, Φ y ∂<•(foldMeasure Ω Ψ O hO α)) ∧
    -- (fo5)
    (∀ E : Set (Fin (k + 1) → ℝ), E ⊆ O →
      (IsPolar p E ↔ IsPolar p (Ψ.symm '' E ∪ reflectLast '' (Ψ.symm '' E)))) ∧
    (∀ α : SignedMeasure ↥(closure (Ω : Set (Fin (k + 1) → ℝ))),
      (∀ E : Set ↥(closure (Ω : Set (Fin (k + 1) → ℝ))), MeasurableSet E →
        IsPolar p (Subtype.val '' E) → α.totalVariation (E ∩ Subtype.val ⁻¹' O) = 0) →
      ∀ F : Set (Fin (k + 1) → ℝ), MeasurableSet F → IsPolar p F →
        (foldMeasure Ω Ψ O hO α).totalVariation F = 0) ∧
    (∀ α : SignedMeasure ↥(closure (Ω : Set (Fin (k + 1) → ℝ))),
      (∃ E : Set ↥(closure (Ω : Set (Fin (k + 1) → ℝ))), MeasurableSet E ∧
        IsPolar p (Subtype.val '' E) ∧ α.totalVariation (Eᶜ ∩ Subtype.val ⁻¹' O) = 0) →
      ∃ F : Set (Fin (k + 1) → ℝ), MeasurableSet F ∧ IsPolar p F ∧
        (foldMeasure Ω Ψ O hO α).totalVariation Fᶜ = 0) ∧
    (∀ w : SobolevSpace Ω p, MemLp w.value ⊤ (volume.restrict (Ω : Set (Fin (k + 1) → ℝ))) →
      ∀ f : (Fin (k + 1) → ℝ) → ℝ, IsQuasiRepOn p Problem.neumann Ω hΩb hΩL w f →
      ∀ F : (Fin (k + 1) → ℝ) → ℝ, IsQuasiContinuousOn p (OΨ : Set (Fin (k + 1) → ℝ)) F →
        F =ᵐ[volume.restrict (OΨ : Set (Fin (k + 1) → ℝ))]
          foldFunction Ω Ψ O hO (fun x => w.value x) →
        QuasiEverywhereOn p (OΨ : Set (Fin (k + 1) → ℝ))
          (fun y => F y = foldFunction Ω Ψ O hO f y)) ∧
    -- (fo6)
    (∀ (α : ℕ → SignedMeasure ↥(closure (Ω : Set (Fin (k + 1) → ℝ))))
      (α₀ : SignedMeasure ↥(closure (Ω : Set (Fin (k + 1) → ℝ)))),
      (∀ φ : C(↥(closure (Ω : Set (Fin (k + 1) → ℝ))), ℝ),
        Tendsto (fun j => ∫ᵛ x, φ x ∂<•(α j)) atTop (𝓝 (∫ᵛ x, φ x ∂<•α₀))) →
      ∀ Φ : (Fin (k + 1) → ℝ) → ℝ, Continuous Φ → HasCompactSupport Φ →
        tsupport Φ ⊆ (OΨ : Set (Fin (k + 1) → ℝ)) →
        Tendsto (fun j => ∫ᵛ y, Φ y ∂<•(foldMeasure Ω Ψ O hO (α j))) atTop
          (𝓝 (∫ᵛ y, Φ y ∂<•(foldMeasure Ω Ψ O hO α₀)))) := by
  intro Q upper RecessionData
  obtain ⟨hs, hc, hm⟩ := foldlem.sobolev Ω Ψ O hO
  obtain ⟨hf, hr⟩ := foldlem.field p hp hpn (k := k)
  obtain ⟨hpol, hdiff, hsing, hrep⟩ := foldlem.capacity Ω hΩb hΩL p hp hpn Ψ O hO OΨ hOΨ
  refine ⟨?_, hc, hm, hf, ?_, foldlem.pairing Ω Ψ O hO OΩ OΨ hOΩ hOΨ,
    ?_, hpol, hdiff, hsing, hrep, ?_⟩
  · intro r hr
    obtain ⟨L₁, L₂, hL⟩ := hO.1.2.1
    obtain ⟨c, _, h⟩ := hs r hr L₁ L₂
    exact ⟨c, fun O' hO' => h Ω Ψ O' hO' hL⟩
  · intro ν Λ hν hνΛ rate L
    obtain ⟨ν', Λ', hν', hνΛ', h⟩ := hr ν Λ hν hνΛ rate L
    exact ⟨ν', Λ', hν', hνΛ', _, h⟩
  · intro B ΛB hB hGrowth α hα U hU
    obtain ⟨⟨c, hball⟩, heq⟩ :=
      foldlem.equation Ω hΩb hΩc hΩL p hp hpn Ψ O hO OΨ hOΨ B ΛB hB hGrowth α hα U hU
    exact ⟨fun x ρ hρ hsub => ⟨c, hball x ρ hρ hsub⟩, heq⟩
  · intro α α₀ hα Φ hΦ hcΦ hsΦ
    exact foldlem.vague Ω Ψ O hO α α₀ hα Φ hΦ hcΦ (hOΨ ▸ hsΦ)

end PLaplace.Paper

end
