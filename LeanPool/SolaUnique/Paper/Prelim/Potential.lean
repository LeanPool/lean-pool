/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Prelim.SsecSuperharmonic
public import LeanPool.SolaUnique.Library.Positive.RieszMeasure.Defs
public import LeanPool.SolaUnique.Library.Common.EuclideanBalls
public import LeanPool.SolaUnique.Frozen.Capacity.IsQuasiContinuousOn
public import LeanPool.SolaUnique.Frozen.Capacity.QuasiEverywhereOn
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.Analysis.Calculus.Deriv.Basic

import LeanPool.SolaUnique.Paper.Prelim.Potential.RepresentativeExists
import LeanPool.SolaUnique.Paper.Prelim.Potential.Riesz
import LeanPool.SolaUnique.Paper.Prelim.Potential.PolarCarrier
import LeanPool.SolaUnique.Paper.Prelim.Potential.Wolff
import LeanPool.SolaUnique.Paper.Prelim.Potential.Test

/-!
# Nonlinear potential theory inputs (`thm:potential`)

The field `b` is centered in the open set `Q` with the constants
`ν, Λ`; the Wolff constant `c_W ≥ 1` depends only on `data = (n, p, ν, Λ)`, so it is
chosen after `n, p, ν, Λ` and before `Q`, `b`, `u`, `x₀`, `r`. The other parts do not use `c_W`.

* (p-a): `v` measurable (`AEMeasurable` on `Q`), real valued, with every `min{v, k}`, `k > 0`, in
  `W^{1,p}_loc(Q)` and a weak supersolution (`IsLocalWeakSolution … .gt`, which contains the
  membership) has a `b`-superharmonic representative.
* (p-b): for `b`-superharmonic `u`: `u(x) = lim_{r→0} ess inf_{B_r(x)} u` at every `x ∈ Q`; every
  `min{u, k}`, `k ∈ ℝ`, is a weak supersolution; `u` is finite a.e. in `Q` and lies in
  `W^{1,s}_loc(Q)` for every `1 ≤ s < s*`, with one weak gradient; the Riesz measure exists and is
  unique (`Positive.IsRieszMeasure`, a regular locally finite measure on `Q`); and every
  quasi continuous representative on `Q` of `min{u, k}` equals it quasi everywhere in `Q`.
* (p-c): for the capacitary decomposition `μ = μ_d + μ_c` of the Riesz measure (in the form of
  `cap_dec.local`), `μ_c({u < ∞}) = 0`.
* (p-d): for `u` `b`-superharmonic and nonnegative in `B_{3r}(x₀) ⊂ Q`, with Riesz measure `μ` on
  that ball, `c_W⁻¹ W^μ(x₀, r) ≤ u(x₀) ≤ c_W (inf_{B_r(x₀)} u + W^μ(x₀, 2r))`, in `EReal`. The
  sentence "superharmonic and nonnegative in `B_{3r}(x₀)`" is read with both properties on the
  ball, the stronger reading; the proof ([KK, Theorem 3.1] on `B_{2r}`) gives it.
* (p-e): for every smooth `φ` with compact support in `Q`, every Lipschitz `h` with `h'` of compact
  support and every weak gradient `Du` of `u`: the limit `h(+∞)` exists, the four integrands are
  integrable, and `∫ h'(u) φ b(x,Du)·Du + ∫ h(u) b(x,Du)·Dφ = ∫ h(u) φ dμ_d + h(+∞) ∫ φ dμ_c`;
  the left-hand side is written as in Section 2.6 of the paper.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace.Paper

/-- `thm:potential`: the facts (p-a)–(p-e) from nonlinear potential theory
for a centered field `b` in `Q` with constants `ν, Λ`; the Wolff constant `c_W` depends only on
`n, p, ν, Λ`. -/
theorem thm_potential (n : ℕ) (p : ℝ) (hp : 2 < p) (hpn : p < n) (ν Λ : ℝ) :
    letI : Fact (1 ≤ p) := ⟨by linarith⟩
    ∃ cW : ℝ, 1 ≤ cW ∧
      ∀ (Q : TopologicalSpace.Opens (Fin n → ℝ)) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
        (hb : SatisfiesCenteredStructure Q p hp hpn ν Λ b),
        let hbc : IsCenteredField Q p hp hpn b := ⟨ν, Λ, hb⟩
        -- (p-a)
        (∀ v : (Fin n → ℝ) → ℝ, AEMeasurable v (volume.restrict (Q : Set (Fin n → ℝ))) →
          (∀ k : ℝ, 0 < k → IsLocalWeakSolution Q p hp hpn b hbc (fun x => min (v x) k) .gt) →
          ∃ u : (Fin n → ℝ) → EReal, IsSuperharmonic Q p hp hpn b hbc u ∧
            u =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] fun x => (v x : EReal)) ∧
        -- (p-b)
        (∀ u : (Fin n → ℝ) → EReal, IsSuperharmonic Q p hp hpn b hbc u →
          (∀ x ∈ (Q : Set (Fin n → ℝ)),
            Tendsto (fun r => essInf u (volume.restrict (euclidBall x r : Set (Fin n → ℝ))))
              (𝓝[>] 0) (𝓝 (u x))) ∧
          (∀ k : ℝ,
            IsLocalWeakSolution Q p hp hpn b hbc (fun x => (min (u x) (k : EReal)).toReal) .gt) ∧
          (∀ᵐ x ∂volume.restrict (Q : Set (Fin n → ℝ)), u x ≠ ⊤) ∧
          (∃ G : (Fin n → ℝ) → (Fin n → ℝ), ∀ (s : ℝ) (hs : 1 ≤ s), s < sStar n p hp hpn →
            MemSobolevLoc Q s hs (fun x => (u x).toReal) G) ∧
          (∃! μ : Measure Q, Positive.IsRieszMeasure Q b u μ) ∧
          (∀ (k : ℝ) (f : (Fin n → ℝ) → ℝ), IsQuasiContinuousOn p (Q : Set (Fin n → ℝ)) f →
            f =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))]
              (fun x => (min (u x) (k : EReal)).toReal) →
            QuasiEverywhereOn p (Q : Set (Fin n → ℝ))
              (fun x => f x = (min (u x) (k : EReal)).toReal))) ∧
        -- (p-c)
        (∀ u : (Fin n → ℝ) → EReal, IsSuperharmonic Q p hp hpn b hbc u →
          ∀ μ : Measure Q, Positive.IsRieszMeasure Q b u μ →
          ∀ μd μc : Measure Q, μ = μd + μc →
            (∀ E : Set Q, MeasurableSet E → IsPolar p (Subtype.val '' E) → μd E = 0) →
            (∃ N : Set Q, MeasurableSet N ∧ IsPolar p (Subtype.val '' N) ∧ μc Nᶜ = 0) →
            μc {x : Q | u (x : Fin n → ℝ) < ⊤} = 0) ∧
        -- (p-d)
        (∀ (x₀ : Fin n → ℝ) (r : ℝ) (hr : 0 < r)
          (hB : (euclidBall x₀ (3 * r) : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)))
          (u : (Fin n → ℝ) → EReal),
          IsSuperharmonic (euclidBall x₀ (3 * r)) p hp hpn b (IsCenteredField.mono hB hbc) u →
          (∀ x ∈ (euclidBall x₀ (3 * r) : Set (Fin n → ℝ)), 0 ≤ u x) →
          ∀ (μ : Measure (euclidBall x₀ (3 * r)))
            (hμ : Positive.IsRieszMeasure (euclidBall x₀ (3 * r)) b u μ),
            letI : IsLocallyFiniteMeasure μ := hμ.2.2.1
            let x₀' : euclidBall x₀ (3 * r) := ⟨x₀, mem_euclidBall_self x₀ (by linarith)⟩
            let W₁ := wolffPotential (euclidBall x₀ (3 * r)) p hp hpn μ x₀' r hr
              (euclidBall_mono x₀ (by linarith))
            let W₂ := wolffPotential (euclidBall x₀ (3 * r)) p hp hpn μ x₀' (2 * r) (by linarith)
              (euclidBall_mono x₀ (by linarith))
            ((cW⁻¹ : ℝ) : EReal) * (W₁ : EReal) ≤ u x₀ ∧
              u x₀ ≤ (cW : EReal) *
                ((⨅ y ∈ (euclidBall x₀ r : Set (Fin n → ℝ)), u y) + (W₂ : EReal))) ∧
        -- (p-e)
        (∀ u : (Fin n → ℝ) → EReal, IsSuperharmonic Q p hp hpn b hbc u →
          ∀ μ : Measure Q, Positive.IsRieszMeasure Q b u μ →
          ∀ μd μc : Measure Q, μ = μd + μc →
            (∀ E : Set Q, MeasurableSet E → IsPolar p (Subtype.val '' E) → μd E = 0) →
            (∃ N : Set Q, MeasurableSet N ∧ IsPolar p (Subtype.val '' N) ∧ μc Nᶜ = 0) →
          ∀ G : (Fin n → ℝ) → (Fin n → ℝ), MemSobolevLoc Q 1 le_rfl (fun x => (u x).toReal) G →
          ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
            tsupport φ ⊆ (Q : Set (Fin n → ℝ)) →
          ∀ (h : ℝ → ℝ) (K : NNReal), LipschitzWith K h → HasCompactSupport (deriv h) →
            ∃ hInf : ℝ, Tendsto h atTop (𝓝 hInf) ∧
              let F₁ := fun x => deriv h (u x).toReal * φ x * dot (b x (G x)) (G x)
              let F₂ := fun x =>
                h (u x).toReal * dot (b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1))
              IntegrableOn F₁ (Q : Set (Fin n → ℝ)) ∧ IntegrableOn F₂ (Q : Set (Fin n → ℝ)) ∧
              Integrable (fun y : Q => h (u y).toReal * φ y) μd ∧
              Integrable (fun y : Q => φ y) μc ∧
              (∫ x in (Q : Set (Fin n → ℝ)), F₁ x) + (∫ x in (Q : Set (Fin n → ℝ)), F₂ x) =
                (∫ y : Q, h (u y).toReal * φ y ∂μd) + hInf * ∫ y : Q, φ y ∂μc) := by
  let : Fact (1 ≤ p) := ⟨by linarith⟩
  obtain ⟨cW, hcW, hW⟩ := thm_potential.wolff n p hp hpn ν Λ
  refine ⟨cW, hcW, ?_⟩
  intro Q b hb hbc
  refine ⟨?_, ?_, ?_, hW Q b hb, ?_⟩
  · intro v hv hcap
    exact thm_potential.representative_exists Q p hp hpn b hbc v hv hcap
  · intro u hu
    exact thm_potential.riesz Q p hp hpn b hbc u hu
  · intro u hu
    exact thm_potential.polar_carrier Q p hp hpn b hbc u hu
  · intro u hu μ hμ μd μc hs hd hc G hG φ hφ hφc hφQ h K hh hder
    obtain ⟨hInf, hlim, hF₁, hF₂, hFd, hFc, he, -⟩ :=
      thm_potential.test Q p hp hpn b hbc u hu μ hμ μd μc hs hd hc G hG φ hφ hφc hφQ h K hh hder
    exact ⟨hInf, hlim, hF₁, hF₂, hFd, hFc, he⟩

end PLaplace.Paper

end
