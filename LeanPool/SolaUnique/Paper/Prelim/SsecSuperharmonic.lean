/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Prelim.SsecLocalReg
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.Defs
public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.Semicontinuity.Defs
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Superharmonic functions and Wolff potentials (`ssec:superharmonic`)

In the paper: for a centered field `b` in an open set `Q`, a function
`u : Q → (-∞, ∞]` is `b`-superharmonic in `Q` if it is lower semicontinuous, not identically `+∞`
in any connected component of `Q`, and satisfies the comparison principle: whenever `D ⋐ Q` is
open and `h ∈ C(D̄)` is a weak solution to `-div b(x, Dh) = 0` in `D` with `h ≤ u` on `∂D`, then
`h ≤ u` in `D`. For a nonnegative Radon measure `μ` on `Q`, the Wolff potential is
`W^μ(x, r) = ∫₀^r (μ(B_ϱ(x)) / ϱ^{n-p})^{1/(p-1)} dϱ/ϱ`.

The function `u` is an ambient function with values in `EReal`; its values off `Q` play no part,
and `u x ≠ ⊥` on `Q` records the target `(-∞, ∞]`. `D ⋐ Q` is read as in
`SatisfiesLocalFluxAssumptions`:
`D̄` is compact and contained in `Q`. A weak solution in `D` is `IsLocalWeakSolution D … .eq`, for
the restriction of the centered field to `D` (`IsCenteredField.mono`). The Wolff potential is a
lower Lebesgue integral with values in `[0, ∞]`; the balls are open Euclidean balls (`euclidBall`)
read in the subtype `↥Q`, and the radius `r > 0` has `B_r(x) ⊆ Q`.
-/

@[expose] public section

open MeasureTheory

namespace PLaplace.Paper

/-- A centered field on `Q` is a centered field on every open `D ⊆ Q`, with the same constants. -/
theorem IsCenteredField.mono {n : ℕ} {Q D : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    {hp : 2 < p} {hpn : p < n} {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hDQ : (D : Set (Fin n → ℝ)) ⊆ Q) (hb : IsCenteredField Q p hp hpn b) :
    IsCenteredField D p hp hpn b := by
  obtain ⟨ν, Λ, ⟨hm, hc⟩, hν, hν1, hΛ, hae⟩ := hb
  have hle : volume.restrict (D : Set (Fin n → ℝ)) ≤ volume.restrict (Q : Set (Fin n → ℝ)) :=
    Measure.restrict_mono hDQ le_rfl
  exact ⟨ν, Λ, ⟨fun z => (hm z).mono_measure hle, ae_mono hle hc⟩, hν, hν1, hΛ, ae_mono hle hae⟩

/-- `ssec:superharmonic`: `u : Q → (-∞, ∞]` is `b`-superharmonic in `Q`:
it is lower semicontinuous, not identically `+∞` in any connected component of `Q`, and for every
open `D ⋐ Q` and every `h ∈ C(D̄)` that is a weak solution to `-div b(x, Dh) = 0` in `D` with
`h ≤ u` on `∂D`, it holds that `h ≤ u` in `D`. -/
def IsSuperharmonic {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ) (hp : 2 < p)
    (hpn : p < n) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hb : IsCenteredField Q p hp hpn b) (u : (Fin n → ℝ) → EReal) : Prop :=
  (∀ x ∈ (Q : Set (Fin n → ℝ)), u x ≠ ⊥) ∧
  LowerSemicontinuousOn u Q ∧
  (∀ x ∈ (Q : Set (Fin n → ℝ)), ∃ y ∈ connectedComponentIn (Q : Set (Fin n → ℝ)) x, u y ≠ ⊤) ∧
  ∀ D : TopologicalSpace.Opens (Fin n → ℝ), IsCompact (closure (D : Set (Fin n → ℝ))) →
    ∀ (hDQ : closure (D : Set (Fin n → ℝ)) ⊆ Q) (h : (Fin n → ℝ) → ℝ),
    ContinuousOn h (closure (D : Set (Fin n → ℝ))) →
    IsLocalWeakSolution D p hp hpn b (hb.mono (subset_closure.trans hDQ)) h .eq →
    (∀ x ∈ frontier (D : Set (Fin n → ℝ)), (h x : EReal) ≤ u x) →
    ∀ x ∈ (D : Set (Fin n → ℝ)), (h x : EReal) ≤ u x

/-- `ssec:superharmonic`: the Wolff potential
`W^μ(x, r) = ∫₀^r (μ(B_ϱ(x)) / ϱ^{n-p})^{1/(p-1)} dϱ/ϱ` of a nonnegative Radon measure `μ` on `Q`,
with open Euclidean balls, as a value in `[0, ∞]`. -/
noncomputable def wolffPotential {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ)
    (_hp : 2 < p) (_hpn : p < n) (μ : Measure Q) [IsLocallyFiniteMeasure μ] (x : Q) (r : ℝ)
    (_hr : 0 < r) (_hB : (euclidBall (x : Fin n → ℝ) r : Set (Fin n → ℝ)) ⊆ Q) : ENNReal :=
  ∫⁻ ϱ in Set.Ioo 0 r,
    (μ (Subtype.val ⁻¹' (euclidBall (x : Fin n → ℝ) ϱ : Set (Fin n → ℝ))) /
        ENNReal.ofReal (ϱ ^ ((n : ℝ) - p))) ^ (1 / (p - 1)) / ENNReal.ofReal ϱ

end PLaplace.Paper

end
