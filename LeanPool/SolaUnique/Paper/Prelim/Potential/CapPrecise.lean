/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Prelim.SsecSuperharmonic
public import LeanPool.SolaUnique.Frozen.Definitions
import LeanPool.SolaUnique.Paper.Prelim.Fieldlem
import LeanPool.SolaUnique.Library.Positive.UpperTruncation.Precise
import LeanPool.SolaUnique.Library.Positive.RieszMeasure.Measure
import LeanPool.SolaUnique.Paper.Prelim.Potential.Conversions

/-!
# The upper caps of a superharmonic function are quasi everywhere precise
(`thm:potential#cap-precise`)

The last sentence of part (p-b) of Proposition `thm:potential`, from its proof: "Moreover, for every
`k ∈ ℝ` the function `min{u, k}` coincides quasi everywhere
in `Q` with its quasi continuous representative." The proof shows
`lim_{r→0} ⨍_{B_r(x)} |v(y) - v(x)| dy = 0` at every `x ∈ Q` for `v = min{u, k}` by the weak
Harnack inequality, and concludes by `(eq:lebesgue)` of Lemma `lem:qc`.

The last conjunct of the clause (p-b) of `thm_potential`, word for word, for a centered field `b`
in `Q` (`IsCenteredField`) and a `b`-superharmonic `u`: every quasi continuous representative `f`
on `Q` of `min{u, k}` equals it quasi everywhere in `Q`. Since `u ≠ -∞` on `Q`, `min{u, k}` is
real on `Q` and is read through `EReal.toReal`.
-/

@[expose] public section

open MeasureTheory

open scoped ContDiff

namespace PLaplace.Paper

/-- `thm:potential#cap-precise`: for `b`-superharmonic `u` in `Q` and every
`k ∈ ℝ`, `min{u, k}` coincides quasi everywhere in `Q` with each of its quasi continuous
representatives. -/
theorem thm_potential.cap_precise {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (p : ℝ) (hp : 2 < p) (hpn : p < n) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hbc : IsCenteredField Q p hp hpn b) (u : (Fin n → ℝ) → EReal)
    (hu : IsSuperharmonic Q p hp hpn b hbc u) :
    letI : Fact (1 ≤ p) := ⟨by linarith⟩
    ∀ (k : ℝ) (f : (Fin n → ℝ) → ℝ), IsQuasiContinuousOn p (Q : Set (Fin n → ℝ)) f →
      f =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))]
        (fun x => (min (u x) (k : EReal)).toReal) →
      QuasiEverywhereOn p (Q : Set (Fin n → ℝ))
        (fun x => f x = (min (u x) (k : EReal)).toReal) := by
  let : Fact (1 ≤ p) := ⟨by linarith⟩
  intro k f hf hae
  obtain ⟨ν, Λ, hb⟩ := hbc
  obtain ⟨hνΛ, hstr, hmono⟩ := centered_structure hb
  have hsuper := positive_superharmonic hνΛ hstr hmono hu
  refine (Positive.upperCap_precise ⟨hp, hpn⟩ hνΛ hstr hmono hsuper k).2.2 f hae ?_
  intro D _ hD ε hε
  obtain ⟨S, hSo, hSc, hcont⟩ := hf ε hε
  exact ⟨S, hSo, hSc, hcont.mono (Set.sdiff_subset_sdiff_left (subset_closure.trans hD))⟩

end PLaplace.Paper

end
