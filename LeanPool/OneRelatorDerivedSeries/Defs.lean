/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
-- Modified by Lean Pool contributors in December 2026.
module

public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.Commutator.Basic

/-! # The first transfinite derived subgroups and the one-relator conjecture -/

@[expose] public section

namespace LNB2501C273

open scoped commutatorElement

/-- `G^(ω)`: the intersection of all finite terms `G^(n)` of the derived series of `G`
(`arXiv:2501.18306v1`, Section 2.7.1, PDF p. 132: `G^(i) = [G^(i-1), G^(i-1)]`, and `G` is
residually solvable iff `⋂ i, G^(i) = 1`; the transfinite derived series extends the derived
series to arbitrary ordinals, taking intersections at limit ordinals). -/
def derivedOmega (G : Type*) [instG : Group G] : Subgroup G :=
  ⨅ n : ℕ, Subgroup.derivedSeries G n

/-- `G^(ω+1) = [G^(ω), G^(ω)]`: the next term of the transfinite derived series after `G^(ω)`. -/
def derivedOmegaSucc (G : Type*) [instG : Group G] : Subgroup G :=
  ⁅derivedOmega G, derivedOmega G⁆

/-- The one-relator group `F / ⟨⟨w⟩⟩`, where `F = FreeGroup α` is the free group on `α` and
`⟨⟨w⟩⟩` is the normal closure of the single relator `w` (Mathlib's `PresentedGroup {w}`). -/
abbrev OneRelatorGroup {α : Type*} (w : FreeGroup α) : Type _ :=
  PresentedGroup ({w} : Set (FreeGroup α))

/-- `IsResidualRelator w r`: the word `r` witnesses Conjecture 2.7.3 for the one-relator group
`G = F / ⟨⟨w⟩⟩` (`arXiv:2501.18306v1`, PDF p. 133). The three clauses are, in order:

* `w ∈ r [⟨⟨r⟩⟩, ⟨⟨r⟩⟩]`, i.e. `r⁻¹ * w` lies in the commutator subgroup of the normal closure
  `⟨⟨r⟩⟩` of `r` in the free group `F`;
* `G^(ω) = ⟨⟨r⟩⟩_G`, the normal closure in `G` of the image of `r`;
* `G^(ω+1) = G^(ω)`. -/
def IsResidualRelator {α : Type*} (w r : FreeGroup α) : Prop :=
  r⁻¹ * w ∈ ⁅Subgroup.normalClosure ({r} : Set (FreeGroup α)),
      Subgroup.normalClosure ({r} : Set (FreeGroup α))⁆ ∧
    derivedOmega (OneRelatorGroup w) =
      Subgroup.normalClosure {PresentedGroup.mk ({w} : Set (FreeGroup α)) r} ∧
    derivedOmegaSucc (OneRelatorGroup w) = derivedOmega (OneRelatorGroup w)

/-- The formulation with explicit stabilization at `ω` is Conjecture 2.7.3 of
`arXiv:2501.18306v1` (PDF p. 133) and Conjecture 4.8 of `arXiv:2407.09272v2`.
The earlier Conjecture 4.7 of `arXiv:2407.09272v1` states the coset and normal-generation
conditions. For every one-relator group this formulation requires a word satisfying those
conditions together with stabilization at `ω`. The free group may have arbitrary rank. -/
def DerivedSeriesConjecture : Prop :=
  ∀ (α : Type) (w : FreeGroup α), ∃ r : FreeGroup α, IsResidualRelator w r

/-- The relator `[t a t⁻¹, a] a⁻¹` of the Baumslag–Gersten group
`BG(1,2) = ⟨a, t | [a^t, a] = a⟩` (`arXiv:2501.18306v1`, Section 2.7.1, PDF p. 132), written
with `a = of 0`, `t = of 1` and Mathlib's commutator `⁅x, y⁆ = x * y * x⁻¹ * y⁻¹`. -/
def bgRelator : FreeGroup (Fin 2) :=
  ⁅(FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ : FreeGroup (Fin 2)), FreeGroup.of 0⁆ *
    (FreeGroup.of 0)⁻¹

/-- The relator `[a, b]` of the free abelian group `ℤ² = ⟨a, b | [a, b] = 1⟩`
(`arXiv:2501.18306v1`, Section 1.7, PDF p. 62), with `a = of 0`, `b = of 1`. -/
def torusRelator : FreeGroup (Fin 2) :=
  ⁅(FreeGroup.of 0 : FreeGroup (Fin 2)), FreeGroup.of 1⁆

end LNB2501C273
