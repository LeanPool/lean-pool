/-
Copyright (c) 2022 Yury Kudryashov, 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov, David R. MacIver
-/
module

public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.Topology.Instances.Irrational
public import Mathlib.Topology.Separation.NotNormal
public import LeanPool.TopologyByExample.Spaces.SorgenfreyLine
public import LeanPool.TopologyByExample.Theorems.Category
public import LeanPool.TopologyByExample.Theorems.CompactnessVariants
public import LeanPool.TopologyByExample.Theorems.ConnectednessExtremes
public import LeanPool.TopologyByExample.Theorems.CountableChainCondition
public import LeanPool.TopologyByExample.Theorems.CountableExtent
public import LeanPool.TopologyByExample.Theorems.Disconnectedness
public import LeanPool.TopologyByExample.Theorems.GridProperties
public import LeanPool.TopologyByExample.Theorems.Paracompactness
public import LeanPool.TopologyByExample.Theorems.SeparationVariants

/-!
# The Sorgenfrey plane

The Sorgenfrey plane is the product `ℝₗ × ℝₗ` of two copies of the Sorgenfrey line
`TopologyByExample.SorgenfreyLine`. We introduce no new type for it, so results about products
apply to it directly.

We prove that each antidiagonal `{x | x.1 + x.2 = c}` is a closed discrete subset of cardinality
continuum. Hence the plane is neither Lindelöf nor normal, although the line is both.

## Main statements

* `TopologyByExample.SorgenfreyLine.isClosed_antidiagonal`
* `TopologyByExample.SorgenfreyLine.cardinal_antidiagonal`
* `TopologyByExample.SorgenfreyLine.exists_closed_discrete_continuum_le_prod`: the plane has a
  closed discrete subset of cardinality `𝔠`.
* `TopologyByExample.SorgenfreyLine.not_countableExtent_prod`: the plane does not have countable
  extent.
* `TopologyByExample.SorgenfreyLine.not_lindelofSpace_prod`: the plane is not Lindelöf.
* `TopologyByExample.SorgenfreyLine.not_normalSpace_prod`: the plane is not normal.
* `TopologyByExample.SorgenfreyLine.not_separatedNhds_rat_irrational_antidiag`: an explicit pair of
  disjoint closed sets that cannot be separated.

## Provenance

Everything here except `not_countable_antidiagonal`, `exists_closed_discrete_continuum_le_prod`,
`not_countableExtent_prod` and `not_lindelofSpace_prod` is adapted from
Mathlib's `Counterexamples/SorgenfreyLine.lean` by Yury Kudryashov, at the Mathlib commit this
project pins. The changes are the namespace (`Counterexample` became `TopologyByExample`) and the
split into a separate file; `not_separableSpace_antidiagonal` now goes through
`not_countable_antidiagonal`; Mathlib's derivation of non-metrizability and non-second-countability
of the line from `not_normalSpace_prod` is replaced by direct proofs in
`TopologyByExample.Spaces.SorgenfreyLine`.

## References

* L. A. Steen and J. A. Seebach, *Counterexamples in Topology*, Example 84.
* R. H. Sorgenfrey, *On the topological product of paracompact spaces*,
  Bull. Amer. Math. Soc. 53 (1947), 631–632.

## Tags

Sorgenfrey plane, Lindelöf, normal space, counterexample

This file was written by Claude (Anthropic's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter TopologicalSpace
open scoped Topology Cardinal TopologyByExample.SorgenfreyLine

namespace TopologyByExample.SorgenfreyLine

export Counterexample.SorgenfreyLine (isClosed_antidiagonal isClopen_Ici_prod
  cardinal_antidiagonal isClosed_of_subset_antidiagonal not_normalSpace_prod
  isSeparable_antidiagonal nhds_prod_antitone_basis_inv_pnat
  not_separatedNhds_rat_irrational_antidiag)

theorem not_countable_antidiagonal (c : ℝₗ) : ¬{x : ℝₗ × ℝₗ | x.1 + x.2 = c}.Countable := by
  rw [← countable_coe_iff, ← Cardinal.mk_le_aleph0_iff, cardinal_antidiagonal, not_le]
  exact Cardinal.aleph0_lt_continuum

/-- Any subset of an antidiagonal `{(x, y) : ℝₗ × ℝₗ | x + y = c}` is a closed set. -/
theorem exists_closed_discrete_continuum_le_prod :
    ∃ s : Set (ℝₗ × ℝₗ), IsClosed s ∧ IsDiscrete s ∧ 𝔠 ≤ #s :=
  ⟨_, isClosed_antidiagonal 0, isDiscrete_iff_discreteTopology.2 inferInstance,
    (cardinal_antidiagonal 0).ge⟩

/-- The Sorgenfrey plane `ℝₗ × ℝₗ` does not have countable extent: the antidiagonal is an
uncountable set with no accumulation point (it is closed and discrete). -/
theorem not_countableExtent_prod :
    ¬∀ s : Set (ℝₗ × ℝₗ), ¬s.Countable → ∃ x, AccPt x (𝓟 s) := fun h ↦
  not_countable_antidiagonal 0 <| countableExtent_iff.1 h _ (isClosed_antidiagonal 0)
    (isDiscrete_iff_discreteTopology.2 inferInstance)

/-- The Sorgenfrey plane `ℝₗ × ℝₗ` is not a Lindelöf space: the antidiagonal is a closed,
discrete, uncountable subset. -/
theorem not_lindelofSpace_prod : ¬LindelofSpace (ℝₗ × ℝₗ) := fun _ ↦
  not_countableExtent_prod countableExtent_of_lindelofSpace

/-- The Sorgenfrey plane `ℝₗ × ℝₗ` is not a normal space. -/
theorem not_separableSpace_antidiagonal (c : ℝₗ) :
    ¬SeparableSpace {x : ℝₗ × ℝₗ | x.1 + x.2 = c} := by
  rw [separableSpace_iff_countable]
  exact not_countable_antidiagonal c

theorem baireSpace_prod : BaireSpace (ℝₗ × ℝₗ) := by
  refine baireSpace_of_continuous_of_surjective
    (f := Prod.map toReal toReal) (continuous_toReal.prodMap continuous_toReal)
    (toReal.surjective.prodMap toReal.surjective) fun U hU ⟨⟨a, b⟩, hab⟩ ↦ ?_
  obtain ⟨⟨a', b'⟩, ⟨ha, hb⟩, hU'⟩ :=
    ((nhds_basis_Ico a).prod_nhds (nhds_basis_Ico b)).mem_iff.1 (hU.mem_nhds hab)
  refine ⟨Ioo (toReal a) (toReal a') ×ˢ Ioo (toReal b) (toReal b'),
    isOpen_Ioo.prod isOpen_Ioo, (nonempty_Ioo.2 (toReal_lt_toReal.2 ha)).prod
      (nonempty_Ioo.2 (toReal_lt_toReal.2 hb)), fun ⟨z, w⟩ hz ↦ hU' ?_⟩
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
  exact ⟨⟨(toReal_lt_toReal.1 h1).le, toReal_lt_toReal.1 h2⟩,
    (toReal_lt_toReal.1 h3).le, toReal_lt_toReal.1 h4⟩

/-- The Sorgenfrey plane is of second category in itself. -/
theorem not_isMeagre_univ_prod : ¬IsMeagre (Set.univ : Set (ℝₗ × ℝₗ)) :=
  haveI := baireSpace_prod
  not_isMeagre_univ_of_baireSpace

/-- The Sorgenfrey plane is not countably paracompact: it is separable, and the antidiagonal
`x + y = 0` is a closed discrete subset of cardinality `𝔠`. -/
theorem not_countablyParacompactSpace_prod : ¬CountablyParacompactSpace (ℝₗ × ℝₗ) :=
  (isClosed_antidiagonal 0).not_countablyParacompactSpace_of_continuum_le_mk
    (cardinal_antidiagonal 0).ge

end SorgenfreyLine

end TopologyByExample
