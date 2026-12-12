/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.NovakCompactSets
public import LeanPool.TopologyByExample.Spaces.KatetovSubspace
public import LeanPool.TopologyByExample.Theorems.SeqCompactProduct

/-!
# Initial grid properties of Novak's space

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section
open Set Filter Cardinal Topology TopologicalSpace
namespace TopologyByExample.NovakSpace

/-- The principal point associated to a natural number. -/
def nat (n : ℕ) : Carrier := ⟨pure n, Or.inl (mem_range_self n)⟩

instance : Nonempty Carrier := ⟨nat 0⟩

/-- Novak's space is separable, with the principal points as a countable dense set. -/
theorem separableSpace : SeparableSpace Carrier := by
  refine ⟨⟨range nat, countable_range _, Subtype.dense_iff.2 ?_⟩⟩
  rw [← range_comp]
  exact fun _ _ ↦ denseRange_pure.closure_range ▸ mem_univ _

/-- Novak's space is extremally disconnected as a dense subspace of beta N. -/
theorem extremallyDisconnected : ExtremallyDisconnected Carrier :=
  have := StoneCechNaturals.extremallyDisconnected
  ExtremallyDisconnected.of_dense dense_underlying

/-- Novak's space is not compact, since its square is not countably compact. -/
theorem not_compactSpace : ¬CompactSpace Carrier := by
  intro h
  let := h
  exact not_countablyCompactSpace_square inferInstance

/-- Novak's space is not sequentially compact. -/
theorem not_seqCompactSpace : ¬SeqCompactSpace Carrier := by
  intro h
  let := h
  exact not_countablyCompactSpace_square inferInstance

/-- Novak's space is not first countable. -/
theorem not_firstCountableTopology : ¬FirstCountableTopology Carrier := by
  intro h
  let := h
  exact not_seqCompactSpace inferInstance

/-- Novak's space is not weakly locally compact. -/
theorem not_weaklyLocallyCompactSpace : ¬WeaklyLocallyCompactSpace Carrier := by
  intro h
  let := h
  have hd : DiscreteTopology Carrier := by
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro x
    obtain ⟨K, hK, hx⟩ := exists_compact_mem_nhds x
    exact isOpen_singleton_of_finite_mem_nhds x hx (finite_of_isCompact hK)
  let := hd
  exact not_firstCountableTopology inferInstance

/-- Novak's space is not sigma compact, since its compact subsets are finite. -/
theorem not_sigmaCompactSpace : ¬SigmaCompactSpace Carrier := by
  intro h
  let := h
  have hc : (univ : Set Carrier).Countable := by
    rw [← iUnion_compactCovering]
    exact countable_iUnion fun n ↦
      (finite_of_isCompact (isCompact_compactCovering Carrier n)).countable
  have hm : Cardinal.mk Carrier ≤ ℵ₀ := mk_le_aleph0_iff.mpr (countable_univ_iff.mp hc)
  rw [cardinal_carrier] at hm
  exact NovakAccumulation.aleph0_lt_kappa.not_ge hm

/-- The carrier is larger than the continuum. -/
theorem not_cardinalityContinuum : ¬CardinalityContinuum Carrier := by
  unfold CardinalityContinuum
  rw [cardinal_carrier]
  exact (cantor continuum).ne'

/-- The carrier is not smaller than the continuum. -/
theorem not_cardinalityLessThanContinuum : ¬CardinalityLessThanContinuum Carrier := by
  unfold CardinalityLessThanContinuum
  rw [cardinal_carrier]
  exact (cantor continuum).le.not_gt

/-- The cardinality bound by two to the continuum is attained. -/
theorem cardinalityAtMostTwoToContinuum : CardinalityAtMostTwoToContinuum Carrier :=
  cardinal_carrier.le

/-- Every principal point is isolated. -/
theorem isOpen_singleton_nat (n : ℕ) : IsOpen ({nat n} : Set Carrier) := by
  have he : {nat n} = Subtype.val ⁻¹' {u : Ultrafilter ℕ | {n} ∈ u} := by
    ext x
    constructor
    · rintro rfl
      simp [nat]
    · intro hx
      apply Set.mem_singleton_iff.mpr
      apply Subtype.ext
      exact KatetovSubspace.eq_pure_of_singleton_mem hx
  rw [he]
  exact (ultrafilter_isOpen_basic {n}).preimage continuous_subtype_val

/-- Novak's space has isolated points. -/
theorem hasIsolatedPoint : HasIsolatedPoint Carrier := ⟨nat 0, isOpen_singleton_nat 0⟩

end TopologyByExample.NovakSpace
