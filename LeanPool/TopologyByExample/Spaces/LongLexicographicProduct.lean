/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.LongLexicographicOrdinals
public import LeanPool.TopologyByExample.Theorems.BiconnectedProducts
public import LeanPool.TopologyByExample.Theorems.CountableChainCondition
public import LeanPool.TopologyByExample.Theorems.ExactCardinalityTransfers
public import LeanPool.TopologyByExample.Theorems.Metacompactness
import LeanPool.TopologyByExample.Theorems.OmegaBounded
public import LeanPool.TopologyByExample.Theorems.SeqCompactProduct

/-!
# The product of a long lexicographic sum and its compact extension

Let `L` be the long lexicographic sum of half-open lexicographic Hilbert cube blocks indexed by
`ω₁`, and `L*` its extension by a final point. The product `L × L*` is connected, locally
connected, completely regular, countably compact and totally path disconnected, but neither
normal nor biconnected.

It is weakly locally compact (`L` has compact closed intervals and `L*` is compact) and
sequentially compact (both factors are countably compact linearly ordered spaces). It is not
first countable, since countable subsets of `L` are bounded, so the final point of `L*` has no
countable neighbourhood base; and it fails the countable chain condition, since the open
intervals between consecutive block minima of `L` are uncountably many disjoint open sets. It has
cardinality `𝔠`.

This file was written by Codex (OpenAI's AI model) and extended by Claude (Anthropic's AI model),
working under the direction of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology TopologicalSpace Cardinal

namespace TopologyByExample

namespace LongLexicographicBlock

/-- A block, the lexicographic Hilbert cube without its greatest point, has `𝔠` points. -/
theorem cardinality_continuum : CardinalityContinuum LongLexicographicBlock := by
  change #(Iio (⊤ : LexicographicHilbertCube)) = 𝔠
  have : Infinite LexicographicHilbertCube := by
    rw [Cardinal.infinite_iff, LexicographicHilbertCube.cardinality_continuum]
    exact aleph0_le_continuum
  rw [Iio_top, mk_compl_of_infinite, LexicographicHilbertCube.cardinality_continuum]
  rw [mk_singleton, LexicographicHilbertCube.cardinality_continuum]
  exact one_lt_aleph0.trans_le aleph0_le_continuum

end LongLexicographicBlock

/-- The long sum has `𝔠` points: it is the product of `ω₁`, which has at most `𝔠` points, and
a block, which has `𝔠` points. -/
theorem LongLexicographicRay.cardinality_continuum :
    CardinalityContinuum LongLexicographicRay := by
  have h := ExactCardinalityTransfers.prod_left (Y := OmegaOne)
    LongLexicographicBlock.cardinality_continuum omegaOne_cardinal_le_continuum
  unfold CardinalityContinuum at h ⊢
  exact (mk_congr (Equiv.prodComm OmegaOne LongLexicographicBlock)).trans h

/-- Adding a final point to the long sum leaves `𝔠` points. -/
theorem LongLexicographicClosedRay.cardinality_continuum :
    CardinalityContinuum LongLexicographicClosedRay :=
  ExactCardinalityTransfers.option LongLexicographicRay.cardinality_continuum

/-- The product of the long lexicographic sum and the same sum with its final endpoint. -/
def LongLexicographicProduct := LongLexicographicRay × LongLexicographicClosedRay

namespace LongLexicographicProduct

noncomputable instance : TopologicalSpace LongLexicographicProduct :=
  inferInstanceAs (TopologicalSpace (LongLexicographicRay × LongLexicographicClosedRay))

instance : Nonempty LongLexicographicProduct := ⟨(⊥, ⊥)⟩

instance : Nontrivial LongLexicographicRay :=
  ⟨⟨_, _, (LongLexicographicRay.strictMono_ofOmegaOne (Order.lt_succ ⊥)).ne⟩⟩

instance : Nontrivial LongLexicographicClosedRay :=
  inferInstanceAs (Nontrivial (WithTop LongLexicographicRay))

instance : Nontrivial LongLexicographicProduct :=
  inferInstanceAs (Nontrivial (LongLexicographicRay × LongLexicographicClosedRay))

instance : T2Space LongLexicographicProduct :=
  inferInstanceAs (T2Space (LongLexicographicRay × LongLexicographicClosedRay))

instance : CompletelyRegularSpace LongLexicographicProduct :=
  inferInstanceAs (CompletelyRegularSpace (LongLexicographicRay × LongLexicographicClosedRay))

instance : ConnectedSpace LongLexicographicProduct :=
  inferInstanceAs (ConnectedSpace (LongLexicographicRay × LongLexicographicClosedRay))

instance : LocallyConnectedSpace LongLexicographicProduct :=
  inferInstanceAs (LocallyConnectedSpace (LongLexicographicRay × LongLexicographicClosedRay))

instance : TotallyPathDisconnectedSpace LongLexicographicProduct :=
  inferInstanceAs (TotallyPathDisconnectedSpace (LongLexicographicRay × LongLexicographicClosedRay))

/-- The closure of a countable set is contained in a compact product of initial intervals. -/
theorem omegaBounded : ∀ s : Set LongLexicographicProduct, s.Countable → IsCompact (closure s) := by
  intro s hs
  have hK := (LongLexicographicRay.omegaBounded _ (hs.image Prod.fst)).prod
    (isCompact_univ (X := LongLexicographicClosedRay))
  exact hK.of_isClosed_subset isClosed_closure (closure_minimal
    (fun p hp => ⟨subset_closure ⟨p, hp, rfl⟩, mem_univ _⟩)
    (isClosed_closure.prod isClosed_univ))

/-- The product is countably compact because it is ω-bounded. -/
instance : CountablyCompactSpace LongLexicographicProduct :=
  countablyCompactSpace_of_omegaBounded omegaBounded

instance : CountablyMetacompactSpace LongLexicographicProduct := inferInstance

/-- The ordinal plank embeds as a closed subset. -/
theorem isClosedEmbedding_ordinalProduct : IsClosedEmbedding
    (Prod.map LongLexicographicRay.ofOmegaOne LongLexicographicClosedRay.ofOrdinal :
      OmegaOne × WithTop OmegaOne → LongLexicographicProduct) :=
  LongLexicographicRay.isClosedEmbedding_ofOmegaOne.prodMap
    LongLexicographicClosedRay.isClosedEmbedding_ofOrdinal

/-- The closed ordinal plank prevents normality. -/
theorem not_normalSpace : ¬ NormalSpace LongLexicographicProduct := by
  intro h
  let : NormalSpace (LongLexicographicRay × LongLexicographicClosedRay) := h
  exact OmegaOne.not_normalSpace_prod_withTop isClosedEmbedding_ordinalProduct.normalSpace

/-- Neither factor is a singleton, so the product is not biconnected. -/
theorem not_biconnectedSpace : ¬ BiconnectedSpace LongLexicographicProduct := by
  intro h
  have : BiconnectedSpace (LongLexicographicRay × LongLexicographicClosedRay) := h
  rcases subsingleton_or_subsingleton_of_biconnected_prod
    (X := LongLexicographicRay) (Y := LongLexicographicClosedRay) with h | h
  · exact not_subsingleton LongLexicographicRay h
  · exact not_subsingleton LongLexicographicClosedRay h

/-- The product is weakly locally compact: `L` has compact closed intervals and `L*` is compact. -/
instance instWeaklyLocallyCompactSpace : WeaklyLocallyCompactSpace LongLexicographicProduct :=
  inferInstanceAs (WeaklyLocallyCompactSpace (LongLexicographicRay × LongLexicographicClosedRay))

/-- The product is sequentially compact, as a product of two sequentially compact spaces. -/
instance instSeqCompactSpace : SeqCompactSpace LongLexicographicProduct :=
  inferInstanceAs (SeqCompactSpace (LongLexicographicRay × LongLexicographicClosedRay))

/-- The product is not first countable: it contains `{0} × L*` as a subspace, and `L*` is not
first countable at its final point. -/
theorem not_firstCountableTopology : ¬FirstCountableTopology LongLexicographicProduct := by
  intro h
  have : FirstCountableTopology (LongLexicographicRay × LongLexicographicClosedRay) := h
  exact LongLexicographicClosedRay.not_firstCountableTopology
    (isInducing_prodMkRight (⊥ : LongLexicographicRay)).firstCountableTopology

/-- The product fails the countable chain condition, since it maps continuously onto `L`. -/
theorem not_countableChainCondition :
    ¬∀ S : Set (Set LongLexicographicProduct), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) →
      S.PairwiseDisjoint id → S.Countable :=
  not_countableChainCondition_of_surjective
    (continuous_fst : Continuous (Prod.fst :
      LongLexicographicRay × LongLexicographicClosedRay → LongLexicographicRay))
    Prod.fst_surjective LongLexicographicRay.not_countableChainCondition

/-- The product has `𝔠 · 𝔠 = 𝔠` points. -/
theorem cardinality_continuum : CardinalityContinuum LongLexicographicProduct :=
  ExactCardinalityTransfers.prod LongLexicographicRay.cardinality_continuum
    LongLexicographicClosedRay.cardinality_continuum

end LongLexicographicProduct
end TopologyByExample
