/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.UniformCone
public import LeanPool.TopologyByExample.Theorems.UniformConeMetacompact
public import LeanPool.TopologyByExample.Theorems.CompactParacompactTransfers
public import LeanPool.TopologyByExample.Theorems.CompactCountablyCompact
public import LeanPool.TopologyByExample.Theorems.Compactness
public import LeanPool.TopologyByExample.Operators.ProductTransfers

/-!
# Countability and compactness transfers for the uniform-height cone and products

This file establishes the exact transfer theorems for the uniform-height cone
`TopologyByExample.UniformCone` on the countability and compactness properties
(first countability, second-countability reflection, separability, Lindelöfness,
σ-compactness, countable compactness, sequential compactness, and weak local
compactness), together with continuous-projection reflection of countable
compactness for binary products.

This file was written by Gemini (Google's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace

namespace TopologyByExample

namespace UniformCone

variable {X : Type*} [TopologicalSpace X]

/-- The uniform-height cone is first countable if and only if its base is first countable. -/
theorem firstCountableTopology_iff :
    FirstCountableTopology (UniformCone X) ↔ FirstCountableTopology X := by
  constructor
  · intro _
    exact isEmbedding_base.firstCountableTopology
  · intro _
    refine ⟨fun z ↦ ?_⟩
    cases z with
    | none =>
      have hbasis : (𝓝 (apex : UniformCone X)).HasBasis (fun _ : ℕ ↦ True)
          (fun n : ℕ ↦ {w : UniformCone X | height w < 1 / (n + 1 : ℝ)}) := by
        refine ⟨fun U ↦ ⟨fun hU ↦ ?_, fun ⟨n, _, hn⟩ ↦ ?_⟩⟩
        · obtain ⟨ε, hε, hstrip⟩ := exists_strip_subset hU
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
          exact ⟨n, trivial, fun w hw ↦ hstrip (lt_trans hw hn)⟩
        · exact mem_of_superset (strip_mem_nhds (by positivity)) hn
      exact hbasis.isCountablyGenerated
    | some p =>
      change (𝓝 (of p)).IsCountablyGenerated
      rw [← isOpenEmbedding_of.map_nhds_eq p]
      infer_instance

/-- Second countability of the uniform-height cone passes to its base. -/
theorem secondCountableTopology_of_uniformCone [SecondCountableTopology (UniformCone X)] :
    SecondCountableTopology X :=
  isEmbedding_base.secondCountableTopology

/-- The uniform-height cone is separable if and only if its base is separable. -/
theorem separableSpace_iff :
    SeparableSpace (UniformCone X) ↔ SeparableSpace X := by
  constructor
  · intro _
    obtain ⟨D, hDc, hDd⟩ := exists_countable_dense (UniformCone X)
    have hcyl : SeparableSpace (X × ConeHeight) := by
      refine ⟨⟨of ⁻¹' D, hDc.preimage of_injective, ?_⟩⟩
      rw [dense_iff_inter_open]
      intro U hUo hUne
      obtain ⟨z, hzU, hzD⟩ := hDd.inter_open_nonempty (of '' U) (isOpen_image_of hUo)
        (hUne.image of)
      obtain ⟨p, hpU, rfl⟩ := hzU
      exact ⟨p, hpU, hzD⟩
    let : Nonempty ConeHeight := ⟨⟨1, zero_lt_one, le_rfl⟩⟩
    exact separableSpace_of_prod_left (Y := ConeHeight)
  · intro _
    obtain ⟨D, hDc, hDd⟩ := exists_countable_dense (X × ConeHeight)
    refine ⟨⟨insert apex (of '' D), (hDc.image of).insert apex, ?_⟩⟩
    rw [dense_iff_inter_open]
    intro U hUo hUne
    by_cases ha : apex ∈ U
    · exact ⟨apex, ha, mem_insert apex _⟩
    · obtain ⟨z, hzU⟩ := hUne
      cases z with
      | none => exact False.elim (ha hzU)
      | some p =>
        obtain ⟨q, hqU, hqD⟩ := hDd.inter_open_nonempty (of ⁻¹' U)
          ((isOpen_iff U).mp hUo).1 ⟨p, hzU⟩
        exact ⟨of q, hqU, mem_insert_of_mem apex (mem_image_of_mem of hqD)⟩

/-- The uniform-height cone is Lindelöf if and only if its base is Lindelöf. -/
theorem lindelofSpace_iff :
    LindelofSpace (UniformCone X) ↔ LindelofSpace X := by
  constructor
  · intro _
    rw [← isLindelof_univ_iff, isClosedEmbedding_base.isInducing.isLindelof_iff, image_univ]
    exact isClosedEmbedding_base.isClosed_range.isLindelof
  · intro _
    refine ⟨isLindelof_of_countable_subcover fun {ι} U hUo hU ↦ ?_⟩
    obtain ⟨i₀, hi₀⟩ := mem_iUnion.1 (hU (mem_univ (apex : UniformCone X)))
    obtain ⟨ε, hε, hstrip⟩ := exists_strip_subset ((hUo i₀).mem_nhds hi₀)
    have hIcc : CompactSpace (Icc ε 1) := isCompact_iff_compactSpace.mp isCompact_Icc
    have hSlind : IsLindelof {z : UniformCone X | ε ≤ height z} := by
      rw [← range_slabMap ε hε]
      exact isLindelof_range (isEmbedding_slabMap ε hε).continuous
    obtain ⟨t, htc, ht⟩ := hSlind.elim_countable_subcover U hUo fun z _ ↦ hU (mem_univ z)
    refine ⟨insert i₀ t, htc.insert i₀, fun z _ ↦ ?_⟩
    by_cases hz : height z < ε
    · exact mem_iUnion₂.2 ⟨i₀, mem_insert i₀ t, hstrip hz⟩
    · obtain ⟨i, hit, hzi⟩ := mem_iUnion₂.1 (ht (not_lt.mp hz))
      exact mem_iUnion₂.2 ⟨i, mem_insert_of_mem i₀ hit, hzi⟩

/-- The uniform-height cone is σ-compact if and only if its base is σ-compact. -/
theorem sigmaCompactSpace_iff :
    SigmaCompactSpace (UniformCone X) ↔ SigmaCompactSpace X := by
  constructor
  · intro _
    exact isClosedEmbedding_base.sigmaCompactSpace
  · intro _
    let δ (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
    have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
    refine ⟨⟨fun n ↦ insert apex
        (slabMap (X := X) (δ n) (hδ n) '' (compactCovering X n ×ˢ univ)),
      fun n ↦ ?_, ?_⟩⟩
    · have hIcc : IsCompact (univ : Set (Icc (δ n) 1)) :=
        isCompact_univ_iff.2 (isCompact_iff_compactSpace.mp isCompact_Icc)
      exact ((isCompact_compactCovering X n).prod hIcc).image
        (isEmbedding_slabMap (X := X) (δ n) (hδ n)).continuous |>.insert apex
    · refine eq_univ_of_forall fun z ↦ ?_
      cases z with
      | none => exact mem_iUnion.2 ⟨0, mem_insert apex _⟩
      | some p =>
        obtain ⟨m, hm⟩ := mem_iUnion.1 (iUnion_compactCovering X ▸ mem_univ p.1)
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt p.2.property.1
        let n := max m k
        refine mem_iUnion.2 ⟨n, mem_insert_of_mem apex ?_⟩
        have hdn : δ n ≤ p.2.val := by
          have hle : δ n ≤ δ k :=
            one_div_le_one_div_of_le (by positivity)
              (by exact_mod_cast Nat.add_le_add_right (le_max_right m k) 1)
          exact hle.trans hk.le
        refine ⟨(p.1, ⟨p.2.val, hdn, p.2.property.2⟩),
          ⟨compactCovering_subset X (le_max_left m k) hm, mem_univ _⟩, rfl⟩

/-- The uniform-height cone is countably compact if and only if its base is countably compact. -/
theorem countablyCompactSpace_iff :
    CountablyCompactSpace (UniformCone X) ↔ CountablyCompactSpace X := by
  constructor
  · intro _
    exact isClosedEmbedding_base.countablyCompactSpace
  · intro _
    rw [← isCountablyCompact_univ_iff, isCountablyCompact_iff_countable_open_cover]
    intro U hUo hU
    obtain ⟨n₀, hn₀⟩ := mem_iUnion.1 (hU (mem_univ (apex : UniformCone X)))
    obtain ⟨ε, hε, hstrip⟩ := exists_strip_subset ((hUo n₀).mem_nhds hn₀)
    have hIcc : CompactSpace (Icc ε 1) := isCompact_iff_compactSpace.mp isCompact_Icc
    have hprod : CountablyCompactSpace (X × Icc ε 1) :=
      countablyCompactSpace_prod_of_compact_right
    have hScc : IsCountablyCompact {z : UniformCone X | ε ≤ height z} := by
      rw [← range_slabMap ε hε, ← image_univ]
      exact CountablyCompactSpace.isCountablyCompact_univ.image
        (isEmbedding_slabMap ε hε).continuous
    obtain ⟨t, ht⟩ := (isCountablyCompact_iff_countable_open_cover.1 hScc) U hUo
      fun z _ ↦ hU (mem_univ z)
    refine ⟨insert n₀ t, fun z _ ↦ ?_⟩
    by_cases hz : height z < ε
    · exact mem_iUnion₂.2 ⟨n₀, Finset.mem_insert_self _ _, hstrip hz⟩
    · obtain ⟨n, hnt, hzn⟩ := mem_iUnion₂.1 (ht (not_lt.mp hz))
      exact mem_iUnion₂.2 ⟨n, Finset.mem_insert_of_mem hnt, hzn⟩

/-- The uniform-height cone is sequentially compact if and only if its base is sequentially
compact. -/
theorem seqCompactSpace_iff :
    SeqCompactSpace (UniformCone X) ↔ SeqCompactSpace X := by
  constructor
  · intro _
    exact isClosedEmbedding_base.seqCompactSpace
  · intro _
    refine ⟨fun z _ ↦ ?_⟩
    have hmem : ∀ n, height (z n) ∈ Icc (0 : ℝ) 1 := fun n ↦ by
      cases hzn : z n with
      | none => exact ⟨le_rfl, zero_le_one⟩
      | some p => exact ⟨p.2.property.1.le, p.2.property.2⟩
    obtain ⟨t, ht, φ, hφ, hlim⟩ := isCompact_Icc.isSeqCompact hmem
    by_cases ht0 : t = 0
    · subst ht0
      refine ⟨apex, mem_univ _, φ, hφ, ?_⟩
      rw [tendsto_nhds]
      intro U hUo ha
      obtain ⟨ε, hε, hstrip⟩ := exists_strip_subset (hUo.mem_nhds ha)
      exact ((tendsto_order.1 hlim).2 ε hε).mono fun k hk ↦ hstrip hk
    · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have hev : ∀ᶠ k in atTop, 0 < height (z (φ k)) :=
        (tendsto_order.1 hlim).1 0 htpos
      obtain ⟨N, hN⟩ := eventually_atTop.1 hev
      have hsome : ∀ k, ∃ p : X × ConeHeight, z (φ (k + N)) = of p := fun k ↦ by
        have hk := hN (k + N) (Nat.le_add_left N k)
        cases hz : z (φ (k + N)) with
        | none => rw [hz] at hk; exact False.elim (lt_irrefl (0 : ℝ) hk)
        | some p => exact ⟨p, rfl⟩
      choose p hp using hsome
      obtain ⟨x₀, -, ψ, hψ, hxlim⟩ :=
        isSeqCompact_univ (X := X) (x := fun k ↦ (p k).1) (fun _ ↦ mem_univ _)
      let t' : ConeHeight := ⟨t, htpos, ht.2⟩
      have hsl : Tendsto (fun j ↦ (p (ψ j)).2) atTop (𝓝 t') := by
        rw [tendsto_subtype_rng]
        have hshift : Tendsto (fun j ↦ height (z (φ (ψ j + N)))) atTop (𝓝 t) :=
          hlim.comp ((tendsto_add_atTop_nat N).comp hψ.tendsto_atTop)
        exact hshift.congr fun j ↦ by rw [hp (ψ j), height_of]
      refine ⟨of (x₀, t'), mem_univ _, fun j ↦ φ (ψ j + N),
        hφ.comp (fun a b hab ↦ Nat.add_lt_add_right (hψ hab) N), ?_⟩
      have hcomb : Tendsto (fun j ↦ of (p (ψ j))) atTop (𝓝 (of (x₀, t'))) :=
        (continuous_of.tendsto (x₀, t')).comp (hxlim.prodMk_nhds hsl)
      exact hcomb.congr fun j ↦ (hp (ψ j)).symm

/-- The uniform-height cone is weakly locally compact if and only if its base is compact. -/
theorem weaklyLocallyCompactSpace_iff :
    WeaklyLocallyCompactSpace (UniformCone X) ↔ CompactSpace X := by
  constructor
  · intro _
    obtain ⟨K, hK, hKnhds⟩ := exists_compact_mem_nhds (apex : UniformCone X)
    obtain ⟨ε, hε, hstrip⟩ := exists_strip_subset hKnhds
    let c : ℝ := min (ε / 2) 1
    have hcpos : 0 < c := lt_min (half_pos hε) zero_lt_one
    have hcle : c ≤ 1 := min_le_right _ _
    have hclt : c < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    let c' : ConeHeight := ⟨c, hcpos, hcle⟩
    let slice : X → UniformCone X := fun x ↦ of (x, c')
    have hemb : IsEmbedding slice :=
      isOpenEmbedding_of.isEmbedding.comp (isEmbedding_prodMkLeft c')
    have hrange : range slice = height ⁻¹' {c} := by
      ext z
      constructor
      · rintro ⟨x, rfl⟩; rfl
      · intro hz
        cases z with
        | none => exact False.elim (ne_of_lt hcpos hz)
        | some p =>
          refine ⟨p.1, ?_⟩
          have hpeq : p.2 = c' := Subtype.ext hz
          cases p with
          | mk x t =>
            dsimp only at hpeq
            subst hpeq
            rfl
    have hclosed : IsClosed (range slice) := by
      rw [hrange]
      exact isClosed_singleton.preimage continuous_height
    have hsub : range slice ⊆ K := by
      rintro _ ⟨x, rfl⟩
      exact hstrip hclt
    have hcomp : IsCompact (range slice) := hK.of_isClosed_subset hclosed hsub
    rw [← isCompact_univ_iff, hemb.isInducing.isCompact_iff, image_univ]
    exact hcomp
  · intro hX
    have : CompactSpace (UniformCone X) := compactSpace_iff.mpr hX
    infer_instance

end UniformCone

/-! ### Countable compactness of product factors -/

section ProductCountablyCompact

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- If `X × Y` is countably compact and `Y` is nonempty, then `X` is countably compact. -/
theorem countablyCompactSpace_of_prod_left [Nonempty Y] [CountablyCompactSpace (X × Y)] :
    CountablyCompactSpace X := by
  rw [← isCountablyCompact_univ_iff,
    ← image_univ_of_surjective (Prod.fst_surjective (α := X) (β := Y))]
  exact CountablyCompactSpace.isCountablyCompact_univ.image continuous_fst

/-- If `X × Y` is countably compact and `X` is nonempty, then `Y` is countably compact. -/
theorem countablyCompactSpace_of_prod_right [Nonempty X] [CountablyCompactSpace (X × Y)] :
    CountablyCompactSpace Y := by
  rw [← isCountablyCompact_univ_iff,
    ← image_univ_of_surjective (Prod.snd_surjective (α := X) (β := Y))]
  exact CountablyCompactSpace.isCountablyCompact_univ.image continuous_snd

end ProductCountablyCompact

end TopologyByExample
