/-
Copyright (c) 2026 David R. MacIver, Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver, Lucas Wiman
-/
module

public import LeanPool.TopologyByExample.Operators.SmythPowerdomain.Basic
public import Mathlib.Topology.Instances.RatLemmas
public import Mathlib.Topology.Baire.Lemmas

/-!
# The Smyth hyperspace of the rationals is not core-compact, locally compact or Baire

Let `P = SmythPowerdomain ℚ` (the nonempty compact subsets of `ℚ`) with the upper Vietoris topology.

* `SmythRat.not_coreCompactSpace_of_forall_cover` and
  `SmythRat.not_locallyCompactSpace_of_forall_cover`: if every open neighbourhood `W` of some
  point admits an open cover of the whole space with no finite subfamily covering `W`, the space
  is neither core-compact nor locally compact.
* `SmythRat.exists_cover_no_finite_subcover`: the point `{0}` of `P` has this property. Given
  `W ⊇ □V`, choose a closed ball `C ⊆ V` (not compact, as compact subsets of `ℚ` have empty
  interior) and an open cover `(Oᵢ)` of `C` with no finite subcover; the boxes
  `□(⋃_{i ∈ s} Oᵢ ∪ Cᶜ)`, `s` finite, cover `P` and no finitely many of them cover `□V`.
* `SmythRat.not_coreCompactSpace`, `SmythRat.not_locallyCompactSpace`.
* `SmythRat.not_baireSpace`: the boxes `□(ℚ ∖ {r})`, `r ∈ ℚ`, are countably many dense open sets
  with empty intersection.

The argument was proposed by an AI model (OpenAI's Codex, GPT-6.2 Astra) asked for help on this
problem, and checked by the agents and by Lean; the form of the cover through a non-compact closed
ball (in place of a sequence of rationals converging to an irrational) is the agents' own. Not
claimed as new; not checked by a human.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

open Set Topology

namespace TopologyByExample.SmythPowerdomain

section General

variable {X : Type*} [TopologicalSpace X]

/-- If every open neighbourhood `W` of `x` admits an open cover of the whole space with no finite
subfamily covering `W`, the space is not core-compact. -/
theorem not_coreCompactSpace_of_forall_cover (x : X)
    (h : ∀ W : Set X, IsOpen W → x ∈ W → ∃ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) ∧
      univ ⊆ ⋃₀ 𝒰 ∧ ∀ ℱ ⊆ 𝒰, ℱ.Finite → ¬ W ⊆ ⋃₀ ℱ) :
    ¬ CoreCompactSpace X := by
  intro hc
  obtain ⟨V, hV, hxV, -, hwb⟩ := hc.exists_wayBelowOpen univ isOpen_univ x trivial
  obtain ⟨𝒰, h𝒰o, h𝒰, hno⟩ := h V hV hxV
  obtain ⟨ℱ, hℱ, hfin, hVℱ⟩ := hwb 𝒰 h𝒰o h𝒰
  exact hno ℱ hℱ hfin hVℱ

/-- If every open neighbourhood `W` of `x` admits an open cover of the whole space with no finite
subfamily covering `W`, the space is not locally compact. -/
theorem not_locallyCompactSpace_of_forall_cover (x : X)
    (h : ∀ W : Set X, IsOpen W → x ∈ W → ∃ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) ∧
      univ ⊆ ⋃₀ 𝒰 ∧ ∀ ℱ ⊆ 𝒰, ℱ.Finite → ¬ W ⊆ ⋃₀ ℱ) :
    ¬ LocallyCompactSpace X := by
  intro hl
  obtain ⟨s, hs, -, hsc⟩ := hl.local_compact_nhds x univ Filter.univ_mem
  obtain ⟨𝒰, h𝒰o, h𝒰, hno⟩ := h (interior s) isOpen_interior (mem_interior_iff_mem_nhds.2 hs)
  obtain ⟨ℱ, hℱ, hfin, hsℱ⟩ := hsc.elim_finite_subcover_image (c := id) h𝒰o
    (by simpa [← sUnion_eq_biUnion] using (subset_univ s).trans h𝒰)
  exact hno ℱ hℱ hfin (interior_subset.trans (by simpa [← sUnion_eq_biUnion] using hsℱ))

end General

/-- The point `{q}` of the Smyth hyperspace of `ℚ`. -/
def singletonPt (q : ℚ) : SmythPowerdomain ℚ :=
  ⟨{q}, singleton_nonempty q, isCompact_singleton, isSaturated_of_t1Space _⟩

instance : Nonempty (SmythPowerdomain ℚ) := ⟨singletonPt 0⟩

/-- Every open neighbourhood `W` of `{0}` in the Smyth hyperspace of `ℚ` admits an open cover of
the whole space with no finite subfamily covering `W`. -/
theorem exists_cover_no_finite_subcover (W : Set (SmythPowerdomain ℚ)) (hW : IsOpen W)
    (h0 : singletonPt 0 ∈ W) : ∃ 𝒰 : Set (Set (SmythPowerdomain ℚ)), (∀ U ∈ 𝒰, IsOpen U) ∧
      univ ⊆ ⋃₀ 𝒰 ∧ ∀ ℱ ⊆ 𝒰, ℱ.Finite → ¬ W ⊆ ⋃₀ ℱ := by
  obtain ⟨V, hV, h0V, hVW⟩ := exists_box_subset hW h0
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 hV 0 (h0V rfl)
  set C : Set ℚ := Metric.closedBall 0 (ε / 2) with hC
  have hCV : C ⊆ V := (Metric.closedBall_subset_ball (by linarith)).trans hεV
  have hCc : ¬ IsCompact C := by
    intro hc
    have h := Rat.interior_compact_eq_empty hc
    have : (0 : ℚ) ∈ interior C :=
      Metric.ball_subset_interior_closedBall (Metric.mem_ball_self (by linarith))
    simp [h] at this
  obtain ⟨ι, O, hOo, hCO, hno⟩ : ∃ (ι : Type) (O : ι → Set ℚ), (∀ i, IsOpen (O i)) ∧
      C ⊆ ⋃ i, O i ∧ ∀ t : Finset ι, ¬ C ⊆ ⋃ i ∈ t, O i := by
    by_contra! H
    exact hCc (isCompact_of_finite_subcover fun O hO hCO ↦ H _ O hO hCO)
  let f : Finset ι → Set (SmythPowerdomain ℚ) := fun s ↦ box ((⋃ i ∈ s, O i) ∪ Cᶜ)
  refine ⟨f '' univ, ?_, ?_, ?_⟩
  · rintro _ ⟨s, -, rfl⟩
    exact isOpen_box ((isOpen_biUnion fun i _ ↦ hOo i).union
      Metric.isClosed_closedBall.isOpen_compl)
  · intro K _
    have hKC : IsCompact (K.val ∩ C) := K.isCompact.inter_right Metric.isClosed_closedBall
    obtain ⟨t, ht⟩ := hKC.elim_finite_subcover O hOo (inter_subset_right.trans hCO)
    refine ⟨f t, ⟨t, mem_univ _, rfl⟩, fun y hy ↦ ?_⟩
    by_cases hyC : y ∈ C
    · exact Or.inl (ht ⟨hy, hyC⟩)
    · exact Or.inr hyC
  · intro ℱ hℱ hfin hWℱ
    obtain ⟨S, -, hS, hWS⟩ := (exists_subset_image_finite_and (p := fun t ↦ W ⊆ ⋃₀ t)).1
      ⟨ℱ, hℱ, hfin, hWℱ⟩
    classical
    refine hno (hS.toFinset.sup id) fun c hc ↦ ?_
    have hmem : singletonPt c ∈ W := hVW (singleton_subset_iff.2 (hCV hc))
    obtain ⟨_, ⟨s, hsS, rfl⟩, hcs⟩ := hWS hmem
    rcases hcs rfl with hcO | hcC
    · obtain ⟨i, hi, hci⟩ := mem_iUnion₂.1 hcO
      refine mem_iUnion₂.2 ⟨i, ?_, hci⟩
      exact Finset.le_sup (f := id) (hS.mem_toFinset.2 hsS) hi
    · exact absurd hc hcC

/-- The Smyth hyperspace of `ℚ` is not core-compact. -/
theorem not_coreCompactSpace : ¬ TopologyByExample.CoreCompactSpace (SmythPowerdomain ℚ) :=
  not_coreCompactSpace_of_forall_cover (singletonPt 0) exists_cover_no_finite_subcover

/-- The Smyth hyperspace of `ℚ` is not locally compact. -/
theorem not_locallyCompactSpace : ¬ LocallyCompactSpace (SmythPowerdomain ℚ) :=
  not_locallyCompactSpace_of_forall_cover (singletonPt 0) exists_cover_no_finite_subcover

/-- For `r ∈ ℚ`, the box `□(ℚ ∖ {r})` is dense in the Smyth hyperspace of `ℚ`. -/
theorem dense_box_compl_singleton (r : ℚ) : Dense (box ({r}ᶜ : Set ℚ)) := by
  refine dense_iff_inter_open.2 fun U hU ⟨K, hK⟩ ↦ ?_
  obtain ⟨V, hV, hKV, hVU⟩ := exists_box_subset hU hK
  obtain ⟨v, hv⟩ := K.nonempty
  obtain ⟨s, hsV, hsr⟩ :=
    (dense_compl_singleton r).inter_open_nonempty V hV ⟨v, hKV hv⟩
  exact ⟨singletonPt s, hVU (singleton_subset_iff.2 hsV), singleton_subset_iff.2 hsr⟩

/-- The Smyth hyperspace of `ℚ` is not a Baire space. -/
theorem not_baireSpace : ¬ BaireSpace (SmythPowerdomain ℚ) := by
  intro _
  have hd : Dense (⋂ r : ℚ, box ({r}ᶜ : Set ℚ)) :=
    dense_iInter_of_isOpen (fun r ↦ isOpen_box isClosed_singleton.isOpen_compl)
      dense_box_compl_singleton
  obtain ⟨K, hK⟩ := hd.nonempty
  obtain ⟨r, hr⟩ := K.nonempty
  exact hK _ ⟨r, rfl⟩ hr rfl

end TopologyByExample.SmythPowerdomain
