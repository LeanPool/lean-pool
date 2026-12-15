/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.LinkedOKRefinement
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Resolving an entire sequence requirement

Each decreasing sequence is either excluded from the eventual ultrafilter or
given an OK refinement immediately. This avoids any regularity assumption on
the continuum or any need to enumerate a requirement repeatedly.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section
open Set Filter
namespace TopologyByExample.LinkedFilters

variable {ι α : Type*}

/-- A sequence is either excluded or supplied with an OK refinement in the filter. -/
def SequenceHandled (ι : Type*) (F : Filter α) (U : ℕ → Set α) : Prop :=
  (∃ n, (U n)ᶜ ∈ F) ∨ ∃ V : ι → Set α, (∀ x, V x ∈ F) ∧
    ∀ E : Finset ι, E.Nonempty → (finiteIntersection V E \ U E.card).Finite

/-- A handled requirement remains handled in every stronger filter. -/
theorem SequenceHandled.mono {F G : Filter α} {U : ℕ → Set α}
    (h : SequenceHandled ι F U) (hGF : G ≤ F) : SequenceHandled ι G U := by
  rcases h with ⟨n, hn⟩ | ⟨V, hV, hVU⟩
  · exact Or.inl ⟨n, hGF hn⟩
  · exact Or.inr ⟨V, fun x ↦ hGF (hV x), hVU⟩

/-- One decreasing sequence can be resolved at the cost of finitely many columns. -/
theorem Independent.handleSequence {A : ι → ι → ℕ → Set α}
    (hmono : ∀ x y, Monotone (A x y))
    (hfinite : ∀ y n (E : Finset ι), E.card = n + 1 → (⋂ x ∈ E, A x y n).Finite)
    {F : Filter α} {K : Set ι} (h : Independent A F K) (hK : K.Nonempty)
    (U : ℕ → Set α) (hU : Antitone U) :
    ∃ G : Filter α, ∃ D : Finset ι, G ≤ F ∧ (D : Set ι) ⊆ K ∧
      Independent A G (K \ D) ∧ SequenceHandled ι G U := by
  classical
  by_cases hall : ∀ n, Independent A (F ⊓ 𝓟 (U n)) K
  · let H := ⨅ n : ℕ, F ⊓ 𝓟 (U n)
    have hd : Directed (· ≥ ·) (fun n ↦ F ⊓ 𝓟 (U n)) := by
      intro n m
      exact ⟨max n m, inf_le_inf_left _ (principal_mono.mpr (hU (le_max_left _ _))),
        inf_le_inf_left _ (principal_mono.mpr (hU (le_max_right _ _)))⟩
    have hH : Independent A H K := Independent.iInf hall hd
    have hHF : H ≤ F := (iInf_le _ 0).trans inf_le_left
    have hUH (n : ℕ) : U n ∈ H := by
      have hle : H ≤ F ⊓ 𝓟 (U n) := iInf_le _ n
      exact hle (mem_inf_of_right (mem_principal_self _))
    obtain ⟨β, hβ⟩ := hK
    refine ⟨adjoinFamily H (okaySets A β U), {β}, (adjoinFamily_le _ _).trans hHF,
      by simpa using hβ, ?_, Or.inr ?_⟩
    · simpa using hH.adjoin_okaySets β hβ U hUH
    · exact ⟨okaySets A β U, mem_adjoinFamily _ _,
        okaySets_finite_error A hmono hfinite β U hU⟩
  · push Not at hall
    obtain ⟨n, hn⟩ := hall
    obtain ⟨G, D, hGF, hDK, hG, hnot⟩ := h.reject (U n) hn
    exact ⟨G, D, hGF, hDK, hG, Or.inl ⟨n, hnot⟩⟩

/-- Handling a constant sequence decides the corresponding set in a free filter. -/
theorem SequenceHandled.constant_decided [Nonempty ι] {F : Filter α}
    (hfree : F ≤ cofinite) (s : Set α) (h : SequenceHandled ι F (fun _ ↦ s)) :
    s ∈ F ∨ sᶜ ∈ F := by
  classical
  rcases h with ⟨_, hn⟩ | ⟨V, hV, hVU⟩
  · exact Or.inr hn
  · let x := Classical.arbitrary ι
    have he : (V x \ s).Finite := by
      simpa [finiteIntersection] using hVU {x} (Finset.singleton_nonempty x)
    apply Or.inl
    apply mem_of_superset (inter_mem (hV x) (hfree he.compl_mem_cofinite))
    intro z hz
    by_contra hzs
    exact hz.2 ⟨hz.1, hzs⟩

/-- Replacing a sequence by its finite initial intersections makes it decreasing. -/
def decreasingSequence (U : ℕ → Set α) (n : ℕ) : Set α := ⋂ k ≤ n, U k

/-- Initial finite intersections decrease with their index. -/
theorem decreasingSequence_antitone (U : ℕ → Set α) : Antitone (decreasingSequence U) := by
  intro n m hnm z hz
  exact mem_iInter₂.mpr fun k hk ↦ mem_iInter₂.mp hz k (hk.trans hnm)

/-- The normalized sequence refines each of its original terms. -/
theorem decreasingSequence_subset (U : ℕ → Set α) (n : ℕ) :
    decreasingSequence U n ⊆ U n := fun _ hz ↦ mem_iInter₂.mp hz n le_rfl

/-- Normalization preserves membership in any filter. -/
theorem decreasingSequence_mem {F : Filter α} {U : ℕ → Set α}
    (hU : ∀ n, U n ∈ F) (n : ℕ) : decreasingSequence U n ∈ F := by
  exact (biInter_mem (finite_Iic n)).mpr fun k _ ↦ hU k

end TopologyByExample.LinkedFilters
