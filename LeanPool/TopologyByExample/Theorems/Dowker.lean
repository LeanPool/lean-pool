/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.Separation.GDelta
public import LeanPool.TopologyByExample.Theorems.Paracompactness

/-!
# Perfectly normal spaces are countably paracompact

We prove the converse of
`TopologyByExample.CountablyParacompactSpace.exists_open_iInter_closure_eq_empty` (Ishikawa's
characterisation): a space in which every decreasing sequence of closed sets with empty
intersection can be enlarged to a sequence of open sets whose closures have empty intersection is
countably paracompact. From it we deduce Dowker's theorem that a perfectly normal space is
countably paracompact. Perfect normality here is Mathlib's `PerfectlyNormalSpace` (normal, with
every closed set a `Gδ`); no separation axiom is assumed.

## Main statements

* `TopologyByExample.countablyParacompactSpace_of_exists_open_iInter_closure_eq_empty` and
  `TopologyByExample.countablyParacompactSpace_iff_exists_open_iInter_closure_eq_empty`: Ishikawa's
  characterisation of countable paracompactness.
* `TopologyByExample.countablyParacompactSpace_of_perfectlyNormalSpace`: a perfectly normal space
  is countably paracompact.

## Tags

countably paracompact, perfectly normal, Dowker, Ishikawa

This file was written by Claude (Anthropic's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology

namespace TopologyByExample

variable {X : Type*} [TopologicalSpace X]

/-- **Ishikawa's criterion.** If every decreasing sequence of closed sets with empty intersection
is contained, term by term, in a sequence of open sets whose closures have empty intersection,
then the space is countably paracompact. -/
theorem countablyParacompactSpace_of_exists_open_iInter_closure_eq_empty
    (h : ∀ F : ℕ → Set X, (∀ n, IsClosed (F n)) → Antitone F → ⋂ n, F n = ∅ →
      ∃ G : ℕ → Set X, (∀ n, IsOpen (G n)) ∧ (∀ n, F n ⊆ G n) ∧ ⋂ n, closure (G n) = ∅) :
    CountablyParacompactSpace X := by
  refine ⟨fun U hUc hUo hU ↦ ?_⟩
  rcases U.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, by simp, by simpa using hU, locallyFinite_of_finite _, by simp⟩
  obtain ⟨u, rfl⟩ := hUc.exists_eq_range hne
  have huo : ∀ n, IsOpen (u n) := fun n ↦ hUo _ (mem_range_self n)
  have hcov : ∀ x, ∃ n, x ∈ u n := fun x ↦ by
    simpa using (show x ∈ ⋃₀ range u from hU ▸ mem_univ x)
  -- the complements of the finite unions of the cover
  set F : ℕ → Set X := fun n ↦ (⋃ i ≤ n, u i)ᶜ
  have hFc : ∀ n, IsClosed (F n) := fun n ↦
    (isOpen_iUnion fun i ↦ isOpen_iUnion fun _ ↦ huo i).isClosed_compl
  have hFa : Antitone F := fun m n hmn ↦
    compl_subset_compl.2 (iUnion₂_mono' fun i hi ↦ ⟨i, hi.trans hmn, subset_rfl⟩)
  have hFe : ⋂ n, F n = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx ↦ ?_
    obtain ⟨n, hn⟩ := hcov x
    exact mem_iInter.1 hx n (mem_iUnion₂.2 ⟨n, le_rfl, hn⟩)
  obtain ⟨G, hGo, hFG, hG⟩ := h F hFc hFa hFe
  -- the refinement: `u 0`, and `u (n + 1)` cut down to the open sets `G i`, `i ≤ n`
  set W : ℕ → Set X := fun n ↦ Nat.casesOn n (u 0) fun k ↦ u (k + 1) ∩ ⋂ i ≤ k, G i
  have hWo : ∀ n, IsOpen (W n) := by
    rintro (_ | k)
    · exact huo 0
    · exact (huo _).inter ((finite_le_nat k).isOpen_biInter fun i _ ↦ hGo i)
  have hWu : ∀ n, W n ⊆ u n := by
    rintro (_ | k)
    · exact subset_rfl
    · exact inter_subset_left
  have hWf : LocallyFinite W := by
    intro x
    obtain ⟨m, hm⟩ : ∃ m, x ∉ closure (G m) := by
      by_contra! hx
      exact (eq_empty_iff_forall_notMem.1 hG) x (mem_iInter.2 hx)
    refine ⟨(closure (G m))ᶜ, isClosed_closure.isOpen_compl.mem_nhds hm,
      (finite_le_nat m).subset fun n hn ↦ ?_⟩
    rw [mem_ofPred_eq]
    by_contra! hmn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := Nat.exists_eq_add_one.2 (by omega)
    obtain ⟨y, hyW, hy⟩ := hn
    have hyG : y ∈ ⋂ i ≤ k, G i := hyW.2
    exact hy (subset_closure (mem_iInter₂.1 hyG m (by omega)))
  refine ⟨range W, forall_mem_range.2 hWo, ?_, hWf.on_range, forall_mem_range.2 fun n ↦
    ⟨u n, mem_range_self n, hWu n⟩⟩
  refine eq_univ_of_forall fun x ↦ mem_sUnion.2 ?_
  classical
  obtain ⟨n, hxn, hmin⟩ : ∃ n, x ∈ u n ∧ ∀ j < n, x ∉ u j :=
    ⟨Nat.find (hcov x), Nat.find_spec (hcov x), fun j hj ↦ Nat.find_min (hcov x) hj⟩
  rcases n with _ | k
  · exact ⟨W 0, mem_range_self 0, hxn⟩
  · refine ⟨W (k + 1), mem_range_self (k + 1), ?_⟩
    refine ⟨hxn, mem_iInter₂.2 fun i hi ↦ hFG i ?_⟩
    refine hFa hi (mem_compl fun hx ↦ ?_)
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx
    exact hmin j (by omega) hxj

/-- **Ishikawa's characterisation.** A space is countably paracompact if and only if every
decreasing sequence of closed sets with empty intersection is contained, term by term, in a
sequence of open sets whose closures have empty intersection. -/
theorem countablyParacompactSpace_iff_exists_open_iInter_closure_eq_empty :
    CountablyParacompactSpace X ↔
      ∀ F : ℕ → Set X, (∀ n, IsClosed (F n)) → Antitone F → ⋂ n, F n = ∅ →
        ∃ G : ℕ → Set X, (∀ n, IsOpen (G n)) ∧ (∀ n, F n ⊆ G n) ∧ ⋂ n, closure (G n) = ∅ := by
  refine ⟨fun _ F hFc hFa hF ↦ ?_, countablyParacompactSpace_of_exists_open_iInter_closure_eq_empty⟩
  obtain ⟨G, hGo, hFG, -, hG⟩ :=
    CountablyParacompactSpace.exists_open_iInter_closure_eq_empty hFc hFa hF
  exact ⟨G, hGo, hFG, hG⟩

/-- **Dowker's theorem.** A perfectly normal space is countably paracompact. Write each closed set
`F n` of a decreasing sequence with empty intersection as `⋂ k, W n k` with `W n k` open; the open
sets `H n = ⋂_{m ≤ n} W (unpair m)` contain `F n` and have empty intersection, and normality
shrinks them to open sets `G n ⊇ F n` with `closure (G n) ⊆ H n`. -/
instance (priority := 100) countablyParacompactSpace_of_perfectlyNormalSpace
    [PerfectlyNormalSpace X] : CountablyParacompactSpace X := by
  refine countablyParacompactSpace_of_exists_open_iInter_closure_eq_empty
    fun F hFc hFa hF ↦ ?_
  choose W hWo hFW using fun n ↦ (hFc n).isGδ.eq_iInter_nat
  set H : ℕ → Set X := fun n ↦ ⋂ m ≤ n, W (Nat.unpair m).1 (Nat.unpair m).2
  have hHo : ∀ n, IsOpen (H n) := fun n ↦
    (finite_le_nat n).isOpen_biInter fun m _ ↦ hWo _ _
  have hFH : ∀ n, F n ⊆ H n := fun n ↦ subset_iInter₂ fun m hm ↦
    (hFa ((Nat.unpair_left_le m).trans hm)).trans ((hFW _).subset.trans (iInter_subset _ _))
  have hHe : ⋂ n, H n = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx ↦ ?_
    refine (eq_empty_iff_forall_notMem.1 hF) x (mem_iInter.2 fun i ↦ ?_)
    rw [hFW i]
    refine mem_iInter.2 fun k ↦ ?_
    have := mem_iInter₂.1 (mem_iInter.1 hx (Nat.pair i k)) (Nat.pair i k) le_rfl
    rwa [Nat.unpair_pair] at this
  choose G hGo hFG hGH using fun n ↦ normal_exists_closure_subset (hFc n) (hHo n) (hFH n)
  exact ⟨G, hGo, hFG, subset_empty_iff.1 (hHe ▸ iInter_mono hGH)⟩

end TopologyByExample
