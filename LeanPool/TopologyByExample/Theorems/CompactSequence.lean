/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# A convergent sequence of compact open pieces

The one-point compactification of a countable topological sum of compact spaces
has a neighbourhood basis at infinity obtained by discarding finitely many initial
summands. These neighbourhoods are compact and clopen.
This is the local extension used at each Nyikos successor block.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology
open scoped OnePoint

namespace TopologyByExample.CompactSequence

variable (X : ℕ → Type*) [∀ n, TopologicalSpace (X n)]

/-- The union of the first finitely many summands. -/
def head (m : ℕ) : Set (Σ n, X n) := {x | x.1 < m}

/-- Each finite initial union is compact. -/
theorem isCompact_head [∀ n, CompactSpace (X n)] (m : ℕ) : IsCompact (head X m) := by
  have he : head X m = (Iio m).sigma (fun n ↦ (univ : Set (X n))) := by
    ext x
    simp [head]
  rw [he]
  exact Set.isCompact_sigma (Set.toFinite (Iio m)) (fun _ _ ↦ isCompact_univ)

/-- Finite initial unions of summands are clopen. -/
theorem isClopen_head (m : ℕ) : IsClopen (head X m) := by
  constructor
  · apply isClosed_sigma_iff.2
    intro n
    by_cases hn : n < m <;> simp [head, hn]
  · apply isOpen_sigma_iff.2
    intro n
    by_cases hn : n < m <;> simp [head, hn]

/-- A tail neighbourhood including the new point at infinity. -/
def tail (m : ℕ) : Set (OnePoint (Σ n, X n)) :=
  ((↑) '' head X m)ᶜ

omit [∀ n, TopologicalSpace (X n)] in
/-- Every tail contains infinity. -/
theorem infty_mem_tail (m : ℕ) : (∞ : OnePoint (Σ n, X n)) ∈ tail X m :=
  OnePoint.infty_notMem_image_coe

omit [∀ n, TopologicalSpace (X n)] in
/-- A point of an old summand belongs to the tail exactly when its index is large enough. -/
theorem coe_mem_tail (m : ℕ) (x : Σ n, X n) :
    (x : OnePoint (Σ n, X n)) ∈ tail X m ↔ m ≤ x.1 := by
  simp [tail, head]

/-- Every tail is clopen. -/
theorem isClopen_tail [∀ n, CompactSpace (X n)] (m : ℕ) : IsClopen (tail X m) :=
  ⟨(OnePoint.isOpen_image_coe.2 (isClopen_head X m).isOpen).isClosed_compl,
    OnePoint.isOpen_compl_image_coe.2 ⟨(isClopen_head X m).isClosed, isCompact_head X m⟩⟩

/-- Every tail is compact. -/
theorem isCompact_tail [∀ n, CompactSpace (X n)] (m : ℕ) : IsCompact (tail X m) :=
  (isClopen_tail X m).isClosed.isCompact

/-- Compact subsets of the sum lie in a finite initial union of summands. -/
theorem exists_head_superset {K : Set (Σ n, X n)} (hK : IsCompact K) :
    ∃ m, K ⊆ head X m := by
  obtain ⟨s, t, hs, _, he⟩ := hK.sigma_exists_finite_sigma_eq K
  obtain ⟨m, hm⟩ := hs.bddAbove
  refine ⟨m + 1, ?_⟩
  rintro x hx
  rw [← he] at hx
  exact Nat.lt_succ_of_le (hm hx.1)

/-- The compact-open tails form a countable neighbourhood basis at infinity. -/
theorem hasBasis_nhds_infty [∀ n, CompactSpace (X n)] :
    (𝓝 (∞ : OnePoint (Σ n, X n))).HasBasis (fun _ : ℕ ↦ True) (tail X) := by
  apply OnePoint.hasBasis_nhds_infty.to_hasBasis
  · intro K hK
    obtain ⟨m, hm⟩ := exists_head_superset X hK.2
    refine ⟨m, trivial, ?_⟩
    rw [← OnePoint.compl_image_coe]
    exact compl_subset_compl.2 (image_mono hm)
  · intro m _
    refine ⟨head X m, ⟨(isClopen_head X m).isClosed, isCompact_head X m⟩, ?_⟩
    rw [← OnePoint.compl_image_coe]
    exact Subset.rfl

/-- Compact first-countable summands give a first-countable compactified sequence. -/
theorem firstCountableTopology [∀ n, CompactSpace (X n)]
    [∀ n, FirstCountableTopology (X n)] : FirstCountableTopology (OnePoint (Σ n, X n)) := by
  constructor
  intro z
  induction z using OnePoint.rec with
  | infty => exact (hasBasis_nhds_infty X).isCountablyGenerated
  | coe z =>
    rw [OnePoint.nhds_coe_eq, Sigma.nhds_mk]
    infer_instance

end TopologyByExample.CompactSequence
