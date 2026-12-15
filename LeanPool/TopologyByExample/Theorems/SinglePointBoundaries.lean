/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.DendriteArcAttachments
public import LeanPool.TopologyByExample.Theorems.SplitInverseSequences

/-!
# Open branches with a single boundary point

An open set whose closure adds at most one excluded point becomes clopen
after that point is removed. Such sets persist under actual arc attachments:
the new interval belongs to the branch exactly when its attachment point does.
This gives a way to distinguish the branches retained in an inverse limit.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology TopologicalSpace

namespace TopologyByExample.DendriteTheory

variable {X : Type*} [TopologicalSpace X]

/-- An open branch whose closure adds at most one excluded point. -/
structure PointBoundary (U : Set X) (c : X) : Prop where
  /-- The branch is open. -/
  isOpen : IsOpen U
  /-- The specified point does not belong to the branch. -/
  not_mem : c ∉ U
  /-- There are no other boundary points. -/
  closure_subset : closure U ⊆ insert c U

/-- A branch with a single boundary point is clopen in the punctured space. -/
theorem PointBoundary.isClopen_puncture {U : Set X} {c : X} (h : PointBoundary U c) :
    IsClopen ((Subtype.val : ({c}ᶜ : Set X) → X) ⁻¹' U) := by
  refine ⟨?_, h.isOpen.preimage continuous_subtype_val⟩
  apply isClosed_of_closure_subset
  intro x hx
  have hc : x.val ∈ closure U :=
    (closure_minimal (preimage_mono subset_closure)
      (isClosed_closure.preimage continuous_subtype_val)) hx
  rcases h.closure_subset hc with he | hm
  · exact False.elim (x.property (mem_singleton_iff.mpr he))
  · exact hm

/-- In a second-countable locally connected space, a puncture has countably many components. -/
theorem countable_puncture_components [T1Space X] [SecondCountableTopology X]
    [LocallyConnectedSpace X] (c : X) : Countable (ConnectedComponents ({c}ᶜ : Set X)) := by
  let : LocallyConnectedSpace ({c}ᶜ : Set X) :=
    isClosed_singleton.isOpen_compl.locallyConnectedSpace
  let : SeparableSpace (ConnectedComponents ({c}ᶜ : Set X)) :=
    ConnectedComponents.isQuotientMap_coe.separableSpace
  exact separableSpace_iff_countable.mp inferInstance

namespace ArcAttachment

variable [T2Space X] (p : X)

/-- The newly attached open arm has only the attachment point in its boundary. -/
theorem pointBoundary_newArm : PointBoundary {z : Space p | height p z ≠ 0} (base p p) := by
  refine ⟨(isClosed_singleton.preimage (height p).continuous).isOpen_compl, ?_, ?_⟩
  · simp [height, base]
  · intro z hz
    by_cases ht : height p z = 0
    · have hp : projection p z = p := by
        apply closure_minimal (t := projection p ⁻¹' {p}) ?_
          (isClosed_singleton.preimage (projection p).continuous) hz
        intro w hw
        exact w.property.resolve_left hw
      exact Or.inl (Subtype.ext (Prod.ext hp ht))
    · exact Or.inr ht

omit [T2Space X] in
/-- A one-point boundary is retained exactly under an actual arc attachment. -/
theorem PointBoundary.preimage_projection {U : Set X} {c : X} (h : PointBoundary U c) :
    PointBoundary (projection p ⁻¹' U) (base p c) := by
  refine ⟨h.isOpen.preimage (projection p).continuous, h.not_mem, ?_⟩
  intro z hz
  have hproj : projection p z ∈ closure U :=
    closure_minimal (preimage_mono subset_closure)
      (isClosed_closure.preimage (projection p).continuous) hz
  rcases h.closure_subset hproj with hc | hU
  · by_cases ht : height p z = 0
    · exact Or.inl (Subtype.ext (Prod.ext hc ht))
    · have hzP : projection p z = p := z.property.resolve_left ht
      have hcp : c = p := hc.symm.trans hzP
      let V : Set (Space p) := {w | height p w ≠ 0}
      have hVo : IsOpen V := (isClosed_singleton.preimage (height p).continuous).isOpen_compl
      obtain ⟨w, hwV, hwU⟩ := mem_closure_iff.mp hz V hVo ht
      have hwP : projection p w = p := w.property.resolve_left hwV
      change projection p w ∈ U at hwU
      rw [hwP, ← hcp] at hwU
      exact False.elim (h.not_mem hwU)
  · exact Or.inr hU

end ArcAttachment
end DendriteTheory

namespace SequentialInverseLimit

open DendriteTheory

variable {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)]
variable (f : ∀ n, C(X (n + 1), X n))

/-- A compatible tail of one-point boundaries gives a one-point boundary in the inverse limit. -/
theorem pointBoundary_limit (c : Limit f) (n : ℕ) (U : ∀ m, Set (X m))
    (hU : ∀ m, n ≤ m → PointBoundary (U m) (c.val m))
    (hbond : ∀ m, n ≤ m → U (m + 1) = f m ⁻¹' U m) :
    PointBoundary (projection f n ⁻¹' U n) c := by
  have hmem (m : ℕ) (hnm : n ≤ m) (z : Limit f) :
      projection f m z ∈ U m ↔ projection f n z ∈ U n := by
    induction m, hnm using Nat.le_induction with
    | base => rfl
    | succ m hnm ih =>
      rw [hbond m hnm]
      change f m (projection f (m + 1) z) ∈ U m ↔ _
      rw [bonding_projection]
      exact ih
  refine ⟨(hU n le_rfl).isOpen.preimage (projection f n).continuous,
    (hU n le_rfl).not_mem, ?_⟩
  intro z hz
  by_cases hzU : projection f n z ∈ U n
  · exact Or.inr hzU
  · apply Or.inl
    have heq (m : ℕ) (hnm : n ≤ m) : projection f m z = projection f m c := by
      have hsub : projection f n ⁻¹' U n ⊆ projection f m ⁻¹' closure (U m) :=
        fun w hw ↦ subset_closure ((hmem m hnm w).mpr hw)
      have hzcl := closure_minimal hsub
        (isClosed_closure.preimage (projection f m).continuous) hz
      rcases (hU m hnm).closure_subset hzcl with he | hu
      · exact he
      · exact False.elim (hzU ((hmem m hnm z).mp hu))
    apply Subtype.ext
    funext m
    rcases le_total n m with hnm | hmn
    · exact heq m hnm
    · exact projection_eq_of_le f hmn (heq n le_rfl)

end SequentialInverseLimit
end TopologyByExample
