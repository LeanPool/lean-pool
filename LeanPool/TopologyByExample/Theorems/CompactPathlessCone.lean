/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.PerfectlyNormalCompact
public import LeanPool.TopologyByExample.Theorems.Disconnectedness
public import LeanPool.TopologyByExample.Theorems.BiconnectedObstructions

/-!
# Compact cones with a pathless height

Collapse the bottom fibre of a compact product to one point. The height map
descends continuously. Connectedness of the height connects every radial
fibre to the apex; total path disconnectedness of both factors prevents any
nonconstant path. Away from the apex the original product topology remains.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section
open Set Topology TopologicalSpace OnePoint
namespace TopologyByExample.SuslinCantorCone

variable (C : Type*) (H : Type*) [Bot H]

/-- The fibre that is collapsed to the apex. -/
def bottomFiber : Set (C × H) := {p | p.2 = ⊥}

/-- The compact cone as the one-point compactification of the remaining product. -/
abbrev Cone := ClosedSetCollapse.Space (bottomFiber C H)

/-- The natural collapse map. -/
abbrev collapse : C × H → Cone C H := ClosedSetCollapse.collapse (bottomFiber C H)

variable {C H}

/-- The height of the apex is bottom; all other points retain their height. -/
def height : Cone C H → H := OnePoint.rec ⊥ (fun p ↦ p.val.2)

@[simp] theorem height_infty : height (∞ : Cone C H) = ⊥ := rfl

@[simp] theorem height_coe (p : ↥(bottomFiber C H)ᶜ) : height (p : Cone C H) = p.val.2 := rfl

@[simp] theorem height_collapse (p : C × H) : height (collapse C H p) = p.2 := by
  unfold collapse ClosedSetCollapse.collapse
  split_ifs with hp
  · exact hp.symm
  · rfl

@[simp] theorem collapse_bot (c : C) : collapse C H (c, ⊥) = ∞ := by
  unfold collapse ClosedSetCollapse.collapse
  exact dite_eq_left rfl

theorem height_eq_bot_iff (p : Cone C H) : height p = ⊥ ↔ p = ∞ := by
  induction p using OnePoint.rec with
  | infty => simp
  | coe p => exact iff_of_false p.property (OnePoint.coe_ne_infty p)

variable [TopologicalSpace C] [TopologicalSpace H] [T2Space C] [T2Space H]

omit [T2Space C] in
/-- The bottom fibre is closed. -/
theorem isClosed_bottomFiber : IsClosed (bottomFiber C H) :=
  isClosed_singleton.preimage continuous_snd

/-- The collapse map is continuous. -/
theorem continuous_collapse : Continuous (collapse C H) :=
  ClosedSetCollapse.continuous isClosed_bottomFiber

variable [CompactSpace C] [CompactSpace H]

instance : LocallyCompactSpace ↥(bottomFiber C H)ᶜ :=
  ClosedSetCollapse.locallyCompact_compl isClosed_bottomFiber

instance : T2Space (Cone C H) := inferInstanceAs (T2Space (OnePoint ↥(bottomFiber C H)ᶜ))

/-- The height coordinate is continuous after the collapse. -/
theorem continuous_height [Nonempty C] : Continuous (height : Cone C H → H) := by
  have hs : (bottomFiber C H).Nonempty := ⟨(Classical.arbitrary C, ⊥), rfl⟩
  apply ((ClosedSetCollapse.isClosedMap isClosed_bottomFiber).isQuotientMap
    continuous_collapse (ClosedSetCollapse.surjective hs)).continuous_iff.mpr
  simpa only [Function.comp_def, height_collapse] using
    (continuous_snd : Continuous (Prod.snd : C × H → H))

omit [CompactSpace C] [CompactSpace H] in
/-- Each radial fibre is parametrized continuously by the height space. -/
theorem continuous_radial (c : C) : Continuous (fun h : H ↦ collapse C H (c, h)) :=
  continuous_collapse.comp (continuous_const.prodMk continuous_id)

instance [ConnectedSpace H] : ConnectedSpace (Cone C H) where
  toNonempty := ⟨∞⟩
  isPreconnected_univ := by
    apply isPreconnected_of_forall ∞
    intro z _
    induction z using OnePoint.rec with
    | infty =>
      exact ⟨{∞}, subset_univ _, mem_singleton _, mem_singleton _, isPreconnected_singleton⟩
    | coe p =>
      refine ⟨range (fun h : H ↦ collapse C H (p.val.1, h)), subset_univ _,
        ⟨⊥, collapse_bot _⟩, ⟨p.val.2, ?_⟩, isPreconnected_range (continuous_radial _)⟩
      exact ClosedSetCollapse.collapse_compl _ p

omit [CompactSpace C] [CompactSpace H] [T2Space C] in
/-- Local connectedness of a nondegenerate cone forces local connectedness of its base. -/
theorem locallyConnectedSpace_base [Nontrivial H] [LocallyConnectedSpace (Cone C H)] :
    LocallyConnectedSpace C := by
  let : LocallyConnectedSpace ↥(bottomFiber C H)ᶜ :=
    (OnePoint.isOpenEmbedding_coe (X := ↥(bottomFiber C H)ᶜ)).locallyConnectedSpace
  have ho : IsOpenMap (fun p : ↥(bottomFiber C H)ᶜ ↦ p.val.1) :=
    isOpenMap_fst.comp isClosed_bottomFiber.isOpen_compl.isOpenEmbedding_subtypeVal.isOpenMap
  have hs : Function.Surjective (fun p : ↥(bottomFiber C H)ᶜ ↦ p.val.1) := by
    obtain ⟨h, hh⟩ := exists_ne (⊥ : H)
    exact fun c ↦ ⟨⟨(c, h), hh⟩, rfl⟩
  exact (ho.isQuotientMap (continuous_fst.comp continuous_subtype_val)
    hs).isCoinducing.locallyConnectedSpace

/-- A path with nonzero height avoids the apex throughout. -/
theorem joinedIn_complement [Nonempty C] [TotallyPathDisconnectedSpace H]
    {p q : ↥(bottomFiber C H)ᶜ} (h : Joined (p : Cone C H) (q : Cone C H)) :
    JoinedIn (range ((↑) : ↥(bottomFiber C H)ᶜ → Cone C H)) (p : Cone C H) (q : Cone C H) := by
  obtain ⟨γ⟩ := h
  let : PathConnectedSpace unitInterval := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (0 : ℝ) 1).isPathConnected (nonempty_Icc.mpr zero_le_one))
  refine ⟨γ, fun t ↦ ?_⟩
  have hh : height (p : Cone C H) = height (γ t) := by
    have hj := (PathConnectedSpace.joined (0 : unitInterval) t).map γ.continuous
    rw [γ.source] at hj
    exact TotallyPathDisconnectedSpace.eq_of_joined _ _ (hj.map continuous_height)
  induction he : γ t using OnePoint.rec with
  | infty =>
    rw [he] at hh
    exact (p.property hh).elim
  | coe r => exact ⟨r, rfl⟩

instance [Nonempty C] [TotallyPathDisconnectedSpace C] [TotallyPathDisconnectedSpace H] :
    TotallyPathDisconnectedSpace (Cone C H) := by
  constructor
  intro z w hj
  have hh := TotallyPathDisconnectedSpace.eq_of_joined _ _ (hj.map continuous_height)
  induction z using OnePoint.rec with
  | infty => exact ((height_eq_bot_iff w).mp hh.symm).symm
  | coe p =>
    induction w using OnePoint.rec with
    | infty => exact (p.property hh).elim
    | coe q =>
      have hji : JoinedIn ((↑) '' (univ : Set ↥(bottomFiber C H)ᶜ))
          (p : Cone C H) (q : Cone C H) := by
        simpa only [image_univ] using joinedIn_complement hj
      have hpq := (OnePoint.isOpenEmbedding_coe.isEmbedding.isInducing.joinedIn_image
        (mem_univ p) (mem_univ q)).mp hji
      have hc := TotallyPathDisconnectedSpace.eq_of_joined _ _
        (hpq.joined.map (continuous_fst.comp continuous_subtype_val))
      exact congrArg ((↑) : ↥(bottomFiber C H)ᶜ → Cone C H) (Subtype.ext (Prod.ext hc hh))

/-- A nontrivial locally connected height excludes biconnectedness. -/
theorem not_biconnectedSpace [Nonempty C] [Nontrivial H] [ConnectedSpace H]
    [LocallyConnectedSpace H] : ¬BiconnectedSpace (Cone C H) := by
  intro h
  let := h
  obtain ⟨s, t, hst⟩ := exists_pair_ne H
  have he := BiconnectedSpace.eq_of_continuous (continuous_radial (Classical.arbitrary C)) s t
  exact hst (by simpa only [height_collapse] using congrArg height he)

/-- Perfect normality descends from a compact product with a second-countable base. -/
theorem perfectlyNormalSpace [Nonempty C] [SecondCountableTopology C]
    [PerfectlyNormalSpace C] [PerfectlyNormalSpace H] : PerfectlyNormalSpace (Cone C H) := by
  let : PerfectlyNormalSpace (C × H) := perfectlyNormalSpace_prod
  exact perfectlyNormalSpace_image continuous_collapse
    (ClosedSetCollapse.surjective ⟨(Classical.arbitrary C, ⊥), rfl⟩)

end TopologyByExample.SuslinCantorCone
