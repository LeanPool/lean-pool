/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.PathlessCone
public import LeanPool.TopologyByExample.Theorems.Disconnectedness
public import LeanPool.TopologyByExample.Theorems.BiconnectedObstructions

/-!
# Connectedness and paths in the pathless cone

Each fibre together with the apex is a continuous image of the connected
lexicographic cube. Height is constant along every path; when the base is also
totally path disconnected, all paths in the cone are constant.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section
open Set Filter Topology TopologicalSpace
namespace TopologyByExample.PathlessCone

variable {X : Type*}

/-- Parametrize a fibre by the entire height cube, sending bottom to the apex. -/
def radial (x : X) (t : LexicographicHilbertCube) : PathlessCone X :=
  if h : ⊥ < t then of (x, ⟨t, h⟩) else apex

@[simp] theorem radial_bot (x : X) : radial x ⊥ = apex := by simp [radial]

/-- Height recovers the radial parameter. -/
@[simp] theorem height_radial (x : X) (t : LexicographicHilbertCube) :
    height (radial x t) = t := by
  dsimp only [radial]
  split_ifs with h
  · rfl
  · exact (le_antisymm (not_lt.mp h) bot_le).symm

variable [TopologicalSpace X]

/-- Each radial parametrization is continuous, including at its endpoint. -/
theorem continuous_radial (x : X) : Continuous (radial x) := by
  have hpositive : ContinuousOn (radial x) (Ioi ⊥) := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert continuous_of.comp (continuous_const.prodMk
      (continuous_id : Continuous (id : PathlessConeHeight → PathlessConeHeight))) using 1
    · funext t
      exact dite_eq_left t.property
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : ⊥ < t
  · exact (hpositive t ht).continuousAt (isOpen_Ioi.mem_nhds ht)
  · have ht0 : t = ⊥ := le_antisymm (not_lt.mp ht) bot_le
    subst t
    rw [continuousAt_def, radial_bot]
    intro U hU
    obtain ⟨ε, hε, hstrip⟩ := exists_strip_subset hU
    apply mem_of_superset ((isOpen_Iio (a := ε)).mem_nhds hε)
    intro s hs
    apply hstrip
    change height (radial x s) < ε
    rw [height_radial]
    exact hs

instance : ConnectedSpace (PathlessCone X) where
  toNonempty := ⟨apex⟩
  isPreconnected_univ := by
    apply isPreconnected_of_forall apex
    intro z _
    cases z with
    | none =>
      exact ⟨{apex}, subset_univ _, mem_singleton _, mem_singleton _,
        isPreconnected_singleton⟩
    | some p =>
      refine ⟨range (radial p.1), subset_univ _, ⟨⊥, radial_bot _⟩, ?_,
        isPreconnected_range (continuous_radial _)⟩
      exact ⟨p.2.val, dite_eq_left p.2.property⟩

/-- Local connectedness of the cone forces local connectedness of the base. -/
theorem locallyConnectedSpace_of [LocallyConnectedSpace (PathlessCone X)] :
    LocallyConnectedSpace X := by
  let : LocallyConnectedSpace (X × PathlessConeHeight) :=
    isOpenEmbedding_of.locallyConnectedSpace
  let : Nonempty PathlessConeHeight :=
    ⟨⟨⊤, show (⊥ : LexicographicHilbertCube) < ⊤ from bot_lt_top⟩⟩
  exact ((isOpenMap_fst (X := X) (Y := PathlessConeHeight)).isQuotientMap
    continuous_fst Prod.fst_surjective).isCoinducing.locallyConnectedSpace

/-- Height is constant along each path. -/
theorem height_eq_of_joined {z w : PathlessCone X} (h : Joined z w) : height z = height w :=
  TotallyPathDisconnectedSpace.eq_of_joined _ _ (h.map continuous_height)

/-- A positive-height path remains entirely in the cylinder. -/
theorem joinedIn_cylinder {p q : X × PathlessConeHeight} (h : Joined (of p) (of q)) :
    JoinedIn (range (of : X × PathlessConeHeight → PathlessCone X)) (of p) (of q) := by
  obtain ⟨γ⟩ := h
  let : PathConnectedSpace unitInterval := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (0 : ℝ) 1).isPathConnected (nonempty_Icc.mpr zero_le_one))
  refine ⟨γ, fun t ↦ ?_⟩
  have hh : height (of p) = height (γ t) := by
    have hj := (PathConnectedSpace.joined (0 : unitInterval) t).map γ.continuous
    rw [γ.source] at hj
    exact height_eq_of_joined hj
  cases he : γ t with
  | none =>
    rw [he] at hh
    exact ((show ⊥ < p.2.val from p.2.property).ne' hh).elim
  | some r => exact ⟨r, rfl⟩

instance [TotallyPathDisconnectedSpace X] : TotallyPathDisconnectedSpace (PathlessCone X) := by
  constructor
  intro z w h
  have hh := height_eq_of_joined h
  cases z with
  | none =>
    cases w with
    | none => rfl
    | some q => exact ((show ⊥ < q.2.val from q.2.property).ne hh).elim
  | some p =>
    cases w with
    | none => exact ((show ⊥ < p.2.val from p.2.property).ne' hh).elim
    | some q =>
      have hj : JoinedIn (of '' univ) (of p) (of q) := by
        simpa only [image_univ] using joinedIn_cylinder h
      have hpq := (isOpenEmbedding_of.isEmbedding.isInducing.joinedIn_image
        (mem_univ p) (mem_univ q)).mp hj
      have hx := TotallyPathDisconnectedSpace.eq_of_joined _ _
        (hpq.joined.map continuous_fst)
      exact congrArg of (Prod.ext hx (Subtype.ext hh))

instance [Nonempty X] : Nontrivial (PathlessCone X) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  exact ⟨⟨base x, apex, of_ne_apex _⟩⟩

/-- A fibre prevents the cone from being biconnected. -/
theorem not_biconnectedSpace [Nonempty X] [T2Space X] :
    ¬BiconnectedSpace (PathlessCone X) := by
  intro h
  let := h
  obtain ⟨x⟩ := ‹Nonempty X›
  have he := BiconnectedSpace.eq_of_continuous (continuous_radial x) ⊥ ⊤
  have hh := congrArg height he
  rw [height_radial, height_radial] at hh
  exact bot_ne_top hh

end TopologyByExample.PathlessCone
