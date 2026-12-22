/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions

/-! A route only uses the array of images of each generator and the two
indices of its destination. Perform those checks entirely on naturals. -/

@[expose] public section

namespace EN.Certificate.VerifiedFlagAction

variable {block : CertificateBlock} {root : TypeKey}
  {present : ∀ i : Fin block.flags.size, (decodeFlag root (block.flags[i.val]'(i.isLt))).isSome}

/-- Follow the numeric images of the two flag positions. -/
def runNat (size : ℕ) {n : ℕ} (images : Fin n → Array ℕ) :
    List (Fin n) → (ℕ × ℕ) → (ℕ × ℕ)
  | [], point => point
  | g :: more, (i, j) => runNat size images more
      ((images g)[i]! % size, (images g)[j]! % size)

theorem runNat_eq {n : ℕ} (action : Fin n → VerifiedFlagAction block root present)
    (images : Fin n → Array ℕ) (himages : ∀ g, images g = (action g).images)
    (moves : List (Fin n)) (point : Fin block.flags.size × Fin block.flags.size) :
    runNat block.flags.size images moves (point.1.val, point.2.val) =
      ((run action moves point).1.val, (run action moves point).2.val) := by
  induction moves generalizing point with
  | nil => rfl
  | cons g more ih =>
    rw [runNat, himages g]
    exact ih ((action g).move point)

/-- A representative's position is independent of the data in its proof. -/
def Representative.coordinates (r : Representative block root present) : ℕ × ℕ :=
  (r.pair.1.val, r.pair.2.val)

theorem coordinate_at {n : ℕ} (table : Array (Representative block root present))
    (fallback : Representative block root present) (route : Route n) :
    (((table.map Representative.coordinates)[route.representative]?).getD fallback.coordinates) =
      (routeRepresentative table fallback route).coordinates := by
  rw [Array.getElem?_map]
  unfold routeRepresentative
  cases table[route.representative]? <;> rfl

/-- Check the same route using only numeric images and coordinates. -/
def routeNumericOK {n : ℕ} (size : ℕ) (images : Fin n → Array ℕ)
    (coordinates : Array (ℕ × ℕ)) (fallback : ℕ × ℕ) (route : Route n) (point : ℕ × ℕ) : Bool :=
  decide (runNat size images route.moves point = coordinates[route.representative]?.getD fallback)

theorem routeNumericOK_of_sound {n : ℕ} (action : Fin n → VerifiedFlagAction block root present)
    (images : Fin n → Array ℕ) (himages : ∀ g, images g = (action g).images)
    (table : Array (Representative block root present)) (fallback : Representative block root
      present)
    (coordinates : Array (ℕ × ℕ)) (hcoords : coordinates = table.map Representative.coordinates)
    (route : Route n) (point : Fin block.flags.size × Fin block.flags.size)
    (h : routeNumericOK block.flags.size images coordinates fallback.coordinates route
      (point.1.val, point.2.val) = true) :
    routeOK action (routeRepresentative table fallback route) route.moves point = true := by
  unfold routeNumericOK at h
  rw [runNat_eq action images himages, hcoords, coordinate_at, decide_eq_true_eq] at h
  apply decide_eq_true
  exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))

/-- Coordinates and checked gluing data for a consecutive batch of representatives. -/
structure RepresentativePage (block : CertificateBlock) (root : TypeKey)
    (present : ∀ i : Fin block.flags.size, (decodeFlag root (block.flags[i.val
      ]'(i.isLt))).isSome) where
  /-- The checked flag-pair representatives in this page. -/
  representatives : Array (Representative block root present)
  /-- The numeric flag-pair coordinates, in the same order as the representatives. -/
  coordinates : Array (ℕ × ℕ)
  checked : coordinates = representatives.map Representative.coordinates

/-- Select a representative from the specified batch. -/
def pagedRepresentative {n : ℕ} (width : ℕ) (pages : Array (RepresentativePage block root present))
    (fallback : Representative block root present) (route : Route n) : Representative block root
      present :=
  let page := pages[route.representative / width]?.getD ⟨#[], #[], Array.map_empty.symm⟩
  (page.representatives[route.representative % width]?).getD fallback

/-- A numerical route check can read its destination from a small batch. -/
def pagedRouteOK {n : ℕ} (size width : ℕ) (images : Fin n → Array ℕ)
    (pages : Array (RepresentativePage block root present)) (fallback : ℕ × ℕ)
    (route : Route n) (point : ℕ × ℕ) : Bool :=
  let page := pages[route.representative / width]?.getD ⟨#[], #[], Array.map_empty.symm⟩
  decide (runNat size images route.moves point = page.coordinates[route.representative % width
    ]?.getD fallback)

theorem pagedRoute_sound {n : ℕ} (action : Fin n → VerifiedFlagAction block root present)
    (images : Fin n → Array ℕ) (himages : ∀ g, images g = (action g).images)
    (width : ℕ) (pages : Array (RepresentativePage block root present))
    (fallback : Representative block root present) (route : Route n)
    (point : Fin block.flags.size × Fin block.flags.size)
    (h : pagedRouteOK block.flags.size width images pages fallback.coordinates route
      (point.1.val, point.2.val) = true) :
    gluing (present := present) point = some (pagedRepresentative width pages fallback
      route).keys := by
  let page := pages[route.representative / width]?.getD ⟨#[], #[], Array.map_empty.symm⟩
  let truncated : Route n := ⟨route.representative % width, route.moves⟩
  have hh : routeNumericOK block.flags.size images page.coordinates fallback.coordinates truncated
      (point.1.val, point.2.val) = true := h
  have hr := routeNumericOK_of_sound action images himages page.representatives fallback
    page.coordinates
    page.checked truncated point hh
  exact route_sound action (pagedRepresentative width pages fallback route) route.moves point hr

end EN.Certificate.VerifiedFlagAction
