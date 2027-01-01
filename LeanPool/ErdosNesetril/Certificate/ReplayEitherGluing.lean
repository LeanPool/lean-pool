/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayNumericPackedRoutes

/-! A block uses the density of an unordered pair of flags. The witness
may therefore give the gluing in either order. -/

@[expose] public section

namespace EN.Certificate.VerifiedFlagAction

variable {block : CertificateBlock} {root : TypeKey}
  {present : ∀ i : Fin block.flags.size, (decodeFlag root (block.flags[i.val]'(i.isLt))).isSome}

/-- Choose the gluing construction that applies to the given flag data. -/
abbrev gluingEither (point : Fin block.flags.size × Fin block.flags.size)
    (keys : List PatternKey) : Prop :=
  gluing (present := present) point = some keys ∨
    gluing (present := present) point.swap = some keys

private theorem run_coordinates {n : ℕ}
    (action : Fin n → VerifiedFlagAction block root present) (moves : List (Fin n))
    (i j : Fin block.flags.size) :
    run action moves (i, j) = ((run action moves (i, i)).1, (run action moves (j, j)).2) := by
  induction moves generalizing i j with
  | nil => rfl
  | cons g moves ih =>
    exact ih (replayFinImage (action g).images i) (replayFinImage (action g).images j)

private theorem run_diagonal {n : ℕ}
    (action : Fin n → VerifiedFlagAction block root present) (moves : List (Fin n))
    (i : Fin block.flags.size) : (run action moves (i, i)).1 = (run action moves (i, i)).2 := by
  induction moves generalizing i with
  | nil => rfl
  | cons g moves ih => exact ih (replayFinImage (action g).images i)

theorem gluingEither_of_row {n : ℕ}
    (action : Fin n → VerifiedFlagAction block root present) (moves : List (Fin n))
    (i a : Fin block.flags.size) (hfirst : (run action moves (i, i)).1 = a)
    (keys : Fin block.flags.size → List PatternKey)
    (hrow : ∀ k, gluingEither (present := present) (a, k) (keys k))
    (j : Fin block.flags.size) :
    gluingEither (present := present) (i, j) (keys (run action moves (j, j)).2) := by
  rcases hrow (run action moves (j, j)).2 with h | h
  · left
    rw [gluing_run action moves (i, j), run_coordinates, hfirst]
    exact h
  · right
    change gluing (present := present) (j, i) = _
    rw [gluing_run action moves (j, i), run_coordinates, run_diagonal action moves j,
      ← run_diagonal action moves i, hfirst]
    exact h

/-- Check a numeric flag route using the supported gluing alternatives. -/
def numericPackedEitherRouteOK {n : ℕ} (size bits width : ℕ) (data : Fin n → ℕ)
    (coordinates : Array (Array (ℕ × ℕ))) (fallback : ℕ × ℕ)
    (route : Route n) (reverse : Bool) (point : ℕ × ℕ) : Bool :=
  numericPackedRouteOK size bits width data coordinates fallback route
    (if reverse then point.swap else point)

theorem numericPackedEitherRoute_sound {n : ℕ} (action : Fin n → VerifiedFlagAction block root
    present)
    (images : Fin n → Array ℕ) (himages : ∀ g, images g = (action g).images)
    (bits : ℕ) (data : Fin n → ℕ)
    (hpacked : ∀ g (i : Fin block.flags.size), packedImage bits (data g) i.val = (images g)[i.val]!)
    (width : ℕ) (pages : Array (RepresentativePage block root present))
    (coordinates : Array (Array (ℕ × ℕ)))
    (hcoordinates : coordinates = pages.map (fun page => page.coordinates))
    (fallback : Representative block root present) (route : Route n) (reverse : Bool)
    (point : Fin block.flags.size × Fin block.flags.size)
    (h : numericPackedEitherRouteOK block.flags.size bits width data coordinates
      fallback.coordinates
      route reverse (point.1.val, point.2.val) = true) :
    gluingEither (present := present) point (pagedRepresentative width pages fallback
      route).keys := by
  cases reverse with
  | false =>
    exact Or.inl (numericPackedRoute_sound action images himages bits data hpacked width pages
      coordinates hcoordinates fallback route point h)
  | true =>
    exact Or.inr (numericPackedRoute_sound action images himages bits data hpacked width pages
      coordinates hcoordinates fallback route point.swap h)

end EN.Certificate.VerifiedFlagAction
