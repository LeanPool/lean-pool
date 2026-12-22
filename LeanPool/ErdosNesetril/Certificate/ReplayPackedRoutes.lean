/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayNumericRoutes

/-! Pack the numeric images of a generator as base-2 digits. The kernel
checks the packed table against the images of the verified flag action. -/

@[expose] public section

namespace EN.Certificate.VerifiedFlagAction

/-- Read a base-`2^bits` digit using natural-number arithmetic. -/
def packedImage (bits data i : ℕ) : ℕ := data / 2 ^ (bits * i) % 2 ^ bits

/-- Execute the flag actions recorded in a packed route. -/
def runPacked (size bits : ℕ) {n : ℕ} (data : Fin n → ℕ) :
    List (Fin n) → (ℕ × ℕ) → (ℕ × ℕ)
  | [], p => p
  | g :: moves, (i, j) => runPacked size bits data moves
      (packedImage bits (data g) i % size, packedImage bits (data g) j % size)

theorem runPacked_eq {size bits n : ℕ} (data : Fin n → ℕ) (images : Fin n → Array ℕ)
    (himages : ∀ g (i : Fin size), packedImage bits (data g) i.val = (images g)[i.val]!)
    (moves : List (Fin n)) (i j : Fin size) :
    runPacked size bits data moves (i.val, j.val) = runNat size images moves (i.val, j.val) := by
  induction moves generalizing i j with
  | nil => rfl
  | cons g moves ih =>
    rw [runPacked, runNat, himages g i, himages g j]
    exact ih (replayFinImage (images g) i) (replayFinImage (images g) j)

variable {block : CertificateBlock} {root : TypeKey}
  {present : ∀ i : Fin block.flags.size, (decodeFlag root (block.flags[i.val]'(i.isLt))).isSome}

/-- Check that a packed route carries the representative to the stated flag pair. -/
def packedRouteOK {n : ℕ} (size bits width : ℕ) (data : Fin n → ℕ)
    (pages : Array (RepresentativePage block root present)) (fallback : ℕ × ℕ)
    (route : Route n) (point : ℕ × ℕ) : Bool :=
  let page := pages[route.representative / width]?.getD ⟨#[], #[], Array.map_empty.symm⟩
  decide (runPacked size bits data route.moves point =
    page.coordinates[route.representative % width]?.getD fallback)

theorem packedRoute_sound {n : ℕ} (action : Fin n → VerifiedFlagAction block root present)
    (images : Fin n → Array ℕ) (himages : ∀ g, images g = (action g).images)
    (bits : ℕ) (data : Fin n → ℕ)
    (hpacked : ∀ g (i : Fin block.flags.size), packedImage bits (data g) i.val = (images g)[i.val]!)
    (width : ℕ) (pages : Array (RepresentativePage block root present))
    (fallback : Representative block root present) (route : Route n)
    (point : Fin block.flags.size × Fin block.flags.size)
    (h : packedRouteOK block.flags.size bits width data pages fallback.coordinates route
      (point.1.val, point.2.val) = true) :
    gluing (present := present) point = some (pagedRepresentative width pages fallback
      route).keys := by
  apply pagedRoute_sound action images himages width pages fallback route point
  unfold packedRouteOK at h
  rw [runPacked_eq data images hpacked route.moves point.1 point.2] at h
  exact h

end EN.Certificate.VerifiedFlagAction
