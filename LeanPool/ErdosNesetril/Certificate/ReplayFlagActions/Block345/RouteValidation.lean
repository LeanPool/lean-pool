/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block345.PackedCoordinates

/-! Use the proved coordinate lookup in each finite packed route check. -/

@[expose] public section

namespace EN.Certificate.ReplayFlagActions.Block345

open VerifiedFlagAction

/-- Check a packed route using the indexed lookup of its representative coordinates. -/
def routeWithLookup (i j : ℕ) (route : Route 1) : Bool :=
  let page := (coordinateLookup (route.representative / 32)).getD #[]
  decide (runPacked 339 9 packedImages route.moves (i, j) =
    page[route.representative % 32]?.getD fallbackCoordinates)

private theorem checkRouteWithLookup (pages : Array (Array (ℕ × ℕ)))
    (lookup : ℕ → Option (Array (ℕ × ℕ))) (h : ∀ q, pages[q]? = lookup q)
    (i j : ℕ) (route : Route 1) :
    numericPackedRouteOK 339 9 32 packedImages pages fallbackCoordinates route (i, j) =
      decide (runPacked 339 9 packedImages route.moves (i, j) =
        ((lookup (route.representative / 32)).getD #[])[route.representative % 32]?.getD
          fallbackCoordinates) := by
  simp only [numericPackedRouteOK, h]

theorem numericRoute_eq (i j : ℕ) (route : Route 1) :
    numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route (i, j) =
      routeWithLookup i j route :=
  checkRouteWithLookup numericPages coordinateLookup coordinateLookup_eq i j route

end EN.Certificate.ReplayFlagActions.Block345
