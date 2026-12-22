/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RouteLiteral
public import LeanPool.ErdosNesetril.Replay.RouteScan338345
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block345.RouteValidation

/-! Check the stored routes for rows 336 through 338 of block 345. -/

@[expose] public section

namespace EN.Certificate.ReplayFlagActions.Block345

open EN.Certificate.ReplayGluingRows.Block345 VerifiedFlagAction

/-- The flag-action routes for row index 336. -/
def RouteRow336 : Array (Route 1) := singleRoutes% "33263:0;33267:0;33266:0"

/-- The route validity condition for a column of row 336. -/
abbrev RouteRow336Check (j : Fin 3) : Prop :=
  let route := (RouteRow336[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (336, 336 + j.val) = true

theorem RouteRow336OK : ∀ j : Fin 3, RouteRow336Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 3) RouteRow336 (fun k route =>
    routeWithLookup 336 (336 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 336 (336 + j.val) (RouteRow336[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 337. -/
def RouteRow337 : Array (Route 1) := singleRoutes% "33268:;33269:"

/-- The route validity condition for a column of row 337. -/
abbrev RouteRow337Check (j : Fin 2) : Prop :=
  let route := (RouteRow337[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (337, 337 + j.val) = true

theorem RouteRow337OK : ∀ j : Fin 2, RouteRow337Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 2) RouteRow337 (fun k route =>
    routeWithLookup 337 (337 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 337 (337 + j.val) (RouteRow337[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 338. -/
def RouteRow338 : Array (Route 1) := singleRoutes% "33268:0"

/-- The route validity condition for a column of row 338. -/
abbrev RouteRow338Check (j : Fin 1) : Prop :=
  let route := (RouteRow338[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (338, 338 + j.val) = true

theorem RouteRow338OK : ∀ j : Fin 1, RouteRow338Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 1) RouteRow338 (fun k route =>
    routeWithLookup 338 (338 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 338 (338 + j.val) (RouteRow338[j.val]?.getD default))).mpr checked

end EN.Certificate.ReplayFlagActions.Block345
