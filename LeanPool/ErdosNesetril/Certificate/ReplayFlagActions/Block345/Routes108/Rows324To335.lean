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

/-! Check the stored routes for rows 324 through 335 of block 345. -/

@[expose] public section

namespace EN.Certificate.ReplayFlagActions.Block345

open EN.Certificate.ReplayGluingRows.Block345 VerifiedFlagAction

/-- The flag-action routes for row index 324. -/
def RouteRow324 : Array (Route 1) := singleRoutes% "33195:0;33199:0;33198:0;33201:0;33200:0;33203:\
    0;33202:0;33204:0;33205:0;33208:0;33209:0;33206:0;33207:0;33211:0;33210:0"

/-- The route validity condition for a column of row 324. -/
abbrev RouteRow324Check (j : Fin 15) : Prop :=
  let route := (RouteRow324[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (324, 324 + j.val) = true

theorem RouteRow324OK : ∀ j : Fin 15, RouteRow324Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 15) RouteRow324 (fun k route =>
    routeWithLookup 324 (324 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 324 (324 + j.val) (RouteRow324[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 325. -/
def RouteRow325 : Array (Route 1) := singleRoutes% "33212:;33213:;33214:;33215:;33216:;33217:;3321\
    8:;33219:;33220:;33221:;33222:;33223:;33224:;33225:"

/-- The route validity condition for a column of row 325. -/
abbrev RouteRow325Check (j : Fin 14) : Prop :=
  let route := (RouteRow325[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (325, 325 + j.val) = true

theorem RouteRow325OK : ∀ j : Fin 14, RouteRow325Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 14) RouteRow325 (fun k route =>
    routeWithLookup 325 (325 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 325 (325 + j.val) (RouteRow325[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 326. -/
def RouteRow326 : Array (Route 1) := singleRoutes% "33212:0;33215:0;33214:0;33217:0;33216:0;33218:\
    0;33219:0;33222:0;33223:0;33220:0;33221:0;33225:0;33224:0"

/-- The route validity condition for a column of row 326. -/
abbrev RouteRow326Check (j : Fin 13) : Prop :=
  let route := (RouteRow326[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (326, 326 + j.val) = true

theorem RouteRow326OK : ∀ j : Fin 13, RouteRow326Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 13) RouteRow326 (fun k route =>
    routeWithLookup 326 (326 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 326 (326 + j.val) (RouteRow326[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 327. -/
def RouteRow327 : Array (Route 1) := singleRoutes% "33226:;33227:;33228:;33229:;33230:;33231:;3323\
    2:;33233:;33234:;33235:;33236:;33237:"

/-- The route validity condition for a column of row 327. -/
abbrev RouteRow327Check (j : Fin 12) : Prop :=
  let route := (RouteRow327[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (327, 327 + j.val) = true

theorem RouteRow327OK : ∀ j : Fin 12, RouteRow327Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 12) RouteRow327 (fun k route =>
    routeWithLookup 327 (327 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 327 (327 + j.val) (RouteRow327[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 328. -/
def RouteRow328 : Array (Route 1) := singleRoutes% "33226:0;33229:0;33228:0;33230:0;33231:0;33234:\
    0;33235:0;33232:0;33233:0;33237:0;33236:0"

/-- The route validity condition for a column of row 328. -/
abbrev RouteRow328Check (j : Fin 11) : Prop :=
  let route := (RouteRow328[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (328, 328 + j.val) = true

theorem RouteRow328OK : ∀ j : Fin 11, RouteRow328Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 11) RouteRow328 (fun k route =>
    routeWithLookup 328 (328 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 328 (328 + j.val) (RouteRow328[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 329. -/
def RouteRow329 : Array (Route 1) := singleRoutes% "33238:;33239:;33240:;33241:;33242:;33243:;3324\
    4:;33245:;33246:;33247:"

/-- The route validity condition for a column of row 329. -/
abbrev RouteRow329Check (j : Fin 10) : Prop :=
  let route := (RouteRow329[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (329, 329 + j.val) = true

theorem RouteRow329OK : ∀ j : Fin 10, RouteRow329Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 10) RouteRow329 (fun k route =>
    routeWithLookup 329 (329 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 329 (329 + j.val) (RouteRow329[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 330. -/
def RouteRow330 : Array (Route 1) := singleRoutes% "33238:0;33240:0;33241:0;33244:0;33245:0;33242:\
    0;33243:0;33247:0;33246:0"

/-- The route validity condition for a column of row 330. -/
abbrev RouteRow330Check (j : Fin 9) : Prop :=
  let route := (RouteRow330[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (330, 330 + j.val) = true

theorem RouteRow330OK : ∀ j : Fin 9, RouteRow330Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 9) RouteRow330 (fun k route =>
    routeWithLookup 330 (330 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 330 (330 + j.val) (RouteRow330[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 331. -/
def RouteRow331 : Array (Route 1) := singleRoutes% "33248:;33249:;33250:;33251:;33250:0;33251:0;33\
    252:;33252:0"

/-- The route validity condition for a column of row 331. -/
abbrev RouteRow331Check (j : Fin 8) : Prop :=
  let route := (RouteRow331[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (331, 331 + j.val) = true

theorem RouteRow331OK : ∀ j : Fin 8, RouteRow331Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 8) RouteRow331 (fun k route =>
    routeWithLookup 331 (331 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 331 (331 + j.val) (RouteRow331[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 332. -/
def RouteRow332 : Array (Route 1) := singleRoutes% "33253:;33254:;33255:;33254:0;33255:0;33256:;33\
    256:0"

/-- The route validity condition for a column of row 332. -/
abbrev RouteRow332Check (j : Fin 7) : Prop :=
  let route := (RouteRow332[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (332, 332 + j.val) = true

theorem RouteRow332OK : ∀ j : Fin 7, RouteRow332Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 7) RouteRow332 (fun k route =>
    routeWithLookup 332 (332 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 332 (332 + j.val) (RouteRow332[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 333. -/
def RouteRow333 : Array (Route 1) := singleRoutes% "33257:;33258:;33259:;33260:;33261:;33262:"

/-- The route validity condition for a column of row 333. -/
abbrev RouteRow333Check (j : Fin 6) : Prop :=
  let route := (RouteRow333[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (333, 333 + j.val) = true

theorem RouteRow333OK : ∀ j : Fin 6, RouteRow333Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 6) RouteRow333 (fun k route =>
    routeWithLookup 333 (333 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 333 (333 + j.val) (RouteRow333[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 334. -/
def RouteRow334 : Array (Route 1) := singleRoutes% "33263:;33264:;33265:;33266:;33267:"

/-- The route validity condition for a column of row 334. -/
abbrev RouteRow334Check (j : Fin 5) : Prop :=
  let route := (RouteRow334[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (334, 334 + j.val) = true

theorem RouteRow334OK : ∀ j : Fin 5, RouteRow334Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 5) RouteRow334 (fun k route =>
    routeWithLookup 334 (334 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 334 (334 + j.val) (RouteRow334[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 335. -/
def RouteRow335 : Array (Route 1) := singleRoutes% "33257:0;33258:0;33262:0;33261:0"

/-- The route validity condition for a column of row 335. -/
abbrev RouteRow335Check (j : Fin 4) : Prop :=
  let route := (RouteRow335[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (335, 335 + j.val) = true

theorem RouteRow335OK : ∀ j : Fin 4, RouteRow335Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 4) RouteRow335 (fun k route =>
    routeWithLookup 335 (335 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 335 (335 + j.val) (RouteRow335[j.val]?.getD default))).mpr checked

end EN.Certificate.ReplayFlagActions.Block345
