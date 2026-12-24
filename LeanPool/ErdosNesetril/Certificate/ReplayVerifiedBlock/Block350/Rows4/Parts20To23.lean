/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block350.Rows4.RouteIndex

/-! Check the selected gluing row in route slices 20 through 23. -/

@[expose] public section

noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block350

open EN.Certificate.ReplayGluingRows.Block350 VerifiedFlagAction

theorem rowsPart20 (i : Fin (indexSliceWidth 450 (20 : Fin ((450 + 15) / 16))))
    (j : Fin 450) (h : (indexFromSlice (20 : Fin ((450 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (20 : Fin ((450 + 15) / 16)) i) j := by
  fin_cases i
  · exact indexedRow _ j 320 RouteRow320 h (RouteRow320Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 321 RouteRow321 h (RouteRow321Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 322 RouteRow322 h (RouteRow322Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 323 RouteRow323 h (RouteRow323Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 324 RouteRow324 h (RouteRow324Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 325 RouteRow325 h (RouteRow325Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 326 RouteRow326 h (RouteRow326Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 327 RouteRow327 h (RouteRow327Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 328 RouteRow328 h (RouteRow328Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 329 RouteRow329 h (RouteRow329Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 330 RouteRow330 h (RouteRow330Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 331 RouteRow331 h (RouteRow331Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 332 RouteRow332 h (RouteRow332Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 333 RouteRow333 h (RouteRow333Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 334 RouteRow334 h (RouteRow334Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 335 RouteRow335 h (RouteRow335Valid j) rfl
      (by checked_rfl)

theorem rowsPart21 (i : Fin (indexSliceWidth 450 (21 : Fin ((450 + 15) / 16))))
    (j : Fin 450) (h : (indexFromSlice (21 : Fin ((450 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (21 : Fin ((450 + 15) / 16)) i) j := by
  fin_cases i
  · exact indexedRow _ j 336 RouteRow336 h (RouteRow336Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 337 RouteRow337 h (RouteRow337Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 338 RouteRow338 h (RouteRow338Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 339 RouteRow339 h (RouteRow339Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 340 RouteRow340 h (RouteRow340Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 341 RouteRow341 h (RouteRow341Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 342 RouteRow342 h (RouteRow342Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 343 RouteRow343 h (RouteRow343Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 344 RouteRow344 h (RouteRow344Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 345 RouteRow345 h (RouteRow345Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 346 RouteRow346 h (RouteRow346Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 347 RouteRow347 h (RouteRow347Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 348 RouteRow348 h (RouteRow348Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 349 RouteRow349 h (RouteRow349Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 350 RouteRow350 h (RouteRow350Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 351 RouteRow351 h (RouteRow351Valid j) rfl
      (by checked_rfl)

theorem rowsPart22 (i : Fin (indexSliceWidth 450 (22 : Fin ((450 + 15) / 16))))
    (j : Fin 450) (h : (indexFromSlice (22 : Fin ((450 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (22 : Fin ((450 + 15) / 16)) i) j := by
  fin_cases i
  · exact indexedRow _ j 352 RouteRow352 h (RouteRow352Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 353 RouteRow353 h (RouteRow353Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 354 RouteRow354 h (RouteRow354Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 355 RouteRow355 h (RouteRow355Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 356 RouteRow356 h (RouteRow356Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 357 RouteRow357 h (RouteRow357Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 358 RouteRow358 h (RouteRow358Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 359 RouteRow359 h (RouteRow359Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 360 RouteRow360 h (RouteRow360Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 361 RouteRow361 h (RouteRow361Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 362 RouteRow362 h (RouteRow362Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 363 RouteRow363 h (RouteRow363Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 364 RouteRow364 h (RouteRow364Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 365 RouteRow365 h (RouteRow365Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 366 RouteRow366 h (RouteRow366Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 367 RouteRow367 h (RouteRow367Valid j) rfl
      (by checked_rfl)

theorem rowsPart23 (i : Fin (indexSliceWidth 450 (23 : Fin ((450 + 15) / 16))))
    (j : Fin 450) (h : (indexFromSlice (23 : Fin ((450 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (23 : Fin ((450 + 15) / 16)) i) j := by
  fin_cases i
  · exact indexedRow _ j 368 RouteRow368 h (RouteRow368Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 369 RouteRow369 h (RouteRow369Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 370 RouteRow370 h (RouteRow370Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 371 RouteRow371 h (RouteRow371Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 372 RouteRow372 h (RouteRow372Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 373 RouteRow373 h (RouteRow373Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 374 RouteRow374 h (RouteRow374Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 375 RouteRow375 h (RouteRow375Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 376 RouteRow376 h (RouteRow376Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 377 RouteRow377 h (RouteRow377Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 378 RouteRow378 h (RouteRow378Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 379 RouteRow379 h (RouteRow379Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 380 RouteRow380 h (RouteRow380Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 381 RouteRow381 h (RouteRow381Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 382 RouteRow382 h (RouteRow382Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 383 RouteRow383 h (RouteRow383Valid j) rfl
      (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block350

end
