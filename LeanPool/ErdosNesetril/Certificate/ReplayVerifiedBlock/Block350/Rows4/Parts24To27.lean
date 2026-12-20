/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block350.Rows4.RouteIndex

/-! Check the selected gluing row in route slices 24 through 27. -/

@[expose] public section

noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block350

open EN.Certificate.ReplayGluingRows.Block350 VerifiedFlagAction

theorem rowsPart24 (i : Fin (indexSliceWidth 450 (24 : Fin ((450 + 15) / 16))))
    (j : Fin 450) (h : (indexFromSlice (24 : Fin ((450 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (24 : Fin ((450 + 15) / 16)) i) j := by
  fin_cases i
  · exact indexedRow _ j 384 RouteRow384 h (RouteRow384Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 385 RouteRow385 h (RouteRow385Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 386 RouteRow386 h (RouteRow386Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 387 RouteRow387 h (RouteRow387Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 388 RouteRow388 h (RouteRow388Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 389 RouteRow389 h (RouteRow389Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 390 RouteRow390 h (RouteRow390Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 391 RouteRow391 h (RouteRow391Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 392 RouteRow392 h (RouteRow392Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 393 RouteRow393 h (RouteRow393Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 394 RouteRow394 h (RouteRow394Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 395 RouteRow395 h (RouteRow395Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 396 RouteRow396 h (RouteRow396Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 397 RouteRow397 h (RouteRow397Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 398 RouteRow398 h (RouteRow398Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 399 RouteRow399 h (RouteRow399Valid j) rfl
      (by checked_rfl)

theorem rowsPart25 (i : Fin (indexSliceWidth 450 (25 : Fin ((450 + 15) / 16))))
    (j : Fin 450) (h : (indexFromSlice (25 : Fin ((450 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (25 : Fin ((450 + 15) / 16)) i) j := by
  fin_cases i
  · exact indexedRow _ j 400 RouteRow400 h (RouteRow400Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 401 RouteRow401 h (RouteRow401Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 402 RouteRow402 h (RouteRow402Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 403 RouteRow403 h (RouteRow403Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 404 RouteRow404 h (RouteRow404Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 405 RouteRow405 h (RouteRow405Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 406 RouteRow406 h (RouteRow406Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 407 RouteRow407 h (RouteRow407Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 408 RouteRow408 h (RouteRow408Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 409 RouteRow409 h (RouteRow409Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 410 RouteRow410 h (RouteRow410Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 411 RouteRow411 h (RouteRow411Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 412 RouteRow412 h (RouteRow412Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 413 RouteRow413 h (RouteRow413Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 414 RouteRow414 h (RouteRow414Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 415 RouteRow415 h (RouteRow415Valid j) rfl
      (by checked_rfl)

theorem rowsPart26 (i : Fin (indexSliceWidth 450 (26 : Fin ((450 + 15) / 16))))
    (j : Fin 450) (h : (indexFromSlice (26 : Fin ((450 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (26 : Fin ((450 + 15) / 16)) i) j := by
  fin_cases i
  · exact indexedRow _ j 416 RouteRow416 h (RouteRow416Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 417 RouteRow417 h (RouteRow417Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 418 RouteRow418 h (RouteRow418Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 419 RouteRow419 h (RouteRow419Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 420 RouteRow420 h (RouteRow420Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 421 RouteRow421 h (RouteRow421Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 422 RouteRow422 h (RouteRow422Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 423 RouteRow423 h (RouteRow423Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 424 RouteRow424 h (RouteRow424Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 425 RouteRow425 h (RouteRow425Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 426 RouteRow426 h (RouteRow426Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 427 RouteRow427 h (RouteRow427Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 428 RouteRow428 h (RouteRow428Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 429 RouteRow429 h (RouteRow429Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 430 RouteRow430 h (RouteRow430Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 431 RouteRow431 h (RouteRow431Valid j) rfl
      (by checked_rfl)

theorem rowsPart27 (i : Fin (indexSliceWidth 450 (27 : Fin ((450 + 15) / 16))))
    (j : Fin 450) (h : (indexFromSlice (27 : Fin ((450 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (27 : Fin ((450 + 15) / 16)) i) j := by
  fin_cases i
  · exact indexedRow _ j 432 RouteRow432 h (RouteRow432Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 433 RouteRow433 h (RouteRow433Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 434 RouteRow434 h (RouteRow434Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 435 RouteRow435 h (RouteRow435Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 436 RouteRow436 h (RouteRow436Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 437 RouteRow437 h (RouteRow437Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 438 RouteRow438 h (RouteRow438Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 439 RouteRow439 h (RouteRow439Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 440 RouteRow440 h (RouteRow440Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 441 RouteRow441 h (RouteRow441Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 442 RouteRow442 h (RouteRow442Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 443 RouteRow443 h (RouteRow443Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 444 RouteRow444 h (RouteRow444Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 445 RouteRow445 h (RouteRow445Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 446 RouteRow446 h (RouteRow446Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 447 RouteRow447 h (RouteRow447Valid j) rfl
      (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block350

end
