/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block350.Rows4.RouteIndex

/-! Check the selected gluing row in route slices 0 through 3. -/

@[expose] public section

noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block350

open EN.Certificate.ReplayGluingRows.Block350 VerifiedFlagAction

theorem rowsPart0 (i : Fin (indexSliceWidth 450 (0 : Fin ((450 + 15) / 16))))
    (j : Fin 450) (h : (indexFromSlice (0 : Fin ((450 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (0 : Fin ((450 + 15) / 16)) i) j := by
  fin_cases i
  · exact indexedRow _ j 0 RouteRow000 h (RouteRow000Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 1 RouteRow001 h (RouteRow001Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 2 RouteRow002 h (RouteRow002Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 3 RouteRow003 h (RouteRow003Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 4 RouteRow004 h (RouteRow004Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 5 RouteRow005 h (RouteRow005Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 6 RouteRow006 h (RouteRow006Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 7 RouteRow007 h (RouteRow007Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 8 RouteRow008 h (RouteRow008Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 9 RouteRow009 h (RouteRow009Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 10 RouteRow010 h (RouteRow010Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 11 RouteRow011 h (RouteRow011Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 12 RouteRow012 h (RouteRow012Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 13 RouteRow013 h (RouteRow013Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 14 RouteRow014 h (RouteRow014Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 15 RouteRow015 h (RouteRow015Valid j) rfl
      (by checked_rfl)

theorem rowsPart1 (i : Fin (indexSliceWidth 450 (1 : Fin ((450 + 15) / 16))))
    (j : Fin 450) (h : (indexFromSlice (1 : Fin ((450 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (1 : Fin ((450 + 15) / 16)) i) j := by
  fin_cases i
  · exact indexedRow _ j 16 RouteRow016 h (RouteRow016Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 17 RouteRow017 h (RouteRow017Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 18 RouteRow018 h (RouteRow018Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 19 RouteRow019 h (RouteRow019Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 20 RouteRow020 h (RouteRow020Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 21 RouteRow021 h (RouteRow021Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 22 RouteRow022 h (RouteRow022Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 23 RouteRow023 h (RouteRow023Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 24 RouteRow024 h (RouteRow024Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 25 RouteRow025 h (RouteRow025Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 26 RouteRow026 h (RouteRow026Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 27 RouteRow027 h (RouteRow027Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 28 RouteRow028 h (RouteRow028Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 29 RouteRow029 h (RouteRow029Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 30 RouteRow030 h (RouteRow030Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 31 RouteRow031 h (RouteRow031Valid j) rfl
      (by checked_rfl)

theorem rowsPart2 (i : Fin (indexSliceWidth 450 (2 : Fin ((450 + 15) / 16))))
    (j : Fin 450) (h : (indexFromSlice (2 : Fin ((450 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (2 : Fin ((450 + 15) / 16)) i) j := by
  fin_cases i
  · exact indexedRow _ j 32 RouteRow032 h (RouteRow032Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 33 RouteRow033 h (RouteRow033Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 34 RouteRow034 h (RouteRow034Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 35 RouteRow035 h (RouteRow035Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 36 RouteRow036 h (RouteRow036Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 37 RouteRow037 h (RouteRow037Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 38 RouteRow038 h (RouteRow038Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 39 RouteRow039 h (RouteRow039Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 40 RouteRow040 h (RouteRow040Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 41 RouteRow041 h (RouteRow041Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 42 RouteRow042 h (RouteRow042Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 43 RouteRow043 h (RouteRow043Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 44 RouteRow044 h (RouteRow044Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 45 RouteRow045 h (RouteRow045Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 46 RouteRow046 h (RouteRow046Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 47 RouteRow047 h (RouteRow047Valid j) rfl
      (by checked_rfl)

theorem rowsPart3 (i : Fin (indexSliceWidth 450 (3 : Fin ((450 + 15) / 16))))
    (j : Fin 450) (h : (indexFromSlice (3 : Fin ((450 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (3 : Fin ((450 + 15) / 16)) i) j := by
  fin_cases i
  · exact indexedRow _ j 48 RouteRow048 h (RouteRow048Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 49 RouteRow049 h (RouteRow049Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 50 RouteRow050 h (RouteRow050Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 51 RouteRow051 h (RouteRow051Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 52 RouteRow052 h (RouteRow052Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 53 RouteRow053 h (RouteRow053Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 54 RouteRow054 h (RouteRow054Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 55 RouteRow055 h (RouteRow055Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 56 RouteRow056 h (RouteRow056Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 57 RouteRow057 h (RouteRow057Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 58 RouteRow058 h (RouteRow058Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 59 RouteRow059 h (RouteRow059Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 60 RouteRow060 h (RouteRow060Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 61 RouteRow061 h (RouteRow061Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 62 RouteRow062 h (RouteRow062Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 63 RouteRow063 h (RouteRow063Valid j) rfl
      (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block350

end
