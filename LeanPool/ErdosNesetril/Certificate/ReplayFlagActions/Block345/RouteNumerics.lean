/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block345.RouteNumerics.CoordinateData
import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block345.RouteNumerics.Pages0000To0063
import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block345.RouteNumerics.Pages0064To0127
import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block345.RouteNumerics.Pages0128To0191
import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block345.RouteNumerics.Pages0192To0255
import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block345.RouteNumerics.Pages0256To0319
import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block345.RouteNumerics.Pages0320To0383
import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block345.RouteNumerics.Pages0384To0447
import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block345.RouteNumerics.Pages0448To0511
import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block345.RouteNumerics.Pages0512To0575
import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block345.RouteNumerics.Pages0576To0639
import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block345.RouteNumerics.Pages0640To0703
import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block345.RouteNumerics.Pages0704To0767
import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block345.RouteNumerics.Pages0768To0831
import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block345.RouteNumerics.Pages0832To0895
import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block345.RouteNumerics.Pages0896To0959
import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block345.RouteNumerics.Pages0960To1023
import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block345.RouteNumerics.Pages1024To1039

/-! Verify the indexed numerical coordinate lookup for block 345. -/

@[expose] public section

namespace EN.Certificate.ReplayFlagActions.Block345

theorem coordinatePage_table : (List.range 1040).map coordinatePage = numericPages.toList := by
  have split0 : List.range' 0 1040 =
      List.range' 0 64 ++ List.range' 64 976 :=
    (List.range'_append_1 (s := 0) (m := 64) (n := 976)).symm
  have split64 : List.range' 64 976 =
      List.range' 64 64 ++ List.range' 128 912 :=
    (List.range'_append_1 (s := 64) (m := 64) (n := 912)).symm
  have split128 : List.range' 128 912 =
      List.range' 128 64 ++ List.range' 192 848 :=
    (List.range'_append_1 (s := 128) (m := 64) (n := 848)).symm
  have split192 : List.range' 192 848 =
      List.range' 192 64 ++ List.range' 256 784 :=
    (List.range'_append_1 (s := 192) (m := 64) (n := 784)).symm
  have split256 : List.range' 256 784 =
      List.range' 256 64 ++ List.range' 320 720 :=
    (List.range'_append_1 (s := 256) (m := 64) (n := 720)).symm
  have split320 : List.range' 320 720 =
      List.range' 320 64 ++ List.range' 384 656 :=
    (List.range'_append_1 (s := 320) (m := 64) (n := 656)).symm
  have split384 : List.range' 384 656 =
      List.range' 384 64 ++ List.range' 448 592 :=
    (List.range'_append_1 (s := 384) (m := 64) (n := 592)).symm
  have split448 : List.range' 448 592 =
      List.range' 448 64 ++ List.range' 512 528 :=
    (List.range'_append_1 (s := 448) (m := 64) (n := 528)).symm
  have split512 : List.range' 512 528 =
      List.range' 512 64 ++ List.range' 576 464 :=
    (List.range'_append_1 (s := 512) (m := 64) (n := 464)).symm
  have split576 : List.range' 576 464 =
      List.range' 576 64 ++ List.range' 640 400 :=
    (List.range'_append_1 (s := 576) (m := 64) (n := 400)).symm
  have split640 : List.range' 640 400 =
      List.range' 640 64 ++ List.range' 704 336 :=
    (List.range'_append_1 (s := 640) (m := 64) (n := 336)).symm
  have split704 : List.range' 704 336 =
      List.range' 704 64 ++ List.range' 768 272 :=
    (List.range'_append_1 (s := 704) (m := 64) (n := 272)).symm
  have split768 : List.range' 768 272 =
      List.range' 768 64 ++ List.range' 832 208 :=
    (List.range'_append_1 (s := 768) (m := 64) (n := 208)).symm
  have split832 : List.range' 832 208 =
      List.range' 832 64 ++ List.range' 896 144 :=
    (List.range'_append_1 (s := 832) (m := 64) (n := 144)).symm
  have split896 : List.range' 896 144 =
      List.range' 896 64 ++ List.range' 960 80 :=
    (List.range'_append_1 (s := 896) (m := 64) (n := 80)).symm
  have split960 : List.range' 960 80 =
      List.range' 960 64 ++ List.range' 1024 16 :=
    (List.range'_append_1 (s := 960) (m := 64) (n := 16)).symm
  simp only [List.range_eq_range', split0, split64, split128, split192, split256, split320,
    split384, split448, split512, split576, split640, split704, split768, split832, split896,
    split960, List.map_append, coordinatePageRange0, coordinatePageRange64,
    coordinatePageRange128, coordinatePageRange192, coordinatePageRange256,
    coordinatePageRange320, coordinatePageRange384, coordinatePageRange448,
    coordinatePageRange512, coordinatePageRange576, coordinatePageRange640,
    coordinatePageRange704, coordinatePageRange768, coordinatePageRange832,
    coordinatePageRange896, coordinatePageRange960, coordinatePageRange1024, numericPages,
    numericPageGroups,
    Array.toList_flatten, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil]

/-- Look up the array of representative coordinates for a given page. -/
def coordinateLookup (q : ℕ) : Option (Array (ℕ × ℕ)) :=
  if q < 1040 then some (coordinatePage q) else none

theorem coordinateLookup_eq (q : ℕ) : numericPages[q]? = coordinateLookup q := by
  have h := congrArg (fun xs => xs[q]?) coordinatePage_table
  simp only [List.getElem?_map, Array.getElem?_toList] at h
  unfold coordinateLookup
  by_cases hi : q < 1040
  · rw [List.getElem?_range hi] at h
    exact h.symm.trans (by rw [ite_eq_left hi]; rfl)
  · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hi)] at h
    exact h.symm.trans (by rw [ite_eq_right hi]; rfl)

end EN.Certificate.ReplayFlagActions.Block345
