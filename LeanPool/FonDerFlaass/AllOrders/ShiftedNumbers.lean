/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.AllOrders.ShiftedNumbersPart1
public import LeanPool.FonDerFlaass.AllOrders.ShiftedNumbersPart2
public import LeanPool.FonDerFlaass.AllOrders.ShiftedNumbersPart3
public import LeanPool.FonDerFlaass.AllOrders.ShiftedNumbersPart4
public import LeanPool.FonDerFlaass.AllOrders.ShiftedNumbersPart5
public import LeanPool.FonDerFlaass.AllOrders.ShiftedNumbersPart6
public import LeanPool.FonDerFlaass.AllOrders.ShiftedNumbersPart7
public import LeanPool.FonDerFlaass.AllOrders.ShiftedNumbersPart8

/-! # Kernel evaluation of the two finite ranges -/

@[expose] public section

namespace FonDerFlaassV2.ShiftedFinite

theorem checked (s r : ℤ) (hs : s = 1 ∨ s = 2) (hr : 2 ≤ r) (hR : r ≤ 40) :
    checkR s r = true := by
  rcases hs with rfl | rfl
  · by_cases h : r ≤ 24
    · exact checkRange1 r hr h
    by_cases h' : r ≤ 34
    · exact checkRange2 r (by omega) h'
    exact checkRange3 r (by omega) hR
  by_cases h : r ≤ 14
  · exact checkRange4 r hr h
  by_cases h' : r ≤ 22
  · exact checkRange5 r (by omega) h'
  by_cases h'' : r ≤ 29
  · exact checkRange6 r (by omega) h''
  by_cases h''' : r ≤ 35
  · exact checkRange7 r (by omega) h'''
  exact checkRange8 r (by omega) hR

end FonDerFlaassV2.ShiftedFinite
