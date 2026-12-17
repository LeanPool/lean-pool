/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Information.Search

/-! # Kernel evaluation of the derivative bounds at squared row cap 11/4 -/

public section
namespace Lieb.Information

set_option Elab.async false

theorem part0 : chunk (11/4) 1 64 = 301208566 := by decide +kernel

theorem part1 : chunk (11/4) 65 64 = 809008217 := by decide +kernel

theorem part2 : chunk (11/4) 129 64 = 1134740530 := by decide +kernel

theorem part3 : chunk (11/4) 193 64 = 1189237860 := by decide +kernel

theorem part4 : chunk (11/4) 257 64 = 1072827483 := by decide +kernel

theorem part5 : chunk (11/4) 321 64 = 935219173 := by decide +kernel

theorem part6 : chunk (11/4) 385 64 = 801354187 := by decide +kernel

theorem part7 : chunk (11/4) 449 64 = 679638639 := by decide +kernel

theorem part8 : chunk (11/4) 513 64 = 556688970 := by decide +kernel

theorem part9 : chunk (11/4) 577 62 = 341086710 := by decide +kernel

end Lieb.Information
