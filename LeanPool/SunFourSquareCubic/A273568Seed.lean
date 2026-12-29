/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Sieve
public import LeanPool.SunFourSquareCubic.A273568EvenTable
public import LeanPool.SunFourSquareCubic.A273568Witnesses

/-! # Seed -/

@[expose] public section

namespace Sun273568.Strips
open Even



/-- The numerical cost parameter for the seed construction. -/
def cost (p : Nat) (two : Bool) : Nat :=
  match p with
  | 7 => if two then 9 else 13
  | 47 => if two then 8 else 13
  | 53 => if two then 9 else 10
  | 61 => if two then 8 else 11
  | 73 => if two then 10 else 11
  | 79 => if two then 9 else 15
  | 83 => if two then 13 else 15
  | 137 => if two then 16 else 48
  | 149 => if two then 12 else 24
  | 181 => if two then 16 else 32
  | 241 => if two then 12 else 48
  | _ => 0

/-- The base data for the seed construction. -/
def base (p : Nat) := bits (fun i => qr p 0 (3840 * i) true) p

/-- The seed data for the seed construction. -/
def seed : Nat → Nat
  | 7 => 104
  | 47 => 136111353015328
  | 53 => 3697175711994156
  | 61 => 1662926210933060154
  | 73 => 9059857384996697084766
  | 79 => 89932533647391829339958
  | 83 => 6760295319107447612563812
  | 137 => 144045494737659012533968429665233398647702
  | 149 => 271771707175801987860979625893642796133580044
  | 181 => 853093000217402084755649413315559247390914181837227460
  | 241 => 30016177603420343060740545131763742310510981104148641778957936818284672
  | _ => 0

theorem seed7 : seed 7 = base 7 := by decide +kernel
theorem seed47 : seed 47 = base 47 := by decide +kernel
theorem seed53 : seed 53 = base 53 := by decide +kernel
theorem seed61 : seed 61 = base 61 := by decide +kernel
theorem seed73 : seed 73 = base 73 := by decide +kernel
theorem seed79 : seed 79 = base 79 := by decide +kernel
theorem seed83 : seed 83 = base 83 := by decide +kernel
theorem seed137 : seed 137 = base 137 := by decide +kernel
theorem seed149 : seed 149 = base 149 := by decide +kernel
theorem seed181 : seed 181 = base 181 := by decide +kernel
theorem seed241 : seed 241 = base 241 := by decide +kernel

theorem seed_ok (p : Nat) (s : Bool) (h : cost p s ≠ 0) : seed p = base p := by
  by_cases e7 : p = 7
  · rw [e7]; exact seed7
  by_cases e47 : p = 47
  · rw [e47]; exact seed47
  by_cases e53 : p = 53
  · rw [e53]; exact seed53
  by_cases e61 : p = 61
  · rw [e61]; exact seed61
  by_cases e73 : p = 73
  · rw [e73]; exact seed73
  by_cases e79 : p = 79
  · rw [e79]; exact seed79
  by_cases e83 : p = 83
  · rw [e83]; exact seed83
  by_cases e137 : p = 137
  · rw [e137]; exact seed137
  by_cases e149 : p = 149
  · rw [e149]; exact seed149
  by_cases e181 : p = 181
  · rw [e181]; exact seed181
  by_cases e241 : p = 241
  · rw [e241]; exact seed241
  simp [cost] at h

end Sun273568.Strips
