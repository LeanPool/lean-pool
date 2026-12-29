/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19Defs

/-! # Combining verified pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

theorem removed_combine {M : Layer} {x : Vec} {a b : List Cut} {ma mb : Nat}
    (ha : removed M x a = ma) (hb : removed M x b = mb) :
    removed M x (a ++ b) = ma ||| mb :=
  (removed_append M x a b).trans (congrArg₂ (· ||| ·) ha hb)

end Sun273568.Prune19
