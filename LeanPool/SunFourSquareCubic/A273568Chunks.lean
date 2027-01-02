/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Strips

/-! # Chunks -/

@[expose] public section

namespace Sun273568.Strips
/-- The chunk data for the chunks construction. -/
def chunk (stop v : Nat) : List Band → Bool
  | [] => v == stop
  | b :: bs => cover v b && chunk stop (v + 3840 * b.1) bs

/-- The chain data used by the chunks argument. -/
inductive Chain : Nat → Prop
  | last {v : Nat} {r : Row} (h : scan r v [] = true) : Chain v
  | more {v stop : Nat} {bs : List Band} (h : chunk stop v bs = true)
      (next : Chain stop) : Chain v

end Sun273568.Strips
