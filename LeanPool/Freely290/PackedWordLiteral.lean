/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

module

/-! # Packed word literal -/

@[expose] public section
namespace Freely290

/-- Concatenate two binary certificate words, reserving `bits` places for the low word. -/
@[noinline] def packedWordAppend (bits hi lo : Nat) : Nat := (hi <<< bits) ||| lo

end Freely290
