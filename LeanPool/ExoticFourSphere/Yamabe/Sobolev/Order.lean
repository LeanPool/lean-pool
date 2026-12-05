/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

namespace ExoticFourSphere

/-!
The global Sobolev estimates use orders of at least sixteen.
-/

public section
namespace Yamabe.Sobolev

/-- The high order with `bound`. -/
class HighOrder (m : Nat) : Prop where
  bound : 16 ≤ m

theorem high_order (m : Nat) [inst : HighOrder m] : 16 ≤ m := inst.bound

instance (m k : Nat) [HighOrder m] : HighOrder (m + k) where
  bound := Nat.le_trans (high_order m) (Nat.le_add_right ..)

instance (priority := low) (m : Nat) [HighOrder m] : HighOrder m.succ :=
    inferInstanceAs (HighOrder (m + 1))

instance (m : Nat) : HighOrder (m + 16) := ⟨Nat.le_add_left ..⟩

end Yamabe.Sobolev

end

end ExoticFourSphere
