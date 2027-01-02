/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C14.Drum.Basic
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Slot.DepthBasic
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Direct.Length
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C14.Drum.Primitive
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C14.Drum.PrimitiveProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Back.Kit

/-! # Consequences of `DrumAPI` -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C14
open Sheet Coh OAI.NumberTheory.HeckeWeil.AR

namespace Drum.Good

variable {W : Coh} [W.Here]
  {D : Drum W} (h : D.Good) {X : W.G.Back.Cut}
include h

theorem cost_map_up {A w} (x : W.Regular (D.S A w) X)
    {B} (hab : A ≤ B) :
    W.cost (D.S B w) ((D.up A B w).map X) ≤ W.cost (D.S A w) X := by
  have z := x.cost_map_le (h.bundle_S ..) (h.bup_on A B w)
  rw [← up, (h.mono_up hab w).ker, inf_bot_eq, W.cost_bot, zero_add] at z
  exact z

theorem cost_nonneg {B : Box} {w} (hw : B.mass ≤ w)
    (x : W.Regular (D.S B w) X) :
    0 ≤ W.cost (D.S B w) X := by
  have z := x.cost_map_le (h.bundle_T _) (h.bev_on ..)
  rw [← ev, (h.mono_ev hw).ker, inf_bot_eq, W.cost_bot, zero_add] at z
  exact le_trans ((h.regular_map_ev x).cost_nonneg (h.neutral _)) z

theorem mono_lup {p} (hp : p ∈ D.primes) {d} (hd : 0 ≤ d)
    {A B} (hab : A ≤ B) (w) :
    ((W.place p).bredArr d (D.bup A B w)).Mono := by
  rw [← h.cross_of_le hp hd hab]
  exact h.mono_cross hp hd (.of_le hab) w

end Drum.Good
end OAI.NumberTheory.BSD.RADCOM.C14
