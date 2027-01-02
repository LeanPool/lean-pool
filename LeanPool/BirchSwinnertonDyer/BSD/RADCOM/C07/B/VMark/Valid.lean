/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.B.VMark.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Packet.Full

/-!
# Lawful vertical markers

A vertical marker includes both a packet system and a pencil;
we combine laws on both and their compatibility as follows.

* Valid: full with multiplier c and grid bound K,
  with PD marker pencil compatible on diagonal widths
  (including generic detection);
* Local: valid with packet detection also on reductions;
* Strong: local, additionally wider compatibility.

Before rotation we use all three (Strong).
After rotation we only use Valid.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.VMark
variable {T : Tower} {h : Color} {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P]
variable (v : VMark T h W P) (s : Finset ℕ) (c K : ℝ)

/-- A vertical marker with compatible actions whose packet system is full with constants `c`, `K`.
-/
structure Valid : Prop extends v.Actions s where
  full : v.q.Full s c K

/-- A valid vertical marker that also satisfies the `Spec` conditions on reductions. -/
structure Local : Prop extends v.Valid s c K, v.Spec s

/-- A local vertical marker that also satisfies the `Wide` compatibility. -/
structure Strong : Prop extends v.Local s c K, v.Wide s

variable {v s c K}

theorem Valid.y_eq (hv : v.Valid s c K) : v.y = s := hv.pd.supp

end OAI.NumberTheory.BSD.RADCOM.VMark
