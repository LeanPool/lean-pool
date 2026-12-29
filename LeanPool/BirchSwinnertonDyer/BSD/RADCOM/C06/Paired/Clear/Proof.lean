/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Paired.Clear.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Core
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Sat.ReturnTheory

import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Paired.Clear.Scale
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Paired.Clear.Frame
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Sat.Neutral
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Limit.Linear
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Push
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Length.Map
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Limit.Assembly
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Limit.DiagProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Sat.Return
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Steps
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Sat.ReturnTheory.Consequences
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Core.Consequences

/-! Returning the pens of a clearing family. -/

namespace OAI.NumberTheory.BSD.RADCOM.Paired

open Coh Sheet

public instance proveClearTheory
:
    ClearTheory where
  shows {W} _ _ _ _ _ _ {T} _ {U} _ _r _S _D _F _X h := by
    apply h.shows_of_one
    intro F X c
    obtain ⟨V, _, ⟨L⟩⟩ := Limit.Theory.exists_limit U (fun _ => W)
    obtain ⟨_, _⟩ := L.toUltra.exists_linear KB
    obtain ⟨G, g, s, d, t⟩ := c.limit L.toUltra
    obtain ⟨_, _, _, _, r, hr⟩ := ReturnTheory.returns L L.const (W.near_linear KB)
    refine ⟨G.push r.n, ⟨g.ex.pushT _, g.linear.pushT _, g.nonempty⟩, s, d, ?_⟩
    intro u hu
    rw [Pen.push_obj, r.n.rk_ob (r.n.dom_all _)]
    simpa using t u hu

end OAI.NumberTheory.BSD.RADCOM.Paired
