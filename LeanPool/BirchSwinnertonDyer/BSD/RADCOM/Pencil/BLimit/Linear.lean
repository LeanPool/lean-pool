/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.BLimit.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Limit.LinearDefs
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Limit.BArr
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Limit.Linear
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Tower.Basic
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-! # Pencil linearity at the limit -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Pen
open Sheet Coh Ultra Filter

variable {ι : Type*} {U : Ultrafilter ι} {W : ι → Coh} {V : Coh}
  [Small.{1} ι] {T : Tower} [T.BasicLaws]
  {L : Ultra U W V} {F : ∀ i, Pen T (W i).C} {G : Pen T V.C}
  {b : HMat ℕ → L.BLink} {D : Set (HMat ℕ)}
  [∀ i, (W i).Linear KB] [V.Linear KB] [L.Linear KB]

theorem BPass.linear (p : BPass L F G G.dom b)
    (h : EvLinear U F G.dom) : G.Linear where
  map_sca hu a := by
    rw [p.tgt hu]
    apply (p.arr hu hu (by rw [sub_self]; exact T.scalar_mem a)).eq_of (.sca _ a)
    filter_upwards [h.map_sca hu a, p.src hu] with i hi e
    rw [hi, e]

theorem BSource.linear [L.BundleLaws] (p : BSource L F D b)
    (S : Finset ℕ) (h : EvLinear U F D) : (blim L F S D b).Linear :=
  BPass.linear (p.bPass S) h

end OAI.NumberTheory.BSD.RADCOM.Pen
