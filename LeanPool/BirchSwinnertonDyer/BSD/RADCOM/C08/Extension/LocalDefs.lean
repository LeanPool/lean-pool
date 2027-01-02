/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Limit.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slice.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.SpecArrow.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Slice.TensorDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Endpt.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-!
# Local endpoint comparison: definitions
-/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Renew
open Sheet Coh Filter

variable {ι : Type*} [Small.{1} ι] {U : Ultrafilter ι}
variable {W D : Coh} {L : Ultra U (fun _ => W) D}

/-- Input for local endpoint comparison between the links `a` and `b`.

Their terms present two slices on a common ambient bundle, with
close endpoints; link identifications to a common generic target
aligned. For `a` we allow an arrow `e` which reduces to local iso.
See `LocalMatch.spec`, `LocalMatch.cross`.
-/
structure LocalMatch (v : W.Place) (d : ℝ) (a b : L.BLink) (x y : ι → W.C.Slice)
    (e : ι → W.C.Arr) (l : L.g.UPLink) : Prop where
  sat_x : ∀ᶠ i in U, W.Sat (x i)
  sat_y : ∀ᶠ i in U, W.Sat (y i)
  host : ∀ᶠ i in U, (x i).host = (y i).host
  src : ∀ᶠ i in U, b.src i = (y i).obj
  on : ∀ᶠ i in U, e i :ₒ a.src i ⟶ (x i).obj
  iso : ∀ᶠ i in U, (v.redArr d (e i)).Iso
  pass : a.g.Arr l (fun i => W.η.arr (e i)) (D.η.ob a.tgt).id
  align : Endpt.Align l (fun i => W.η.slice (x i)) b.g (fun i => W.η.slice (y i))

end OAI.NumberTheory.BSD.RADCOM.Renew
