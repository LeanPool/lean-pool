/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Core
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.NeutralTensor
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Core.ActionDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C09.Matrix.SpreadVol
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Qry.Kit
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Extras
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Rectangle
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Length.Product
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-! # Rooms: realization data for a core action and sky -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open C09 Sheet

/-- The data of a realization system: core action, sky, fees and tolls, and the plugs, retaggings,
exits, atoms and queries in `W`. -/
structure Room (W : Coh) [W.Core] (G : QGroup) (a : ℕ) where
  /-- The core action of the room. -/
  Φ : CoreAction W G
  /-- The numerical volume theory of the room. -/
  sky : Sky G a
  pos : 0 < a
  /-- An embedding of the natural numbers into the reals, supplying extra colors. -/
  extra : ℕ ↪ ℝ
  /-- The fee functions of the room. -/
  fees : Fees
  /-- The real toll for each `NW` index and pulse. -/
  toll : NW → Pulse → ℝ
  /-- The plug object for each index, hue and plug. -/
  plug : NW → Hue → Plug → W.N.Ob
  /-- The retagging arrow of a plug between two hues. -/
  retag : NW → Hue → Hue → Plug → W.N.Arr
  /-- The exit arrow between two plugs at a given hue. -/
  exit : NW → Hue → Plug → Plug → W.N.Arr
  /-- The neutral cut of an atom placed by an injection of anchors. -/
  atom {I : Type} [Fintype I] : NW → (I ↪ ℕ) → Atom I → W.N.Cut
  /-- The passive cut determined by the numerical data and a packet. -/
  passive : NW → ℕ → ℕ → ℝ → ℝ → Packet → W.N.Cut
  /-- The query cut in `W` for a placed atom and a pulse per anchor. -/
  query {I : Type} [Fintype I] : NW → (I ↪ ℕ) → Atom I → (I → Pulse) → W.G.Cut

namespace Room
variable {W : Coh} [W.Core] {G : QGroup} {a : ℕ}
variable (r : Room W G a)

/-- Total fees for queries. -/
def due {I : Type} [Fintype I] (x : NW) (p : I → Pulse) : ℝ :=
  ∑ i, r.toll x (p i)

/-- Kit in neutral sheet at one index. -/
@[instance_reducible] def kit (x : NW) : Kit where
  toFees := r.fees
  a := a
  pos := r.pos
  N := W.N
  rk_mul := Ob.rk_mul
  rk_one := Ob.rk_one
  extra := r.extra
  plug := r.plug x
  retag := r.retag x
  exit := r.exit x
  atom := r.atom x
  passive := r.passive x
  vol := r.sky.spreadVol

/-- Kit in UP neutral sheet. -/
@[instance_reducible] def limit : Kit where
  toFees := r.fees
  a := a
  pos := r.pos
  N := UP NW.ul (fun _ => W.N)
  rk_mul := Ob.rk_mul
  rk_one := Ob.rk_one
  extra := r.extra
  plug c p := UP.ob NW.ul (fun x => (r.kit x).plug c p)
  retag c d p := UP.arr NW.ul (fun x => (r.kit x).retag c d p)
  exit c p q := UP.arr NW.ul (fun x => (r.kit x).exit c p q)
  atom t A := UP.cut NW.ul (fun x => (r.kit x).atom t A)
  passive k l b b' p := UP.cut NW.ul (fun x => (r.kit x).passive k l b b' p)
  vol := r.sky.spreadVol

end Room
end OAI.NumberTheory.BSD.RADCOM.C10
