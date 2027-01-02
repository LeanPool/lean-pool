/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Rack
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Rebase.Contract

/-! # Showpieces -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open scoped OAI.NumberTheory.EllipticRank.FQ
open OAI.NumberTheory.RankCircuits Square

open NSA HX Growth ScaleSeq

instance (v : View) : v.level.Small Quota :=
  Scale.small_hFin (by trop [v.range])
instance : View.high.level.Small Quota :=
  Scale.small_hFin (by trop)
instance : View.mid.level.Small Quota :=
  Scale.small_hFin (by trop)

/-- Grid action estimate. -/
structure ScopeLaw {t : Sheets true} (g : GridMotor t.toChassis) : Prop where
  image_strut {M x y u} :
    t.Scoped u (t.gloss M) → t.Width x → t.Width y → x + u/t.n ≤ₐ[t.sharp.v] y →
    (t.v x).image (g.strut M) ≤ t.v y

/-- The grid action on `t` extending the grid motor `g`, with trivial denominator image and strut
image taken from the scope law `a`. -/
abbrev ScopeLaw.action {t : Sheets true} {g : GridMotor t.toChassis} (a : ScopeLaw (t := t) g) :
    GridAction t where
  toGridMotor := g
  den_img _ := by
    change (⊥ : t.C.Zone t.w).image _ ≤ ⊥
    simp
  image_strut := a.image_strut

/-- Raw result, core data for Plates and grid action in both views,
both racks. -/
structure Showpiece (z : Playhouse) where
  /-- For each `v` and `r`, a `Liner` structure on the chassis `z.chassis v r`. -/
  liner v r : Liner true (z.chassis v r)
  /-- For each `v` and `r`, a `Printing` structure on the chassis `z.chassis v r` equipped with its
  liner. -/
  printing v r : Printing ⟨z.chassis v r, liner v r⟩
  scope v r : ScopeLaw (t := ⟨z.chassis v r, liner v r⟩) (z.gridMotor v r)
  pages' v r : Pages ⟨⟨z.chassis v r, liner v r⟩, printing v r⟩
  plus' v r : PlusPage ⟨⟨z.chassis v r, liner v r⟩, printing v r⟩

namespace Showpiece

variable {z : Playhouse} (b : Showpiece z) (v : View) (r : Rack)

/-- The plates with sheets `⟨z.chassis v r, b.liner v r⟩` and printing `b.printing v r`. -/
abbrev plates : Plates true :=
  ⟨⟨z.chassis v r, b.liner v r⟩, b.printing v r⟩

-- Prevent discrimination tree from indexing settings projections.
instance pages : Pages ⟨no_index ((b.plates v r).toSheets), b.printing v r⟩ := b.pages' v r

instance plus : PlusPage ⟨no_index ((b.plates v r).toSheets), b.printing v r⟩ := b.plus' v r

/-- The grid action of the sheets of `b.plates v r`, given by the scope law `b.scope v r`. -/
abbrev grid : GridAction (b.plates v r).toSheets :=
  (b.scope v r).action

/-- The proposition that the grid actions have canopies of size `StageSize.rolls`, the plates have
sales, and the mid and big plates are watered. -/
structure Ready : Prop where
  canopy v r : Canopy (b.grid v r) StageSize.rolls
  sale v r : (b.plates v r).Sale
  watered : Watered (b.plates .mid .big)

example : Legal (b.plates v r).v := by legal
example : Legal (b.plates .mid .big).v := by legal
example : Pages (b.plates v r) := inferInstance
example : Pages (b.plates .high .solo) := inferInstance
example : Legal (@Plates.bill _ (b.plates .high .big) Quota inferInstance) := by legal

end Showpiece
end OAI.NumberTheory.EllipticRank.Casting
