/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Gallery.Panel
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Rack

/-! # Runs of a playhouse -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi Input.pairShape Input.many sceneOf
    frameOf

/-- One Playhouse, with view (precision) and rack (solo/chorus) selected. -/
structure Run extends Playhouse where
  /-- The selected view, which sets the precision of the run. -/
  v : View
  /-- The selected rack, distinguishing solo from chorus. -/
  r : Rack

namespace Run
variable (z : Run)

/-- The showing `z.showing z.v` of the run `z`. -/
abbrev view := z.showing z.v
/-- The level `z.v.level` of the view of the run `z`. -/
abbrev G := z.v.level
/-- The raw data `z.raw z.v` of the view of the run `z`. -/
abbrev cfg := z.raw z.v
/-- The input `z.input z.v` of the view of the run `z`. -/
abbrev feed := z.input z.v
/-- The fuel `z.fuel z.v` of the view of the run `z`. -/
abbrev press := z.fuel z.v
/-- The chassis `z.chassis z.v z.r` of the run `z`. -/
abbrev base := z.chassis z.v z.r
/-- The grid motor `z.gridMotor z.v z.r` of the run `z`. -/
abbrev motor := z.gridMotor z.v z.r
/-- The component `C` of the base chassis `z.base`. -/
abbrev C := z.base.C
/-- The component `H` of the base chassis `z.base`. -/
abbrev H := z.base.H

/-- Full tape wire. -/
abbrev String := z.wire z.v z.r

/-- The type of ore `z.feed.Ore` of the feed. -/
abbrev Pool := z.feed.Ore
/-- The type of registers `z.feed.Reg` of the feed. -/
abbrev Reg := z.feed.Reg
/-- The type of arrows `z.feed.sig.Arr` of the feed signature. -/
abbrev Via := z.feed.sig.Arr

theorem piPresent (z : Playhouse) (v : View) :
    ★[P := z.p,W := (z.wire v .big).val,T := Chorus](
      ∃ _ : Finite T, W = Shape.pi (fun _ : T => P.Rim)) := by
  change ★[P := z.p,W := ((z.input v).many fun _ : Chorus => z.rawWire v).val,T := Chorus](
      ∃ _ : Finite T, W = Shape.pi (fun _ : T => P.Rim))
  std_named [pu := (z.input v).packs (fun _ : Chorus => z.rawWire v)]
  exact pu

/-- The panel on the wire of the playhouse at view `v` and rack `r`: the solo panel in the solo case
and a pi panel over `Chorus` in the big case. -/
abbrev thePanel (z : Playhouse) (v : View) : (r : Rack) →
    ★[P := z.p,W := (z.wire v r).val](P.Panel W)
  | .solo => ℙᵖ(P.soloPanel)
  | .big => ★[P := z.p,T := Chorus,h := piPresent z v](
    letI := h.choose; h.choose_spec.symm ▸ P.piPanel T)

/-- The panel of the run on its string wire, namely `thePanel z.toPlayhouse z.v z.r`. -/
abbrev panel : ★[P := z.p,W := z.String.val](P.Panel W) :=
  thePanel z.toPlayhouse z.v z.r

open Lean in
/-- Like `ℙᵖ(...)`, also naming S (String) and F (panel). -/
scoped macro:max "ℙᶠ(" t:term ")" : term => do
  let z := mkIdent `z
  `(★[$(mkIdent `P) := ($z).p, $(mkIdent `S) := ($z).String.val, $(mkIdent `F) := ($z).panel]($t))

/-- Like pstd, also naming S and F. -/
scoped syntax &"gstd" (" with" (ppSpace colGt ident)+)? : tactic
open Lean in
macro_rules
| `(tactic| gstd $[with $hs:ident*]?) => do
  let z := Lean.mkIdent `z
  `(tactic| std_named [$(mkIdent `P) := ($z).p, $(mkIdent `S) := ($z).String.val,
      $(mkIdent `F) := ($z).panel] $[with $hs*]?)

/-- The object of voices `F.T` of the run. -/
@[internal] def Voices : NSA.Obj.{0} := ℙᶠ(F.T)

instance : HFinite z.Voices := by gstd; infer_instance

/-- The cardinality `hcard z.Voices` of the voices, as a nonstandard real. -/
@[internal] def strings : ℝˢ := hcard z.Voices

lemma strings_solo (x : Playhouse) (v) :
    (Run.mk x v .solo).strings = 1 := by
  standardize; change (Nat.card Unit : ℝ) = _; simp

lemma strings_big (x : Playhouse) (v) :
    (Run.mk x v .big).strings = Ej 12 := by
  rw [←EjN_cast]
  std_named [pu := piPresent x v]
  rcases pu with ⟨_,rfl⟩
  simp

lemma strings_spec :
    1 ≤ z.strings ∧ z.strings ≤ Ej 12 ∧ z.G.Mod z.strings := by
  obtain ⟨x,v,_|_⟩ := z
  · rw [strings_solo]; trop
  · rw [strings_big]; change _ ∧ _ ∧ v.level.Mod _; trop [v.range]

instance : z.G.Small z.Voices := .of_mod z.strings_spec.2.2

lemma unit : z.base.unit = z.G.res z.strings := by
  obtain ⟨x,v,_|_⟩ := z
  · rw [strings_solo,Scale.res_one]
  · rw [strings_big]

lemma unit_pos : 0 < z.base.unit := by
  rw [z.unit]
  rtrop [z.strings_spec]

lemma gaugeVol : z.feed.sz z.String = z.strings * z.view.width := by
  gstd
  have h : S.vol = (Shape.pi fun _ : F.T => P.Rim).vol :=
    Shape.vol_eq_of_iso F.read
  rw [h, Shape.vol_pi,P.raw_vol,Gate.FSum.const]

lemma panel_strut (M : z.cfg.intGrid) :
    z.motor.strut M = (ℙᶠ(F.strut M) : z.Via z.String z.String) := by
  obtain ⟨x,v,_|_⟩ := z
  · standardize; apply LinearMap.ext; intro; rfl
  · change Knobs.block (fun _ : Chorus => x.strut v M) = _
    dsimp +instances only [HX.Knobs.block, HX.Knobs.Arr.comp, HX.Knobs.pi, HX.Knobs.tuple,
      HX.Knobs.eval, Run.String, Playhouse.wire]
    std_named [pu := (x.input v).packs (fun _ : Chorus => x.rawWire v)]
    rcases pu with ⟨_,rfl⟩
    apply LinearMap.ext; intro; simp; rfl

end Run

end OAI.NumberTheory.EllipticRank.Casting
