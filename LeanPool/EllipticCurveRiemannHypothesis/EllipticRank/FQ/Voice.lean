/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.FQ.Ore

/-! # Voices on shapes -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FQ
open Gems OAI.NumberTheory.RankCircuits NSA HX Growth

open Flow

/-- Integral (or other) side signal. Its recoding recovers
the shape label. Encoding need not be additive, but decoding (`cast`) must. -/
structure Voice {g : Grid} (a : Shape g) where
  /-- The additive group in which the side signal takes values. -/
  Band : Type
  [group : AddCommGroup Band]
  /-- The encoding of shape labels into the band, not necessarily additive. -/
  code : a.Label → Band
  /-- The additive decoding from the band back to labels, recovering every encoded label. -/
  cast : Band →+ a.Label
  cast_code (v) : cast (code v) = v

attribute [instance] Voice.group

variable {g : Grid} {a b : Shape g}

namespace Voice

/-- The standard voice on the shape `a`, with band `a.Label` and identity code and cast. -/
abbrev std (a : Shape g) : Voice a where
  Band := a.Label
  code v := v
  cast := .id _
  cast_code _ := rfl

/-- The product voice of `r` and `s`, with band `r.Band × s.Band` and componentwise code and cast.
-/
abbrev prod (r : Voice a) (s : Voice b) : Voice (a.prod b) where
  Band := r.Band × s.Band
  code v := (r.code (fun j => (v j).1), s.code (fun j => (v j).2))
  cast := {
    toFun x j := (r.cast x.1 j, s.cast x.2 j)
    map_zero' := by funext j; simp
    map_add' x y := by funext j; simp }
  cast_code v := by funext j; simp [cast_code]

end Voice

namespace Frame

variable (F : Frame) {a b : Shape F.g}

/-- Reader on difference of voices (to test admissibility). -/
def joint (x : Bundle F.C a) (r : Voice a) : Oracle.Reader :=
  F.reader.fresh ⟨x.ctx.prod x.ctx, none, 0, Test.exact 1 (fun u => r.code u.1 - r.code u.2)⟩

/-- Commands of a voice: for each clock vertex `v`, a test on `F.K.hot v` with values in the band.
-/
abbrev Cmd (r : Voice a) := (v : F.K.V) → Test (F.K.hot v) r.Band

/-- Eligible tests (to be imposed in hot reduction). Depths relative to
reduction depth: relative `0` means full depth. -/
def Valid {r : Voice a} (t : F.Cmd r) :=
  ∀ v, (t v).Additive ∧ (t v).Bounded 0 ∧ Qualified (F.book v) (t v)

/-- Exact tap on label via wiring. -/
def tap (r : Voice a) (f : a.Hom b) : F.Cmd r :=
  fun _ => Test.exact 0 (fun x j => f (r.cast x j))

open Classical in
/-- Tap at just some of the places. -/
def blind (r : Voice a) (mask : F.K.V → Prop) : F.Cmd r :=
  fun v => if mask v then Test.exact 0 r.cast else 0

/-- Joint command. -/
def stereo {r : Voice a} {s : Voice b} (t : F.Cmd r) (u : F.Cmd s) : F.Cmd (r.prod s) :=
  fun v => (t v).pull (X := (r.prod s).Band) Prod.fst + (u v).pull (X := (r.prod s).Band) Prod.snd

/-- Query to price a command on a primitive bundle. -/
def beam (x : Bundle F.C a) {r : Voice a} (t : F.Cmd r) (v : F.K.V) :
    Query F.C.Sym F.K :=
  ⟨x.ctx, some v, 0, ((t v).shift F.depth).pull r.code⟩

/-- Total grouped charge. -/
def meter (p : F.Label) (x : Bundle F.C a) {r : Voice a} (t : F.Cmd r) : Oracle.Reader :=
  fun w => ∑ v ∈ F.group p, F.K.wt v * F.reader.fresh (F.beam x t v) w

end Frame

attribute [local implicit_reducible] Knobs.prod

namespace Input
variable (z : Input) {a b : z.Reg}

/-- The internal object of voices on the register `a`. -/
@[internal] def Voices (a : z.Reg) : NSA.Obj.{1} := ★[a := a.val](Voice a)

/-- The product voice of `r` and `s`, on the paired register. -/
@[internal] def prodVoice (r : z.Voices a) (s : z.Voices b) : z.Voices (z.pair a b) :=
  (★(r.prod s) : z.Voices ⟨z.pairShape a.val b.val, (z.pair a b).property⟩)

/-- The internal object of commands of the voice `r`. -/
@[internal] def Cmd (r : z.Voices a) : NSA.Obj.{1} := ★[F := z.f](F.Cmd r)

variable {r : z.Voices a}
instance : Zero (z.Cmd r) := ⟨★(0)⟩
instance : Add (z.Cmd r) := ⟨fun t u => ★(t + u)⟩

/-- The command `t` is valid for the frame. -/
@[internal] def Valid (t : z.Cmd r) := ★[F := z.f](F.Valid t)

/-- Lower command depths. -/
@[internal] def waitCmd (t : z.Cmd r) (d : ℝˢ) : z.Cmd r :=
  ★(fun v => (t v).shift (-d))

attribute [local implicit_reducible] Input.pairShape in
/-- The command on the product voice `z.prodVoice r s` obtained by pairing `t` and `u`. -/
@[internal] def stereo {s : z.Voices b} (t : z.Cmd r) (u : z.Cmd s) :
    z.Cmd (z.prodVoice r s) :=
  ★[F := z.f](F.stereo t u)

/-- The command with voice `r` that taps along the map `f`. -/
@[internal] def tap (r : z.Voices a) (f : z.Map a b) : z.Cmd r := ★[F := z.f](F.tap r f)
/-- The command with voice `r` that applies blinding with the predicate `mask`. -/
@[internal] def blind (r : z.Voices a) (mask : IPred z.loc) : z.Cmd r :=
  ★[F := z.f](F.blind r mask)

/-- The negation of the predicate `mask` on `z.loc`. -/
@[internal] def flip (mask : IPred z.loc) : IPred z.loc := ★(fun v => ¬ mask v)

/-- The oracle read that meters the ore `x` with the command `t` at `p`. -/
@[internal] def meter (p : z.P) (x : z.Ore a) (t : z.Cmd r) : Oracle.Read :=
  ★[F := z.f](F.meter p x t)

/-- The joint oracle read of the ore `x` and the voices `r`. -/
@[internal] def joint (x : z.Ore a) (r : z.Voices a) : Oracle.Read :=
  ★[F := z.f](F.joint x r)

/-- Eligible voice on a fine bundle: the signed self-sum has
entropy no more than that of the bundle. Must hold across oracle
variations in order to allow simultaneous presentations. -/
def Clear (x : z.Ore a) (r : z.Voices a) :=
  z.Fine x ∧ ∀ ω : Oracle.Eye, ω.eval (z.joint x r) ≤ₐ[z.G.v] z.normOre x

end Input
end OAI.NumberTheory.EllipticRank.FQ
