/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.FQ.Press.Slab
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.FQ.Commands
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Engine.Syntax

/-! # The letters alphabet of a frame -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine

variable (F : Frame)

/-- A socket kind of a frame: a shape, a bundle of tokens over it and a voice on it. -/
structure SocketKind where
  /-- The shape of the socket kind. -/
  a : Shape F.g
  /-- The bundle of tokens over the shape `a`. -/
  lot : Bundle F.C.tokens a
  /-- The voice on the shape `a`. -/
  r : Voice a

/-- A socket type of a frame: a shape together with a voice on it. -/
structure SocketType where
  /-- The shape of the socket type. -/
  a : Shape F.g
  /-- The voice on the shape `a` of the socket type. -/
  r : Voice a

/-- Engine alphabet before internalization and budgeting. Variables for bundles
with voice; coefficients have cold channel (wire map) and hot (additive map on names).
Sensors are hot commands (per-place test, depths relative to frame depth). -/
abbrev letters : Alphabet where
  Tag := SocketKind F
  Target := SocketType F
  Coef k t := k.a.Hom t.a × (k.r.Band →+ t.r.Band)
  Sensor t := F.Cmd t.r

/-- The modes of a frame, the optional clock vertices `Option F.K.V`. -/
abbrev V := Option F.K.V

variable {F}
variable {a b : Shape F.g}

/-- Pairs of a label of the target's shape and a band of its voice. -/
abbrev Amp (t : (letters F).Target) := t.a.Label × t.r.Band
/-- The target of the letters alphabet with the shape `a` and the standard voice. -/
abbrev port (F : Frame) (a : Shape F.g) : (letters F).Target := ⟨a,.std a⟩
/-- The sensor at `port F a` that is the exact test returning `0`. -/
def eye (F : Frame) (a : Shape F.g) : (letters F).Sensor (port F a) :=
  fun _ => Test.exact 0 id

variable {k : (letters F).Tag} {t : (letters F).Target}

/-- The additive map between labels induced by composing with the homomorphism `f`. -/
abbrev liftHom {g : Grid} {a b : Shape g} (f : a.Hom b) : a.Label →+ b.Label :=
  (f.compLeft _).toAddMonoidHom

@[simp] theorem liftHom_apply {g : Grid} {a b : Shape g} (f : a.Hom b) (x) (i) :
    liftHom f x i = f (x i) := rfl

/-- The additive map sending a coefficient to its amplitude: the first part's label map composed
with the cast, paired with the second part. -/
def amp : (letters F).Coef k t →+ (k.r.Band →+ Amp t) where
  toFun c := ((liftHom c.1).comp k.r.cast).prod c.2
  map_zero' := AddMonoidHom.ext fun _ => rfl
  map_add' _ _ := AddMonoidHom.ext fun _ => rfl

@[simp] theorem amp_apply (c : (letters F).Coef k t) (x) :
    amp c x = (liftHom c.1 (k.r.cast x), c.2 x) := rfl

/-- The wire map between ports induced by `f`, composing it with the first coefficient and applying
`liftHom f` to the second. -/
def route (F : Frame) {a b : Shape F.g} (f : a.Hom b) :
    (letters F).WireMap (port F a) (port F b) := fun _ => {
  toFun c := (f.comp c.1, (liftHom f).comp c.2)
  map_zero' := Prod.ext (LinearMap.ext fun _ => f.map_zero)
    (AddMonoidHom.ext fun _ => (liftHom f).map_zero)
  map_add' _ _ := Prod.ext (LinearMap.ext fun _ => f.map_add ..)
    (AddMonoidHom.ext fun _ => (liftHom f).map_add ..)
}

/-- The additive map on pairs of labels applying `liftHom f` in each coordinate. -/
def wire (F : Frame) {a b : Shape F.g} (f : a.Hom b) :
    Amp (port F a) →+ Amp (port F b) :=
  (liftHom f).prodMap (liftHom f)

/-- Time increment. Cold source start always 0. -/
def δ {α} : Option α → (ℝ →+ ℝ)
  | none => 0
  | some _ => .id _

/-- The hurdle of a mode: `1` for `none` and `F.depth` for any `some` vertex. -/
def hurdle (F : Frame) : V F → ℝ
  | none => 1
  | some _ => F.depth

/-- Interpretation of sensor on expression readings (`Amp`). Cold: tap label
channel, time-independent; hot: voice channel via command. -/
def ping (s : (letters F).Sensor t) (d : ℝ) :
    (v : V F) → Test (F.K.ports v) (Amp t)
  | none => Test.exact 1 Prod.fst
  | some v => ((s v).shift (F.depth + d)).pull Prod.snd

variable (s : (letters F).Sensor t) (v : V F)

@[simp] theorem ping_none (d) : ping s d none = Test.exact 1 Prod.fst := rfl
@[simp] theorem ping_some (d u) :
    ping s d (some u) = ((s u).shift (F.depth + d)).pull Prod.snd := rfl

theorem ping_shift (d e) :
    ping s (d+e) v = (ping s d v).shift (δ v e) := by
  cases v <;> simp [δ, ← Test.pull_shift, add_assoc]

theorem δ_nn {α} (u : Option α) {d} (h : 0 ≤ d) : 0 ≤ δ u d := by cases u <;> simp [δ,h]

theorem ping_mono {d e} (l : d ≤ e) : ping s d v ≤ ping s e v := by
  rw [show e = d+(e-d) by ring,ping_shift]
  exact Test.le_shift _ (δ_nn _ (sub_nonneg.mpr l))

/-- The sensor `s` is valid for the frame `F`. -/
def SensorOk (s : (letters F).Sensor t) := F.Valid s

theorem ok_eye : SensorOk (eye F a) := by
  intro u
  exact ⟨Test.additive_exact _ (.id _), Test.bounded_exact.mpr le_rfl,Qualified.exact⟩

variable {s} {d : ℝ}

theorem SensorOk.additive (h : SensorOk s) : (ping s d v).Additive := by
  cases v
  · exact Test.additive_exact _ (.fst t.a.Label t.r.Band)
  · exact ((h _).1.shift _).pull (.snd t.a.Label t.r.Band)

theorem SensorOk.qualified (h : SensorOk s) :
    Qualified (admits F.book v) (ping s d v) := by
  cases v
  · exact Qualified.exact
  · exact (h _).2.2.shift.pull

theorem SensorOk.bounded (h : SensorOk s) :
    (ping s d v).Bounded (hurdle F v + δ v d) := by
  cases v with
  | none => simp [hurdle,δ]
  | some u =>
    simp [hurdle,δ]
    simpa using (h u).2.1.shift (F.depth+d)

theorem ping_eye_some (u) :
    ping (eye F a) d (some u) = Test.exact (F.depth + d) Prod.snd := by simp [eye]

theorem ping_wire (f : a.Hom b) :
    (ping (eye F b) d v).pull (wire F f) ≤ ping (eye F a) d v := by
  cases v
  · rw [ping_none,ping_none,Test.exact_pull]
    exact Test.exact_le.mpr fun _ _ h => congrArg (liftHom f) (h.eq le_rfl)
  · rw [ping_eye_some,ping_eye_some,Test.exact_pull]
    exact Test.exact_le.mpr fun _ _ h => congrArg (liftHom f) (h.eq le_rfl)

/-- Slabs over the token symbols of the frame `F`. -/
abbrev Material (F : Frame) := Slab F.C.tokens.Sym

/-- The slab for the tag `k` with offset `d`, using the context and band of its lot and voice. -/
@[implicit_reducible] def seed (k : (letters F).Tag) (d : ℝ) : Material F where
  c := k.lot.ctx
  A := k.r.Band
  code := k.r.code
  peel := k.r.cast
  left := k.r.cast_code
  s _ := d
  additive p := by
    refine Test.Additive.pull (Ω := k.a.Label) ?_ k.r.cast
    unfold Ctx.reveals
    apply Test.additive_sum
    intro i _
    exact Test.additive_exact _
      (liftHom ((LinearMap.proj i).comp k.lot.coords.toLinearMap))

/-- Source for key. Starts all at key time (cold: zero instead). -/
@[implicit_reducible] def temper (v : V F) (j : (letters F).Key) : Material F :=
  seed j.tag (δ v j.time)

end OAI.NumberTheory.EllipticRank.Forge
