/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Premises
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Playhouse
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Ink
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.W.Rules

/-! # Provisions for productions -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NSA Growth ScaleSeq

/-- The program `p.toProgram` of the production `p`. -/
@[internal] def pamphlet (p : Hy Production) : Hy Program := ★(p.toProgram)

/-- The proposition that the production `p` has premises, a bit count with `p.bits + 1 = Ejbits 30`,
and is inked. -/
structure Provisions (p : Hy Production) : Prop where
  premises : Premises (sceneOf p)
  bits : ★(p.bits)+1 = Ejbits 30
  ink : ★(p.Inked)

namespace Provisions

variable {p : Hy Production} (h : Provisions p)

/-- The soundstage `⟨_, h.premises.size⟩` built from the size data in the premises. -/
abbrev sound : Soundstage := ⟨_, h.premises.size⟩

include h

theorem privileges : ★(p.toScenery.Privileges) := by
  have a := h.premises.privileges
  standardize with a; exact a

theorem pitch : Pitch.On ★(p.dial) := by
  convert h.premises.pitch using 1
  standardize; rfl

attribute [local implicit_reducible] frameOf sceneOf in
theorem runnable (ready : Oracle.Ready) (v : View) :
    Runnable (frameOf p) v.level logHorizonCore := by
  generalize e : frameOf p = f
  have a : Drum.On ★(f.s) := by
    convert h.pitch.drum using 1
    subst f
    standardize; rfl
  constructor
  · exact ready
  · rw [show ★((f.s.J : ℝ)) = Drum.J from by rw [←a.1]; standardize; rfl]
    exact Drum.age
  · rw [show ★((f.s.M : ℝ)) = Drum.M from by rw [←a.2.2.2.1]; standardize; rfl]
    exact Drum.width
  · rw [show ★(f.s.L) = Drum.L from Eq.trans (by standardize; rfl) a.2.2.2.2.2]
    trop [v.range]
  · rw [show ★((f.s.G : ℝ)) = Drum.G from by rw [←a.2.2.1]; standardize; rfl]
    trop [v.range]
  · constructor
    have := h.sound.light_raw v
    convert v.level.light_mod h.sound.primes using 1
    subst f
    standardize; rfl
  · have : HFinite ★(f.K.V) := by standardize; infer_instance
    rw [testable_iff_card]
    have m : (hcard ★(f.K.V) : ℝˢ) = HFinset.card h.sound.primes * h.sound.k.dg := by
      subst f; standardize
      change ((Nat.card p.retain) : ℝ) = _
      rw [Nat.card_eq_fintype_card,Fintype.card_coe]
      exact_mod_cast p.retain_card
    trop [h.sound.place_capacity]

/-- The playhouse on the production `p` built from the provisions `h`, an oracle readiness and a
delivery `mill`. -/
abbrev playhouse (ready : Oracle.Ready) (mill : FQ.Delivery) : Playhouse where
  p := p
  size := h.premises.size
  runs := h.runnable ready
  width := Eq.le (Eq.trans (by standardize; rfl) h.pitch.width) |>.trans Pitch.offset.2
  pad := Eq.trans (by standardize; rfl) h.premises.pad
  bits := h.bits
  l := Eq.trans (by standardize; rfl) h.pitch.drum.2.1
  L := Eq.trans (by standardize; rfl) h.pitch.drum.2.2.2.2.2
  mill := mill

end Provisions

end OAI.NumberTheory.EllipticRank.Casting
