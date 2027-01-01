/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Torque.Ink.Over
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Torque.Ink.Stock

/-! # Shots: depth-controlled engravings at packet primes -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA Growth Square Curve Bundle HX HX.Obj
open Tally

open VF Square Igneous Freeze ScaleSeq Pas Assembly
open scoped Square.CastFees

variable {z : Archive} {s : Slot}

namespace Ink

variable {p : HPrime}

attribute [local trop_trigger hintCast] hintCast_hnatCast

/-- Depth i(p). -/
@[internal] def depth (z : Archive) (s : Slot) (p : HPrime) : ℕˢ :=
  hnceil ((z.main.n : ℝˢ) * (s.a / p.num / hsqrt (hsqrt packetLog)))

/-- Fare per unit s.a. -/
@[internal,trop_unfold] def tick (z : Archive) (s : Slot) (p : HPrime) : ℝˢ :=
  z.main.fare p (depth z s p) / s.a

/-- Conditions making prime `p` usable at slot `s`: readiness, `p` in the packet, two-sided bounds
on `depth / n`, and `z.main.Has p`. -/
structure Shot (z : Archive) (s : Slot) (p : HPrime) : Prop where
  ready : Ready s
  large : InPacket p
  rounds : s.a / p.num / hsqrt (hsqrt packetLog)
    ≤ (depth z s p : ℝˢ) / z.main.n ∧
    (depth z s p : ℝˢ) / z.main.n ≤ 2 * (s.a / p.num / hsqrt (hsqrt packetLog))
  has : z.main.Has p

theorem shot (z : Archive) (r : Ready s) (m : InPacket p) : Shot z s p := by
  refine ⟨r,m,?_,?_⟩
  · unfold depth; xtrop +cash
  · exact (z.main_primes p).mpr (by trop)

lemma Shot.bounds (h : Shot z s p) :
    let f := z.main.fare p (depth z s p)
    0 < f ∧ 1 ≼ₐ[pin.v] f ∧ gS.Tiny f := by
  trop only [h.ready.1, h.large, h.rounds]

lemma Shot.vault (h : Shot z s p) :
    z.main.Vaulted pin s p (depth z s p) := by
  have hs : s.Good pin := by trop only [h.ready.1]
  have hp : pin.Mod p.log := by trop only [h.large]
  exact ⟨⟨by trop only, hs.left, h.has, hp, by trop only [h.bounds]⟩,hs,h.bounds.2.1⟩

section

/-- The vertical lens object. -/
abbrev Film (z : Archive) (s : Slot) (p : HPrime) :=
  z.main.vault s p (depth z s p)

/-- Unnormalized weight; roughly cold μ times tick. -/
def weight (z : Archive) (s : Slot) (p : HPrime) := (Film z s p).volumeUnit

@[legal] lemma legal_film (z : Archive) : Legal (Film z) := by unfold Film; legal
@[legal] lemma legal_weight (z : Archive) : Legal (weight z) := by unfold weight; legal

@[trop_trigger weight] lemma weight_pos (z : Archive) (s : Slot) (p : HPrime) :
    0 < weight z s p := volumeUnit_pos _

/-- The map sending a flag on `z.main.X s` to a flag on `Film z s p` by `engrave` at depth `depth z
s p`. -/
def lens (z : Archive) (s : Slot) (p : HPrime) : (z.main.X s).Flag → (Film z s p).Flag :=
  z.main.engrave s p (depth z s p)

@[legal] lemma legal_lens (z : Archive) : Legal (lens z) := by unfold lens; legal

local notation "Cold" => z.main.X s
local notation "γ" => z.main.G.res pin.v
local notation "tar" => z.main.G.res (z.main.fare p (depth z s p))
local notation "heat" => lens z s p

namespace Shot

variable (h : Shot z s p)
include h

/-- The cut map from `Cold` to `Film z s p` given by the `etching` of `z.main`. -/
def map : CutMap Cold (Film z s p) := z.main.etching s _ h.has

lemma lens_eq : heat = h.map.map := z.main.engrave_eq s _ h.has

lemma volume : weight z s p =ₐ[γ] tar * z.main.G.res s.nu := h.vault.volume
lemma weight_unit : 1 ≼ₐ[γ] weight z s p ∧ weight z s p ≼ₐ[γ] 1 :=
  ⟨h.vault.volume_large,h.vault.volume_mod⟩

end Shot
end
end Ink
end OAI.NumberTheory.RankCircuits
