/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Canvas
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Tally.Foam
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Transfer.Close

/-! # Volume units and weft conditions of slots -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup

open Growth NSA Tally HX HX.Obj Square Square.Curve

open scoped Square.CastFees HX.Sizes Foam

variable {z : Station} (k : Setup z) {s : Slot}

open scoped Classical in
theorem unit_space : k.space.volumeUnit = z.G.res k.len := by
  rw [k.space.volumeUnit_eq (by rtrop only [k.dim_space]), k.dim_space]

open scoped Classical in
theorem weftOK (hs : s.Good k.f) : z.WeftOK s := z.weftOK (by trop only [hs])

open scoped Classical in
theorem unit_slot (hs : s.Good k.f) : (z.X s).volumeUnit = z.G.res s.mu := by
  rw [(k.weftOK hs).unit_X]
  exact z.dim_X (k.weftOK hs).1

variable (hs : s.Good k.f)
include hs

open scoped Classical in
theorem weft_normalize (x : z.G.R)
    (m : k.f.Mod (x / (z.weft s).volumeUnit).val) :
    s.nu * (x / (z.weft s).volumeUnit).val =ₐ[k.f.v] (z.weftRate s * x).val := by
  have q : (z.weftRate s * (z.weft s).volumeUnit).val =ₐ[k.f.v] s.nu := by
    rw [(k.weftOK hs).unit_weft]
    rtrop only [(k.weftOK hs).1.weft_dim]
  have t : z.weftRate s * x = z.weftRate s * (z.weft s).volumeUnit *
      (x / (z.weft s).volumeUnit) := by
    field_simp [(z.weft s).volumeUnit_pos.ne']
  rw [t]
  xrtrop only [q, m]

open scoped Classical in
theorem weaver_ratio (U : (z.X s).Sub) :
    ((z.weaver s U).dim).val / (z.weft s).volumeUnit.val
      =ₐ[k.f.v] ((z.rad s).hl s U).val / s.nu := by
  have n := k.weft_normalize hs (z.weaver s U).dim (by
    xrtrop only [(z.weft s).volumeUnit_pos, (z.weft s).dim_le_volumeUnit])
  rw [z.weaver_dim (k.weftOK hs).1, Scale.R.val_div] at n
  xtrop only [hs, n]

open scoped Classical in
theorem weaver_leak_ratio (U V : (z.X s).Sub) :
    ((z.weaver s U).leak (z.weaver s V)).val / (z.weft s).volumeUnit.val
      =ₐ[k.f.v] (((z.rad s).hl s (U ⊔ V)).val - (z.rad s).hl s V) / s.nu := by
  have n := k.weft_normalize hs ((z.weaver s U).leak (z.weaver s V)) (by
    xrtrop only [(z.weft s).volumeUnit_pos, (z.weft s).dim_le_volumeUnit])
  rw [z.weaver_leak (k.weftOK hs).1, Scale.R.val_div] at n
  xrtrop only [hs, n]

variable {k}

namespace Depicts

variable {X Y : k.space.Sub} {U V : (z.X s).Sub}

open scoped Classical in
theorem unit_dim (h : k.Depicts s X U) :
    U.dim / (z.X s).volumeUnit =ₐ[z.G.res k.f.v] X.dim / k.space.volumeUnit := by
  rw [k.unit_slot hs, k.unit_space]
  foam only [hs]
  exact h.dim hs

open scoped Classical in
theorem unit_weaver (h : k.Depicts s X U) :
    (z.weaver s U).dim / (z.weft s).volumeUnit =ₐ[z.G.res k.f.v] X.dim / k.space.volumeUnit := by
  rw [k.unit_space]
  foam only [((z.weft s).volumeUnit⁻¹).mod]
  trop -triggers only [h.hl hs, k.weaver_ratio hs U]

open scoped Classical in
theorem unit_leak (h : k.Depicts s X U) (g : k.Depicts s Y V) :
    (z.weaver s U).leak (z.weaver s V) / (z.weft s).volumeUnit
      ≤ₐ[z.G.res k.f.v] X.leak Y / k.space.volumeUnit := by
  rw [k.unit_space]
  foam only [((z.weft s).volumeUnit⁻¹).mod]
  trop -triggers only [h.hl_leak hs g, k.weaver_leak_ratio hs U V]

open scoped Classical in
theorem unit_leak_back (h : k.Depicts s X U) (g : k.Depicts s Y V) :
    X.leak Y / k.space.volumeUnit ≤ₐ[z.G.res k.f.v]
      (z.weaver s U).leak (z.weaver s V) / (z.weft s).volumeUnit +
      (-k.globalSec.d X / z.G.res k.len + -k.globalSec.d Y / z.G.res k.len) / z.G.res s.nu := by
  rw [k.unit_space]
  foam only [hs, ((z.weft s).volumeUnit⁻¹).mod]
  xtrop only [hs, h.hl_leak_back hs g, k.weaver_leak_ratio hs U V]

end Depicts

end OAI.NumberTheory.RankCircuits.SQ.Setup
