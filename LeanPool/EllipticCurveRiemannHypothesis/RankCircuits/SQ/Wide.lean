/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Carrier

/-! # Length bounds for the wide setup -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup

open Growth NSA Tally HX HX.Obj Square Square.Curve

variable {z : Station} (k : Setup z)

open scoped Square.CastFees

open scoped Classical in
/-- Normalization unit for the global space and for screen
masses. Same as B.mu; fast arithmetic. -/
abbrev len := k.B.mu

open scoped Classical in
@[trop_trigger len] theorem len_bounds : k.T.v ≤ k.len ∧ k.len ≤ k.T.v+ k.W.v := by
  rw [len,k.B_mu]; exact k.span_bounds

open scoped Classical in
theorem len_eq : k.len = k.m * k.W.v := k.B_mu

open scoped Classical in
theorem size_B : k.B.Mod z.u := by xtrop only [k.good_B]

open scoped Classical in
theorem tiny_B_nu : k.J.Tiny k.B.nu := by xtrop

open scoped Classical in
theorem tiny_B_tax : k.J.Tiny (z.tax k.B) := by xtrop

open scoped Classical in
@[trop_trigger HX.Obj.dim]
theorem dim_space : k.space.dim = z.G.res k.len :=
  z.dim_X k.live_B

open scoped Classical in
theorem globalSec_vol : k.globalSec.vol = 0 := z.sec_vol _

open scoped Classical in
theorem globalSec_upper (Z) : k.globalSec.d Z ≤ 0 := z.sec_upper _

open scoped Classical in
theorem globalSec_sky : k.globalSec.Budget k.J k.sky (Hom.id _) 0 := by
  have t := z.slot_ev k.size_B k.live_B.mu (y := k.B.mu) (by change z.u.Mod k.len; trop) (by trop)
  rw [z.ev_self k.live_B] at t
  exact t.coarsen (by trop)

open scoped Classical in
theorem sky_globalSec : k.sky.Budget k.J k.globalSec (Hom.id _) 0 :=
  ((z.slot_critical k.size_B).coarsen (by trop)).relax (by xtrop only [k.tiny_B_tax])

open scoped Classical in
theorem sky_d (Z : k.space.Sub) : k.sky.d Z =ₐ[k.J.v] k.globalSec.d Z := by
  trop only [k.sky_globalSec.change Z, k.globalSec_sky.change Z]

open scoped Classical in
theorem sky_upper (Z) : k.sky.d Z ≤ₐ[k.J.v] 0 := by
  xrtrop only [k.sky_d Z, k.globalSec_upper Z]

open scoped Classical in
theorem sky_vol : k.J.Tiny k.sky.vol := by
  have t := k.sky_d ⊤
  rw [Bundle.d_top,Bundle.d_top,k.globalSec_vol] at t
  xrtrop only [t]

end OAI.NumberTheory.RankCircuits.SQ.Setup
