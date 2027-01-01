/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Geo.Avatar
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Geo.Kine
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Geo.Faces

/-! # Sizes of stored views -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open OAI.NumberTheory.RankCircuits NSA Growth HX HX.Obj
open Housing

variable {G : Scale} {kx : Sig G} {C : HX G kx}

namespace Console

variable {p : ★(Stage)} {V : C.Obj} (a : Console p V)

open FW

open scoped Classical in
open scoped Stage Shape in
@[scoped trop_trigger prize] theorem prize_bd : 0 ≤ prize p ∧ prize p ≤ 1 := by
  standardize; exact ⟨p.coin_pos.le,p.coin_rule.2⟩

open scoped Classical in
open scoped Stage Shape in
@[scoped trop_trigger mist] theorem mist_bd :
    1/(Abar p)^5 ≤ mist p ∧ mist p ≤ 1 := by
  standardize
  constructor <;> grows

open scoped Classical in
theorem store_size (s : Scene p) : (a.store s).dim = G.res (weight (stageMask s)) :=
  a.view_dim _ (by standardize; rfl)

variable [track : Track p G]
open scoped Track SAM.Clock

variable (s : Scene p)

open scoped Classical in
theorem rough :
    |(a.store s).dim - G.res (prize p)| ≤ G.res (mist p) * (G.res (Nbar p))^2 := by
  have h : |weight (stageMask s) - prize p| ≤ mist p * (Nbar p)^2 := by
    standardize; exact stake_rough s
  rw [a.store_size,← Scale.res_sub,← Scale.res_abs,← Scale.res_pow,← Scale.res_mul,
    Scale.res_le_iff] <;> trop only [Track.link p G,h]

open scoped Classical in
/-- Clear length calibration (in HX). -/
theorem clear (e : ★(s.n .fog = 0)) :
    |(a.store s).dim - G.res (prize p)| ≤ G.res (mist p) / G.res (Nbar p) := by
  have h : |weight (stageMask s) - prize p| ≤ mist p / Nbar p := by
    standardize with e; exact stake_clear s e
  rw [a.store_size,← Scale.res_sub,← Scale.res_abs,← Scale.res_div,Scale.res_le_iff]
    <;> trop only [Track.link p G,h]

open scoped Classical in
/-- Full-fog length calibration (in HX): discrepancy signal. -/
theorem foggy (e : ★(s.n .fog = p.spec)) :
    |(a.store s).dim - (G.res (prize p) - G.res (mist p) * G.res ★(s.count))| ≤
      G.res (mist p) / G.res (Nbar p) := by
  have h : |weight (stageMask s) - (prize p - mist p * ★(s.count))| ≤ mist p / Nbar p := by
    standardize with e; exact stake_mist s e
  rw [a.store_size,← Scale.res_mul,← Scale.res_sub,← Scale.res_sub,
    ← Scale.res_abs,← Scale.res_div,Scale.res_le_iff] <;> trop only [Track.link p G,h]

end Console
end OAI.NumberTheory.EllipticRank.Geo
