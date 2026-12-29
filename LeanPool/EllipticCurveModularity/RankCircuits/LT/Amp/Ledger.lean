/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Amp.Display
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Amp.Ball
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Amp.Finite

/-! # Restricted product banks for adelic groups -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology
open XL.Auto GL2

variable (K : Type) [Field K] [NumberField K] (r : Row)

/-- The restricted-product presentation of the row completion `B K r` over its spots. -/
def B.spotDisplay : Display (B K r) (fun v : Spot K r => v.F) where
  get v := v.read
  int v := v.int
  ext := B.ext_spot
  fill x _ := B.spot_surjective x
  tendsto := by
    intro α l f g
    rw [B.tendsto_spot]
    simp

/-- The restricted-product presentation of the adele ring over its rows. -/
def Ade.rowDisplay : Display (Ade K) (B K) where
  get := Ade.get
  int := B.int K
  ext := Ade.ext
  fill x h := ⟨Ade.mk x h, fun _ => Ade.mk_apply ..⟩
  tendsto := Ade.tendsto

/-- The restricted-product presentation of the adele ring over its places. -/
def Ade.placeDisplay : Display (Ade K) (fun v : Place K => v.F) where
  get v := v.read
  int v := v.int
  ext := Ade.ext_place
  fill := Ade.mk_place
  tendsto := Ade.tendsto_place

/-- The restricted-product bank decomposing `GL2` of `B K r` into its spots. -/
abbrev B.spotG : Bank (GL2 (B K r)) (fun v : Spot K r => GL2 v.F) where
  get v := v.readG
  send v := v.postG
  std v := v.ballG
  compact_std := Spot.ballG_compact
  open_std := by simp
  get_send := Spot.readG_postG
  get_send_of_ne := Spot.readG_postG_of_ne
  ext := B.ext_readG
  fill := (B.spotDisplay K r).fillG (by simp)
  tendsto' := (B.spotDisplay K r).tendstoG (by simp)

namespace Ade

/-- The restricted-product bank decomposing the adelic `GL2` into its rows. -/
abbrev rowG : Bank (GL2 (Ade K)) (fun r : Row => GL2 (B K r)) where
  get := getG
  send := postG
  std := B.ballG K
  compact_std _ := B.ballG_compact
  open_std := cofinite_row.mpr (Eventually.of_forall fun _ => B.ballG_open)
  get_send _ := getG_postG
  get_send_of_ne := getG_postG_of_ne
  ext := ext_getG
  fill := (rowDisplay K).fillG (cofinite_row.mpr (Eventually.of_forall fun _ => B.ballG_some))
  tendsto' := (rowDisplay K).tendstoG
      (cofinite_row.mpr (Eventually.of_forall fun _ => B.ballG_some))

/-- The restricted-product bank decomposing the adelic `GL2` into its places. -/
abbrev placeG : Bank (GL2 (Ade K)) (fun v : Place K => GL2 v.F) where
  get v := v.readG
  send v := v.postG
  std v := v.ballG
  compact_std := Place.ballG_compact
  open_std := Place.cofinite_iff.mpr <| cofinite_row.mpr
    (Eventually.of_forall fun _ v => v.ballG_open)
  get_send := Place.readG_postG
  get_send_of_ne := Place.readG_postG_of_ne
  ext := ext_readG
  fill := (placeDisplay K).fillG <| Place.cofinite_iff.mpr <| cofinite_row.mpr
    (Eventually.of_forall fun _ v => v.ballG_some)
  tendsto' := (placeDisplay K).tendstoG <| Place.cofinite_iff.mpr <| cofinite_row.mpr
    (Eventually.of_forall fun _ v => v.ballG_some)

variable {K}

lemma lateG (g : GL2 (Ade K)) :
    ∀ᶠ r in cofinite, getG r g ∈ B.ballG K r := (rowG K).late g

lemma late_placeG (g : GL2 (Ade K)) :
    ∀ᶠ v : Place K in cofinite, v.readG g ∈ v.ballG := (placeG K).late g

end Ade
end OAI.NumberTheory.RankCircuits.LT
