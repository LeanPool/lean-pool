/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.LT.CFT.Rotor
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.CFT.Wind.Gale

/-! # Divisors of ideles under maps and norms -/

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.CFT
open XL Seed North Filter Topology

variable {K : Type} [Field K] [NumberField K]
    {L : Type} [Field L] [NumberField L]
    (t : Flight K L)
    {S : Parcel}

open scoped Classical in
lemma bill_map (c : ClearSky L S) (f : K →+* L) (x : Ide K) :
    lay S (bill (Ade.mapU f x)) = fly f (lay S (bill x)) := by
  rw [fly_lay]
  refine Subtype.ext (div_ext fun p w => ?_)
  rw [lay_val,lay_val,cut_apply,cut_apply]
  split
  · rfl
  · rename_i hp
    have g := c p (by simpa using hp)
    let v := w.under f
    have e : w.prime.below f = v.prime := by
      obtain ⟨a,rfl⟩ := Spot.of_surjective w
      simp [v,below_post]
    rw [hoist_apply,e]
    refine w.prime.digit_anti.injective ?_
    rw [← bill_digit, digit_p w g, ← digit_p v (g.below f), ← bill_digit]
    change ‖w.read ((Ade.map f x.val) (some p))‖ = _
    rw [Ade.map_apply, Spot.norm_read_map f rfl]
    rfl

open scoped Classical in
lemma sweep_range {A : Type*} [AddCommGroup A] (r : Dance (Deck L) A) (x : A) :
    r.sweep (rotor t) x = ∑ j ∈ Finset.range t.d, r (motor t ^ j) x := by
  let := Fintype.ofFinite (rotor t)
  rw [Dance.sweep_apply,Finset.sum_range]
  exact (Fintype.sum_bijective _ (turn_bijective t) _ _ (fun _ => rfl)).symm

open scoped Classical in
lemma norm_tail (c : ClearSky L S) (x : Ide L) :
    fly t.i (lay S (bill (t.NAU x))) =
      tracks.sweep (rotor t) (lay S (bill x)) := by
  have e : Ade.mapU t.i (t.NAU x) =
      ∏ j ∈ Finset.range t.d, Ade.mapU (t.deck j) x := by
    refine Units.ext ?_
    change Ade.map t.i (t.NA x.val) = (Units.coeHom _) _
    rw [t.i_NA,map_prod]
    simp_rw [← t.deckA]
    rfl
  rw [← bill_map c,sweep_range]
  change lay S (tally (Additive.ofMul (Ade.mapU t.i (t.NAU x)))) = _
  rw [e,ofMul_prod,map_sum,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [tracks_fly,motor_pow]
  exact bill_map c _ x

end OAI.NumberTheory.RankCircuits.LT.CFT
