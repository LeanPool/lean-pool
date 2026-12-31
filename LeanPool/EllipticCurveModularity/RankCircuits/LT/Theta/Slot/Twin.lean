/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Theta.Slot.Pulse

/-! # Single-factor inclusions into the local product -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

namespace Theta

open Filter Topology XL Seed North
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {r : Row} {p : Nat.Primes}

namespace Duet
variable (t : Duet K L)

variable (v : Spot K r)

open scoped Classical in
/-- The monoid inclusion of the completion at `w` into the product, with value `1` at the other
places. -/
def pick (w : t.Over v) : w.val.F →* t.J v :=
  MonoidHom.mulSingle (fun u : t.Over v => u.val.F) w

open scoped Classical in
lemma pick_self (w : t.Over v) (x : w.val.F) :
    t.pick v w x w = x := by simp [pick]

open scoped Classical in
lemma pick_ne {w u : t.Over v} (h : u ≠ w) (x : w.val.F) :
    t.pick v w x u = 1 := by simp [pick,h]

open scoped Classical in
lemma post_pick (w : t.Over v) (x : w.val.F) :
    t.post v (t.pick v w x) = w.val.place.post x := by
  rw [post_def, Finset.prod_eq_single w, pick_self]
  · intro u _ h
    rw [pick_ne _ _ h, map_one]
  · simp

open scoped Classical in
lemma q_pick (w : t.Over v) (x : w.val.F) :
    t.q v (t.pick v w x) = t.NSpot w.property x := by
  rw [q_prod, Finset.prod_eq_single w,pick_self]
  · intro u _ h
    rw [pick_ne _ _ h,map_one]
  · simp

open scoped Classical in
/-- The map on unit groups induced by the single-factor inclusion `pick`. -/
abbrev pickU (w : t.Over v) := Units.map (t.pick v w)

open scoped Classical in
lemma singleton (h : ¬ t.Split v) (u w : t.Over v) : u = w :=
  Subtype.ext (t.nonsplit_unique w.property h u.property)

open scoped Classical in
lemma lone (h : ¬ t.Split v) (w : t.Over v) (x : t.J v) :
    t.pick v w (x w) = x := by
  funext u
  rw [t.singleton v h u w,pick_self]

open scoped Classical in
lemma norm_lone (h : ¬ t.Split v) (w : t.Over v) (x : t.J v) :
    ‖x‖ = ‖x w‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun u => ?_)
    (norm_le_pi_norm ..)
  rw [t.singleton v h u w]

open scoped Classical in
lemma anisotropic (h : ¬ t.Split v) (x : t.J v) :
    ‖t.q v x‖ = ‖x‖^2 := by
  obtain ⟨w⟩ := t.over_nonempty v
  rw [t.norm_lone v h w x]
  conv_lhs =>
    rw [← t.lone v h w x,q_pick,Flight.norm_NSpot,Flight.stretch,ite_eq_right h,t.two]

open scoped Classical in
lemma qU_range (w : t.Over v) :
    (t.qU v).range = (t.NSpotU w.property).range := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    by_cases h : t.Split v
    · refine ⟨Units.map (Spot.map t.i w.property).toMonoidHom (t.qU v x), Units.ext ?_⟩
      change t.NSpot w.property (Spot.map t.i w.property _) = _
      rw [Flight.NSpot_map,Flight.stretch,ite_eq_left h,pow_one]
    · let g : t.J v →+* w.val.F := Pi.evalRingHom _ w
      refine ⟨Units.map g.toMonoidHom x, Units.ext ?_⟩
      change t.NSpot w.property (x.val w) = t.q v x
      rw [← q_pick,lone _ _ h]
  · rintro _ ⟨x,rfl⟩
    exact ⟨t.pickU v w x,Units.ext (t.q_pick v w _)⟩

open scoped Classical in
lemma twin_ne (hs : t.Split v) (w : t.Over v) : t.twin v w ≠ w :=
  fun h => (t.split_iff w.property).mp hs (congrArg Subtype.val h)

open scoped Classical in
lemma twins (w u : t.Over v) : u = w ∨ u = t.twin v w := by
  obtain ⟨j,hj,e⟩ := t.under_trans (w.property.trans u.property.symm)
  rw [t.two] at hj
  interval_cases j
  · rw [Flight.deck_zero, Spot.under_id] at e
    exact Or.inl (Subtype.ext e.symm)
  · rw [Flight.deck_one] at e
    exact Or.inr (Subtype.ext e.symm)

open scoped Classical in
lemma univ_twins (w : t.Over v) :
    Finset.univ = {w, t.twin v w} := by
  ext u; simp [twins]

open scoped Classical in
lemma norm_twins (w : t.Over v) (x : t.J v) :
    ‖x‖ = max ‖x w‖ ‖x (t.twin v w)‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun u => ?_)
    (max_le (norm_le_pi_norm ..) (norm_le_pi_norm ..))
  rcases t.twins v w u with h | h <;> rw [h]
  · exact le_max_left ..
  · exact le_max_right ..

open scoped Classical in
lemma q_twins (hs : t.Split v) (w : t.Over v) (x : t.J v) :
    t.q v x = t.NSpot w.property (x w) *
      t.NSpot (t.twin v w).property (x (t.twin v w)) := by
  rw [q_prod,t.univ_twins v w, Finset.prod_pair (t.twin_ne v hs w).symm]

open scoped Classical in
lemma norm_q_twins (hs : t.Split v) (w : t.Over v) (x : t.J v) :
    ‖t.q v x‖ = ‖x w‖ * ‖x (t.twin v w)‖ := by
  rw [t.q_twins v hs w,norm_mul,Flight.norm_NSpot,Flight.norm_NSpot,
      Flight.stretch, ite_eq_left hs,pow_one,pow_one]

variable (v : Spot K (some p))

open scoped Classical in
/-- The element of the units of the product that is a uniformizer at `w` and `1` elsewhere. -/
def pip (w : t.Over v) := t.pickU v w w.val.pi

open scoped Classical in
lemma postU_pip (w : t.Over v) : t.postU v (t.pip v w) = w.val.P :=
  Units.ext (t.post_pick ..)

open scoped Classical in
lemma qU_pip (hs : t.Split v) (w : t.Over v) : t.qU v (t.pip v w) = v.pi := by
  have : t.qU v (t.pip v w) = _ :=
    Units.ext (show _ = (t.NSpotU w.property w.val.pi : v.F) from t.q_pick ..)
  rw [this, Flight.NSpotU_pi,Flight.stretch,ite_eq_left hs,pow_one]

open scoped Classical in
lemma pip_mul (hs : t.Split v) (w : t.Over v) :
    t.pip v w * t.pip v (t.twin v w) = t.ιU v v.pi := by
  apply Units.ext
  change t.pick v w w.val.pi * t.pick v (t.twin v w) (t.twin v w).val.pi = t.ι v v.pi
  funext u
  rw [Pi.mul_apply, ι_apply]
  have ne := t.twin_ne v hs w
  rcases t.twins v w u with h | h <;> rw [h]
  · rw [pick_self, pick_ne _ _ ne.symm]
    simp
  · rw [pick_self, pick_ne _ _ ne]
    simp

end Duet
end Theta
end OAI.NumberTheory.RankCircuits.LT
