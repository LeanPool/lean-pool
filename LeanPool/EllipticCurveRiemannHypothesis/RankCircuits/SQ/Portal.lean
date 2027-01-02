/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Tally.X

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.CorrectionSetup
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.API

/-! # Remote primes, footprints and nodes of ports -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup

open Growth NSA Tally HX HX.Obj Square Square.Curve

variable {z : Station} (k : Setup z)

open scoped Classical in
/-- The index type of the remote primes of the correction. -/
abbrev Rix := k.corr.Idx

open scoped Classical in
/-- The prime attached to the index `i`. -/
@[internal] def prime (i : k.Rix) := k.corr.prime i

open scoped Classical in
theorem distant (i : k.Rix) : k.Remote (k.prime i) := k.remote_prime i

open scoped Classical in
theorem has (i : k.Rix) : z.Has (k.prime i) := (k.distant i).has

open scoped Classical in
@[trop_trigger HPrime.log] theorem bounds_log (i : k.Rix) :
    k.g.Mod (k.prime i).log := by
  trop [(k.distant i).log]

open scoped Classical in
@[trop_trigger HPrime.num] theorem bounds_prime (i : k.Rix) :
    k.R.v ≤ (k.prime i).num ^ 2 ∧ (k.prime i).num ≤ k.R.v ^ 2 := k.distant i

open scoped Classical in
theorem mod_B_nu : k.R.Mod k.B.nu := by trop [k.good_B]

open scoped Classical in
/-- The interval of the band `k.B` scaled by the inverse of the prime. -/
@[internal] def footprint (i : k.Rix) := k.B.I.scale (k.prime i).num⁻¹

open scoped Classical in
theorem fp_a (i : k.Rix) : (k.footprint i).a = (k.prime i).num⁻¹ * k.B.a := by
  have h := inv_pos.mpr (k.prime i).num_pos
  standardize with h; exact Band.a_scale _ h

open scoped Classical in
theorem fp_b (i : k.Rix) : (k.footprint i).b = (k.prime i).num⁻¹ * k.B.b := by
  have h := inv_pos.mpr (k.prime i).num_pos
  standardize with h; exact Band.b_scale _ h

open scoped Classical in
/-- The footprint of the prime `i` lies inside the interval of the slot `s`. -/
@[internal] def Hit (s : Slot) (i : k.Rix) : Prop := k.footprint i ⊆ s.I

open scoped Classical in
/-- The thickness of the slot at the prime: `min s.t k.T.v` if the footprint is hit, and `1/n`
otherwise. -/
@[internal] def thick (s : Slot) (i : k.Rix) : ℝˢ :=
  if k.Hit s i then min s.t k.T.v else (z.n : ℝˢ)⁻¹

open scoped Classical in
theorem thick_bounds (s : Slot) (i : k.Rix) : 0 < k.thick s i ∧ k.thick s i ≤ k.T.v := by
  unfold thick; split <;> trop

open scoped Classical in
/-- Paired slot for remote observations. If footprint not contained,
we nevertheless use lens syntax but force dimension zero via negligible thickness.
Large thickness cap serves only to give legal constructions on the whole domain. -/
@[internal] def low (s : Slot) (i : k.Rix) : Slot :=
  Slot.mk (k.footprint i) (k.thick s i) (k.thick_bounds s i).1 (by
    rw [fp_b, fp_a, mul_left_comm 2]
    gcongr
    · exact (inv_pos.mpr (k.prime i).num_pos).le
    · exact Slot.b_le _)

open scoped Classical in
theorem low_I (s : Slot) (i : k.Rix) : (k.low s i).I = k.footprint i := Slot.I_mk ..

open scoped Classical in
theorem low_t (s : Slot) (i : k.Rix) : (k.low s i).t = k.thick s i := Slot.t_mk ..

open scoped Classical in
@[trop_trigger Slot.t] theorem low_bound (s : Slot) (i : k.Rix) : (k.low s i).t ≤ k.T.v := by
  rw [low_t]; exact (k.thick_bounds s i).2

open scoped Classical in
theorem pairing (s : Slot) (i : k.Rix) : z.Pairing (k.low s i) k.B (k.prime i) 1 := by
  have fa : (k.low s i).a = _ := (congrArg HB.a (k.low_I s i)).trans (k.fp_a i)
  have e (x : ℝˢ) : x = (k.prime i).num ^ (1:ℕˢ) * ((k.prime i).num⁻¹ * x) := by
    have h := (k.prime i).num_pos
    standardize with h
    rw [pow_one,mul_inv_cancel_left₀ h.ne']
  refine ⟨?_,k.live_B,k.has i,by standardize; decide,?_,?_⟩
  · trop
  · rw [fa]; exact e _
  · unfold Slot.b; rw [low_I, fp_b]; exact e _

open scoped Classical in
theorem Hit.low_le {k : Setup z} {s i} (h : k.Hit s i) : k.low s i ≤ s := by
  rw [Slot.le_def, low_I, low_t, thick, ite_eq_left h]
  exact ⟨h,min_le_left ..⟩

section

open scoped Classical in
/-- The lens between the low part of slot `s` at the prime `i` and the band slot `k.B`. -/
def node (s : Slot) (i : k.Rix) := z.Lens (k.low s i) k.B (k.prime i)

open scoped Classical in
@[legal] theorem legal_node : Legal k.node := by unfold node; legal

open scoped Classical in
/-- The map from `Y s p .canon` to the node, using `loOn`. -/
def lo (s : Slot) (i : k.Rix) : z.Y s (k.prime i) .canon ⟶ₕ k.node s i :=
  z.loOn (k.low s i) k.B s (k.prime i)
open scoped Classical in
/-- The composite map from the hot object at `k.prime i` to the node of slot `s`. -/
def hi (s : Slot) (i : k.Rix) : z.Y k.B (k.prime i) .canon ⟶ₕ k.node s i :=
  z.hi (k.low s i) k.B (k.prime i)

open scoped Classical in
@[legal] theorem legal_lo : Legal k.lo := by unfold lo; legal
open scoped Classical in
@[legal] theorem legal_hi : Legal k.hi := by unfold hi; legal

open scoped Classical in
theorem node_dim (s : Slot) (i : k.Rix) :
    (k.node s i).dim = z.G.res ((k.low s i).t * k.B.nu * (k.prime i).log) :=
  z.dim_Lens (k.pairing s i)

open scoped Classical in
theorem mod_node_dim (s : Slot) (i : k.Rix) : z.u.Mod (k.node s i).dim := by
  rw [node_dim]
  let ν := k.B.nu
  change z.u.Mod (z.G.res ((k.low s i).t * ν * (k.prime i).log))
  rtrop only [show k.R.Mod ν from k.mod_B_nu]

open scoped Classical in
/-- The port of the correction whose object at each index is the node of slot `s`. -/
def port (s : Slot) : k.corr.Port z.H where
  atPrime := k.node s
  legal₀ := by legal
  mod_at i := by
    change z.r.Mod _
    xrtrop only [k.mod_node_dim s i]

open scoped Classical in
@[legal] theorem legal_port : Legal k.port := by unfold port; legal

variable {s : Slot}

open scoped Classical in
theorem miss_dim {i : k.Rix} (h : ¬ k.Hit s i) : (k.node s i).dim = 0 := by
  rw [node_dim, low_t, thick, ite_eq_right h]
  let ν := k.B.nu
  change z.G.res ((z.n:ℝˢ)⁻¹ * ν * (k.prime i).log) = 0
  rtrop only [show k.R.Mod ν from k.mod_B_nu]

open scoped Classical in
theorem miss_eq {i : k.Rix} (h : ¬ k.Hit s i)
    {o : Obs z.G} (x y : (k.node s i).El o) : x = y := by
  have e : (⊤ : (k.node s i).Sub) = ⊥ := by
    rw [← Sub.dim_eq_zero, Sub.dim_top, k.miss_dim h]
  rw [← sub_eq_zero]
  exact Sub.mem_bot.mp (by rw [← e]; exact Sub.mem_top)

open scoped Classical in
theorem lo_surj (hs : z.Live s) (i : k.Rix) : (k.lo s i).Surjective := by
  by_cases h : k.Hit s i
  · exact z.loOn_surj (k.pairing s i) hs h.low_le
  · exact fun _ _ => ⟨0,k.miss_eq h _ _⟩

open scoped Classical in
theorem hi_surj (s : Slot) (i : k.Rix) : (k.hi s i).Surjective :=
  z.hi_surj (k.pairing s i)

open scoped Classical in
theorem lo_ey (hs : z.Live s) {x} (hw : z.Width x) (i : k.Rix) :
    (k.lo s i).comp (z.ey s (k.prime i) x) =
      (k.hi s i).comp (z.ey k.B (k.prime i) x) := by
  by_cases h : k.Hit s i
  · exact (z.loOn_ey (k.pairing s i) hs h.low_le hw).trans (z.lo_ey (k.pairing s i) hw)
  · exact Hom.ext fun _ => k.miss_eq h _ _

end

end OAI.NumberTheory.RankCircuits.SQ.Setup
