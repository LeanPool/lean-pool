/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Oscillator.Cube.Worst
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Oscillator.Wind.Dot
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Oscillator.Wind.Preview

/-! # Winding along taps -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

namespace Drift

@[internal] private def deck (t : ℕˢ) : ℕˢ := ★[q := schedule,k := bits](q.deep t + k)
@[internal] private def key (t j : ℕˢ) : ℝˢ :=
  ★[q := schedule,k := bits,m := mesh](q.key k t j * m)

/-- The `b` parameter of the schedule's `t`-th tap. -/
@[internal] def depthTap (t : ℕˢ) : ℕˢ := ★[q := schedule]((q.tap t).b)
/-- The `r` parameter of the `t`-th tap times `mesh`. -/
@[internal] def sizeTap (t : ℕˢ) : ℝˢ := ★[q := schedule,m := mesh]((q.tap t).r * m)

theorem tick_full : tickDepth ≤ full := tick_depth_bound.trans
  (Qbits_strictMono.monotone (by decide))

private theorem live {t} (h : t ≤ endTime) : deck t ≤ tickDepth := by
  have e := sched_rounds
  unfold tickDepth
  standardize with e h
  exact Nat.add_le_add_right (Design.Schedule.deep_mono _ (h.trans_eq e.symm)) _

variable {A : Arena topS} {V : A.Obj}
variable (f : ℝˢ → V.Pt)

/-- Stamp movie. -/
def wind (t : ℕˢ) (x : ℝˢ) :=
  bake tickDepth (fun j => f (x + packet t j * mesh))

variable [Oven V]

@[legal] theorem legal_wind : Legal (wind (V:=V)) := by unfold wind; legal

variable (l : Legal f)
include l

private theorem unwind {t} (h : t ≤ endTime) (x : ℝˢ) :
    wind f t x = bake (deck t) (fun j => f (x + key t j)) := by
  let m := tickDepth - deck t
  have a := live h
  have e : m + deck t = tickDepth := by unfold m; standardize with a; omega
  have b : m ≤ tickDepth := by unfold m; standardize; omega
  rw [wind, ← e,bake_append (by rw [e]; exact tick_full) (by legal)]
  refine (bake_congr (by legal) (by legal) ?_).trans (bake_const (b.trans tick_full) _)
  intro j hj
  refine bake_congr (by legal) (by legal) (fun i _ => ?_)
  congr 2
  unfold m tickDepth at hj ⊢
  standardize with hj
  unfold Design.Schedule.packet
  simp only [Nat.add_sub_add_right] at hj ⊢
  push_cast at hj ⊢
  rw [Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt hj,zero_add]

theorem wind_start (x : ℝˢ) :
    wind f 0 x = bake bits (fun j => f (x + preview * mesh + j * mesh)) := by
  rw [unwind f l (by standardize; omega),
    show deck 0 = bits by standardize; simp [Design.Schedule.deep]]
  refine bake_congr (by legal) (by legal) (fun j hj => ?_)
  congr 1
  unfold preview
  standardize with hj
  push_cast at hj
  rw [Design.Schedule.key_start,min_eq_left hj.le]
  push_cast; ring

omit l in
private theorem slide' (q : Design.Schedule) (k t j i : ℕ)
    (h : t < q.rounds) (hj : j < 2 ^ ((q.tap t).b + 1)) (x m : ℝ) :
    x + q.key k (t+1) (j+2^((q.tap t).b+1)*i) * m =
    x + ((q.tap t).offset j - ((q.tap t).r:ℝ))*m + q.key k t i * m := by
  have e := q.key_step k t (j+2^((q.tap t).b+1)*i) h
  unfold Design.Schedule.Tap.depth at e
  rw [Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt hj,zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj] at e
  have z := congrArg (fun n : ℕ => (n:ℝ)) e
  push_cast at z
  linear_combination m*z

@[internal] private def offset (t j : ℕˢ) : ℝˢ :=
  ★[q := schedule,m := mesh](((q.tap t).offset j - ((q.tap t).r:ℝ)) * m)

private theorem rotate {t} (h : t < endTime) (x) :
    depthTap t + 1 ≤ full ∧
    wind f (t+1) x = bake (depthTap t + 1) (fun j => wind f t (x + offset t j)) := by
  have t1 : t+1 ≤ endTime := by standardize with h; omega
  have e : deck (t+1) = depthTap t + 1 + deck t := by
    standardize
    rw [← add_assoc]
    rfl
  have a := (live t1).trans tick_full; rw [e] at a
  refine ⟨by standardize with a; omega,?_⟩
  rw [unwind f l t1,e,bake_append a (by legal)]
  refine bake_congr (by legal) (by legal) (fun j hj => ?_)
  rw [unwind f l h.le]
  refine bake_congr (by legal) (by legal) (fun i _ => ?_)
  congr 1
  have z := sched_rounds; rw [← z] at h
  standardize with hj h
  push_cast at hj ⊢
  exact slide' _ _ _ _ _ h hj _ _

open Arena.Pt

omit l in
private theorem offset_pair (t j) (hj : j < 2 ^ depthTap t) :
    offset t j = (if j = 0 then -sizeTap t else 0) ∧
    offset t (j+2^depthTap t) = (if j = 0 then sizeTap t else 0) := by
  standardize with hj
  push_cast at hj ⊢
  unfold Design.Schedule.Tap.offset
  rw [Nat.add_mod_right,Nat.mod_eq_of_lt hj,Nat.add_div_right _ (by positivity),Nat.div_eq_of_lt hj]
  by_cases h : j=0 <;> simp only [h, ne_eq, not_true_eq_false, ↓reduceIte, CharP.cast_eq_zero,
      zero_sub, neg_mul, zero_add, one_ne_zero, Nat.cast_mul, Nat.cast_ofNat, mul_eq_mul_right_iff,
      true_and, not_false_eq_true, sub_self, zero_mul, and_self]
  left; ring

theorem wind_step {t} (h : t < endTime) (x) :
    wind f (t+1) x =
      (wind f t x).seg
        ((wind f t (x - sizeTap t)).seg (wind f t (x + sizeTap t)) (1/2))
        (topS.res (((2:ℝˢ)^(depthTap t))⁻¹)) := by
  obtain ⟨a,e⟩ := rotate f l h x
  rw [e,bake_append a (by legal)]
  apply bake_dot (by standardize with a; omega)
  intro j hj; rw [bake_one (by legal)]
  obtain ⟨p,q⟩ := offset_pair t j hj
  simp only [mul_zero,mul_one,add_zero,p,q]
  split <;> simp [sub_eq_add_neg]

end Drift
end OAI.NumberTheory.RankCircuits.Ramp
