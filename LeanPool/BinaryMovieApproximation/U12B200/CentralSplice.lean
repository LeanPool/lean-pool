/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B200.SpliceWeights

/-! The literal three factors of an actual CP38 held stratum:
a fully observed outward left flank, the central monochrome B hold,
and the fully observed outward right flank. Its two bridge rates
are retained and the left flank is reflected before comparison. -/

@[expose] public section
namespace U12B200
open Set MeasureTheory A62U12.Ideal U12B161 U12B169
open scoped ENNReal
noncomputable section




variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

open scoped Classical in
/-- Two flanks with inside endpoints and the prescribed switch counts, enclosing a wholly
outside middle. -/
structure Layout (d : X → Bool) (l : ℕ) {a m b : ℕ} (u : Trace X a) (v : Trace X m) (w :
    Trace X b) : Prop where
  outerLeft : d (u 0).1=true
  innerLeft : d (u (Fin.last a)).1=true
  middle : ∀ i,d (v i).1=false
  innerRight : d (w 0).1=true
  outerRight : d (w (Fin.last b)).1=true
  countLeft : phases d u=l-1
  countRight : phases d w=l-1

open scoped Classical in
/-- Sum the holding times of all entries in the trace. -/
def totalHold {n : ℕ} (z : Trace X n) := ∑ i,(z i).2

open scoped Classical in
/-- Vector of the first `l` phase durations read from a flank trace. -/
def flankClock (d : X → Bool) (l : ℕ) {n : ℕ} (z : Trace X n) : Fin l→ℝ :=
  fun i=>duration d i.val z

open scoped Classical in
omit [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem core_mono_phase (d : X → Bool) {n : ℕ} (v : Trace X n) {p : Bool}
    (s : ∀ i, d (v i).1 = p) : phases d v=0 := by simp [phases,s]

open scoped Classical in
omit [Fintype X] in
omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem core_mono_duration [Finite X] (d : X → Bool) {n : ℕ} (v : Trace X n) {p : Bool}
    (s : ∀ i, d (v i).1 = p) : duration d 0 v=totalHold v := by
  let : Fintype X := Fintype.ofFinite X
  unfold duration totalHold
  have q (i : Fin (n+1)) : runIndex d v i=0 := by
    have w := rank_le_phases d v i
    rw [core_mono_phase d v s] at w
    omega
  simp only [q,ite_true]

open scoped Classical in
omit [Fintype X] [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem layout_bridges (d : X → Bool) {l a m b : ℕ} {u : Trace X a} {v : Trace X m} {w : Trace X b}
    (H : Layout d l u v w) :
    colorEdge d (u (Fin.last a)).1 (v 0).1=1 ∧
    colorEdge d ((join u v) (Fin.last (joined a m))).1 (w 0).1=1 := by
  simp [colorEdge,H.innerLeft,H.middle,join_last,H.innerRight]

open scoped Classical in
omit [Fintype X] in
omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem layout_offsets [Finite X]
    (d : X → Bool) {l a m b : ℕ} {u : Trace X a} {v : Trace X m} {w : Trace X b}
    (lp : 0 < l) (H : Layout d l u v w) :
    offset d u v=l ∧ offset d (join u v) w=l+1 ∧
    phases d (joinThree u v w)=2*l := by
  let : Fintype X := Fintype.ofFinite X
  have h := layout_bridges d H
  have e : offset d u v=l := by rw [offset,H.countLeft,h.1];omega
  have mid : phases d v=0 := core_mono_phase d v H.middle
  have f : offset d (join u v) w=l+1 := by rw [offset,phases_join,e,mid,h.2]
  refine ⟨e,f,?_⟩
  rw [joinThree,phases_join,f,H.countRight]
  omega

open scoped Classical in
omit [Fintype X] in
omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem layout_left_duration [Finite X]
    (d : X → Bool) {l a m b : ℕ} {u : Trace X a} {v : Trace X m} {w :
    Trace X b}
    (lp : 0 < l) (H : Layout d l u v w) {i : ℕ} (il : i < l) :
    duration d i (joinThree u v w)=duration d i u := by
  classical
  let : Fintype X := Fintype.ofFinite X
  obtain ⟨p,q,_⟩:=layout_offsets d lp H
  unfold joinThree
  rw [duration_before_join d _ _ (by rw [q];omega),duration_before_join d _ _ (by rwa [p])]

open scoped Classical in
omit [Fintype X] in
omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem layout_center_duration [Finite X]
    (d : X → Bool) {l a m b : ℕ} {u : Trace X a} {v : Trace X m} {w :
    Trace X b}
    (lp : 0 < l) (H : Layout d l u v w) :
    duration d l (joinThree u v w)=totalHold v := by
  classical
  let : Fintype X := Fintype.ofFinite X
  obtain ⟨p,q,_⟩:=layout_offsets d lp H
  have L : duration d l (join u v)=duration d 0 v := by
    simpa only [p,add_zero] using duration_after_join d u v 0 (layout_bridges d H).1
  unfold joinThree
  rw [duration_before_join d _ _ (by rw [q];omega),L,core_mono_duration d v H.middle]

open scoped Classical in
omit [Fintype X] in
omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem layout_right_duration [Finite X]
    (d : X → Bool) {l a m b : ℕ} {u : Trace X a} {v : Trace X m} {w :
    Trace X b}
    (lp : 0 < l) (H : Layout d l u v w) (i : ℕ) :
    duration d (l+(i+1)) (joinThree u v w)=duration d i w := by
  classical
  let : Fintype X := Fintype.ofFinite X
  obtain ⟨_,q,_⟩:=layout_offsets d lp H
  have eq : l+1+i=l+(i+1) := by omega
  simpa only [joinThree,q,eq] using duration_after_join d (join u v) w i (layout_bridges d H).2

open scoped Classical in
omit [Fintype X] in
omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
theorem layout_outward_left [Finite X]
    (d : X → Bool) {l a m b : ℕ} {u : Trace X a} {v : Trace X m} {w :
    Trace X b}
    (lp : 0 < l) (H : Layout d l u v w) :
    outwardLeft d l (joinThree u v w)=flankClock d l (revE a u) := by
  classical
  let : Fintype X := Fintype.ofFinite X
  funext i
  have lt := i.isLt
  unfold outwardLeft flankClock
  have h : i.val ≤ phases d u := by rw [H.countLeft];omega
  rw [layout_left_duration d lp H (show l-(i.val+1) <
    l by omega),duration_reverse d u i.val h,H.countLeft]
  congr 1
  omega

open scoped Classical in
omit [Fintype X] in
omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem layout_outward_right [Finite X]
    (d : X → Bool) {l a m b : ℕ} {u : Trace X a} {v : Trace X m} {w :
    Trace X b}
    (lp : 0 < l) (H : Layout d l u v w) :
    outwardRight d l (joinThree u v w)=flankClock d l w := by
  classical
  let : Fintype X := Fintype.ofFinite X
  funext i
  exact layout_right_duration d lp H i.val

open scoped Classical in
omit [Fintype X] in
omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
theorem layout_chosen [Finite X] (d : X → Bool) {k a m b : ℕ} (kp : 0 < k) {u : Trace X a}
    {v : Trace X m} {w : Trace X b} (H : Layout d (2 * k - 1) u v w)
    (G : Set (Fin (2 * k - 1) → ℝ)) :
    (⟨joined (joined a m) b, joinThree u v w⟩ : AllTraces X) ∈ chosen d k G ↔
      flankClock d (2 * k - 1) (revE a u) ∈ G ∧ flankClock d (2 * k - 1) w ∈ G := by
  classical
  let : Fintype X := Fintype.ofFinite X
  have lp : 0 < 2 * k - 1 := by omega
  have p := (layout_offsets d lp H).2.2
  change
    (phases d (joinThree u v w) = 2 * (2 * k - 1) ∧
        outwardLeft d (2 * k - 1) (joinThree u v w) ∈ G ∧
          outwardRight d (2 * k - 1) (joinThree u v w) ∈ G) ↔
      _
  rw [p, layout_outward_left d lp H, layout_outward_right d lp H]
  simp

open scoped Classical in
/-- The outward flank weight has the actual geometric bridge to its
adjacent central state and the true outer endpoint log-free weight. -/
def flankWeight (C : Rival X) (d : X → Bool) (e : X) {n : ℕ} (z : Trace X n) :=
  symRate C e (z 0).1*coreWeight C z*geometricEndpoint C d (z (Fin.last n)).1

open scoped Classical in
omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem flank_weight_nn (C : Rival X) (d : X → Bool) (e : X) {n : ℕ} (z : Trace X n) :
    0 ≤ flankWeight C d e z :=
  mul_nonneg (mul_nonneg (symRate_nonneg C _ _) (core_weight_nn C z))
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

open scoped Classical in
omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
theorem geometric_three (C : Rival X) (d : X → Bool) {a m b : ℕ}
    (u : Trace X a) (v : Trace X m) (w : Trace X b) :
    geometricForward C d (joinThree u v w)=
      flankWeight C d (v 0).1 (revE a u)*coreWeight C v*flankWeight C d (v (Fin.last m)).1 w := by
  classical
  let z := joinThree u v w
  have h : geometricForward C d z=
      geometricEndpoint C d (z 0).1*coreWeight C z*geometricEndpoint C d (z (Fin.last (joined
        (joined a m) b))).1 := by
    unfold geometricForward coreWeight
    ring
  change geometricForward C d z=_
  rw [h]
  dsimp only [z,joinThree]
  rw [core_join,core_join,join_head,join_head,join_last,join_last]
  unfold flankWeight
  rw [core_reverse,rev_apply,rev_apply,Fin.rev_zero,Fin.rev_last]
  have e : symRate C (u (Fin.last a)).1 (v 0).1=symRate C (v 0).1 (u (Fin.last a)).1 := by
    simp [symRate,mul_comm]
  rw [e]
  ring

open scoped Classical in
omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
/-- The native selected geometric density on the 3-cut stratum is
the product of two copies of one *outward* gated flank weight
and the positive-time central path weight. No normalizations or
independence of the physical flanks are asserted. -/
theorem geometric_selected_three (C : Rival X) (d : X → Bool) {k a m b : ℕ} (kp : 0 < k)
    {u : Trace X a} {v : Trace X m} {w : Trace X b} (H : Layout d (2 * k - 1) u v w)
    (G : Set (Fin (2 * k - 1) → ℝ)) (D : Set ℝ) :
    let z : AllTraces X := ⟨_, joinThree u v w⟩
    (if z ∈ chosen d k G ∧ center d k z ∈ D then ENNReal.ofReal (geometricDensity C d k z)
      else 0) =
      (if flankClock d (2 * k - 1) (revE a u) ∈ G then
            ENNReal.ofReal (flankWeight C d (v 0).1 (revE a u))
          else 0) *
          (if totalHold v ∈ D then ENNReal.ofReal (coreWeight C v) else 0) *
        (if flankClock d (2 * k - 1) w ∈ G then
          ENNReal.ofReal (flankWeight C d (v (Fin.last m)).1 w)
        else 0) := by
  classical
  intro z
  have lp : 0 < 2 * k - 1 := by omega
  have phase := (layout_offsets d lp H).2.2
  have cen : center d k z = totalHold v := layout_center_duration d lp H
  have chc :
    z ∈ chosen d k G ↔
      flankClock d (2 * k - 1) (revE a u) ∈ G ∧ flankClock d (2 * k - 1) w ∈ G :=
    layout_chosen d kp H G
  have weight : geometricDensity C d k z = geometricForward C d (joinThree u v w) := by
    change (if joinThree u v w ∈ accepted d k then _ else 0) = _
    simp [accepted, phase, z]
  rw [weight, geometric_three, cen,
    ENNReal.ofReal_mul (mul_nonneg (flank_weight_nn ..) (core_weight_nn ..)),
    ENNReal.ofReal_mul (flank_weight_nn ..)]
  by_cases l : flankClock d (2 * k - 1) (revE a u) ∈ G <;>
      by_cases r : flankClock d (2 * k - 1) w ∈ G <;>
    by_cases t : totalHold v ∈ D <;> simp [chc, l, r, t]

end
end U12B200
