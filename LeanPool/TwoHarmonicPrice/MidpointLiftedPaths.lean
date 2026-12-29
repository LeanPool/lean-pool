/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.C201PhysicalModel

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Topology.UnitInterval

import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Midpoint coordinates and reversal for lifted C201 paths

A full path keeps its initial torus point and its entire based real increment
path. Both halves are directed outwards from the middle point, with the first
half traversing the past in reverse. The reconstruction keeps windings.
-/

@[expose] public section

noncomputable section

namespace C201.AppendixB

open Set
open scoped unitInterval

variable {E T : Type*} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup T] [TopologicalSpace T] [IsTopologicalAddGroup T]

omit [IsTopologicalAddGroup E] in
private theorem basedRealPath_ext {g h : BasedRealPath E} (heq : ∀ r, g.val r = h.val r) :
    g = h :=
  Subtype.ext (ContinuousMap.ext heq)

@[simp]
theorem midpointPastTime_one : midpointPastTime 1 = 0 :=
  Subtype.ext (by change (1 - 1 : ℝ) / 2 = 0; norm_num)

@[simp]
theorem midpointFutureTime_one : midpointFutureTime 1 = 1 :=
  Subtype.ext (by change (1 + 1 : ℝ) / 2 = 1; norm_num)

theorem continuous_midpointLeg (t : C(I, I)) (ht₀ : t 0 = midpointTime) :
    Continuous (midpointLeg (E := E) t ht₀) := by
  apply Continuous.subtype_mk
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous fun p : BasedRealPath E × I => p.1.val (t p.2) - p.1.val midpointTime
  exact
    (continuous_basedRealPath_eval continuous_fst (t.continuous.comp continuous_snd)).sub
      (continuous_basedRealPath_eval continuous_fst continuous_const)

@[simp]
theorem midpointPast_apply (g : BasedRealPath E) (r : I) :
    (midpointPast g).val r = g.val (midpointPastTime r) - g.val midpointTime :=
  rfl

@[simp]
theorem midpointFuture_apply (g : BasedRealPath E) (r : I) :
    (midpointFuture g).val r = g.val (midpointFutureTime r) - g.val midpointTime :=
  rfl

/-- Clamps real time to the unit interval by projection onto `[0, 1]`. -/
def clipTime : ℝ → I :=
  projIcc 0 1 zero_le_one

theorem continuous_clipTime : Continuous clipTime :=
  continuous_projIcc

theorem clipTime_eq {s : ℝ} (r : I) (h : s = (r : ℝ)) : clipTime s = r := by
  rw [h]
  exact projIcc_val zero_le_one r

theorem clipTime_eq_zero {s : ℝ} (h : s ≤ 0) : clipTime s = 0 :=
  projIcc_of_le_left zero_le_one h

/-- Glue the legs in physical time and rebase at the original start. Clipping
makes the inactive leg contribute its zero initial increment. -/
def midpointGlue (a b : BasedRealPath E) : BasedRealPath E :=
  ⟨⟨fun r => a.val (clipTime (1 - 2 * (r : ℝ))) + b.val (clipTime (2 * (r : ℝ) - 1)) - a.val 1,
      ((a.val.continuous.comp
                (continuous_clipTime.comp
                  (continuous_const.sub (continuous_const.mul continuous_subtypeVal)))).add
            (b.val.continuous.comp
              (continuous_clipTime.comp
                ((continuous_const.mul continuous_subtypeVal).sub continuous_const)))).sub
        continuous_const⟩,
    by
    change a.val (clipTime (1 - 2 * 0)) + b.val (clipTime (2 * 0 - 1)) - a.val 1 = 0
    rw [clipTime_eq 1 (by norm_num), clipTime_eq_zero (by norm_num), b.property, add_zero,
        sub_self]⟩

theorem midpointGlue_apply_past (a b : BasedRealPath E) (r : I) (hr : (r : ℝ) ≤ 1 / 2) :
    (midpointGlue a b).val r =
      a.val
          ⟨1 - 2 * (r : ℝ), by
            have h := r.property.1
            constructor <;> linarith⟩ -
        a.val 1 := by
  change a.val (clipTime (1 - 2 * (r : ℝ))) + b.val (clipTime (2 * (r : ℝ) - 1)) - a.val 1 = _
  have hleft : 1 - 2 * (r : ℝ) ∈ I := by
    have := r.property.1
    constructor <;> linarith
  rw [clipTime_eq ⟨_, hleft⟩ rfl, clipTime_eq_zero (by linarith), b.property, add_zero]

theorem midpointGlue_apply_future (a b : BasedRealPath E) (r : I) (hr : 1 / 2 ≤ (r : ℝ)) :
    (midpointGlue a b).val r =
      b.val
          ⟨2 * (r : ℝ) - 1, by
            have h := r.property.2
            constructor <;> linarith⟩ -
        a.val 1 := by
  change a.val (clipTime (1 - 2 * (r : ℝ))) + b.val (clipTime (2 * (r : ℝ) - 1)) - a.val 1 = _
  have hright : 2 * (r : ℝ) - 1 ∈ I := by
    have := r.property.2
    constructor <;> linarith
  rw [clipTime_eq_zero (by linarith), clipTime_eq ⟨_, hright⟩ rfl, a.property, zero_add]

@[simp]
theorem midpointGlue_midpointTime (a b : BasedRealPath E) :
    (midpointGlue a b).val midpointTime = -a.val 1 := by
  rw [midpointGlue_apply_past _ _ _ le_rfl]
  have h : (⟨1 - 2 * (midpointTime : ℝ), by norm_num [midpointTime]⟩ : I) = 0 :=
    Subtype.ext (by change (1 - 2 * (1 / 2) : ℝ) = 0; norm_num)
  rw [h, a.property, zero_sub]

private theorem midpointGlue_pastTime (a b : BasedRealPath E) (r : I) :
    (midpointGlue a b).val (midpointPastTime r) = a.val r - a.val 1 := by
  rw [midpointGlue_apply_past]
  · congr 2
    exact Subtype.ext (by change 1 - 2 * ((1 - (r : ℝ)) / 2) = (r : ℝ); ring)
  · change (1 - (r : ℝ)) / 2 ≤ 1 / 2
    linarith [r.property.1]

private theorem midpointGlue_futureTime (a b : BasedRealPath E) (r : I) :
    (midpointGlue a b).val (midpointFutureTime r) = b.val r - a.val 1 := by
  rw [midpointGlue_apply_future]
  · congr 2
    exact Subtype.ext (by change 2 * ((1 + (r : ℝ)) / 2) - 1 = (r : ℝ); ring)
  · change 1 / 2 ≤ (1 + (r : ℝ)) / 2
    linarith [r.property.1]

theorem continuous_midpointGlue :
    Continuous (fun p : BasedRealPath E × BasedRealPath E => midpointGlue p.1 p.2) := by
  apply Continuous.subtype_mk
  apply ContinuousMap.continuous_of_continuous_uncurry
  let time : (BasedRealPath E × BasedRealPath E) × I → ℝ := fun p => (p.2 : ℝ)
  have htime : Continuous time := continuous_subtypeVal.comp continuous_snd
  change
    Continuous fun p : (BasedRealPath E × BasedRealPath E) × I =>
      p.1.1.val (clipTime (1 - 2 * time p)) + p.1.2.val (clipTime (2 * time p - 1)) - p.1.1.val 1
  exact
    ((continuous_basedRealPath_eval (continuous_fst.comp continuous_fst)
              (continuous_clipTime.comp
                (continuous_const.sub (continuous_const.mul htime)))).add
          (continuous_basedRealPath_eval (continuous_snd.comp continuous_fst)
            (continuous_clipTime.comp
              ((continuous_const.mul htime).sub continuous_const)))).sub
      (continuous_basedRealPath_eval (continuous_fst.comp continuous_fst) continuous_const)

private theorem midpointGlue_split (g : BasedRealPath E) :
    midpointGlue (midpointPast g) (midpointFuture g) = g := by
  apply basedRealPath_ext
  intro r
  by_cases hr : (r : ℝ) ≤ 1 / 2
  · rw [midpointGlue_apply_past _ _ _ hr, midpointPast_apply, midpointPast_apply,
      midpointPastTime_one, g.property]
    have h :
      midpointPastTime
          ⟨1 - 2 * (r : ℝ), by
            have := r.property.1
            constructor <;> linarith⟩ =
        r :=
      Subtype.ext (by change (1 - (1 - 2 * (r : ℝ))) / 2 = (r : ℝ); ring)
    rw [h]
    abel
  · have hr' := (lt_of_not_ge hr).le
    rw [midpointGlue_apply_future _ _ _ hr', midpointFuture_apply, midpointPast_apply,
      midpointPastTime_one, g.property]
    have h :
      midpointFutureTime
          ⟨2 * (r : ℝ) - 1, by
            have := r.property.2
            constructor <;> linarith⟩ =
        r :=
      Subtype.ext (by change (1 + (2 * (r : ℝ) - 1)) / 2 = (r : ℝ); ring)
    rw [h]
    abel

/-- The complete midpoint split is a homeomorphism. The initial state lies in
the physical group T, while path increments still lie in the covering group E. -/
def midpointLiftedPathHomeomorph (q : E →+ T) (hq : Continuous q) :
    (T × BasedRealPath E) ≃ₜ (T × (BasedRealPath E × BasedRealPath E))
    where
  toFun p := (p.1 + q (p.2.val midpointTime), midpointPast p.2, midpointFuture p.2)
  invFun p := (p.1 + q (p.2.1.val 1), midpointGlue p.2.1 p.2.2)
  left_inv
    p := by
    rcases p with ⟨x, g⟩
    apply Prod.ext
    · change x + q (g.val midpointTime) + q ((midpointPast g).val 1) = x
      rw [midpointPast_apply, midpointPastTime_one, g.property, zero_sub, map_neg,
        add_neg_cancel_right]
    · exact midpointGlue_split g
  right_inv
    p := by
    rcases p with ⟨y, a, b⟩
    apply Prod.ext
    · change y + q (a.val 1) + q ((midpointGlue a b).val midpointTime) = y
      rw [midpointGlue_midpointTime, map_neg, add_neg_cancel_right]
    · apply Prod.ext
      · change midpointPast (midpointGlue a b) = a
        apply basedRealPath_ext
        intro r
        rw [midpointPast_apply, midpointGlue_pastTime, midpointGlue_midpointTime]
        abel
      · change midpointFuture (midpointGlue a b) = b
        apply basedRealPath_ext
        intro r
        rw [midpointFuture_apply, midpointGlue_futureTime, midpointGlue_midpointTime]
        abel
  continuous_toFun :=
    (continuous_fst.add
          (hq.comp (continuous_basedRealPath_eval continuous_snd continuous_const))).prodMk
      (((continuous_midpointLeg _ _).comp continuous_snd).prodMk
        ((continuous_midpointLeg _ _).comp continuous_snd))
  continuous_invFun :=
    (continuous_fst.add
          (hq.comp
            (continuous_basedRealPath_eval (continuous_fst.comp continuous_snd)
              continuous_const))).prodMk
      (continuous_midpointGlue.comp continuous_snd)

theorem midpointLiftedPath_endpoint (q : E →+ T) (hq : Continuous q)
    (p : T × BasedRealPath E) :
    p.2.val 1 =
      ((midpointLiftedPathHomeomorph q hq p).2.2).val 1 -
        ((midpointLiftedPathHomeomorph q hq p).2.1).val 1 := by
  change p.2.val 1 = (midpointFuture p.2).val 1 - (midpointPast p.2).val 1
  rw [midpointFuture_apply, midpointPast_apply, midpointFutureTime_one, midpointPastTime_one,
    p.2.property]
  abel

omit [IsTopologicalAddGroup T] [TopologicalSpace T] in
@[simp]
theorem reverseLiftedPath_increment (q : E →+ T) (p : T × BasedRealPath E) (r : I) :
    (reverseLiftedPath q p).2.val r = p.2.val (unitInterval.symm r) - p.2.val 1 :=
  rfl

/-- Reversal fixes the center and exchanges the complete outgoing legs. -/
theorem midpointLiftedPath_reverse (q : E →+ T) (hq : Continuous q)
    (p : T × BasedRealPath E) :
    midpointLiftedPathHomeomorph q hq (reverseLiftedPath q p) =
      ((midpointLiftedPathHomeomorph q hq p).1,
        (midpointLiftedPathHomeomorph q hq p).2.swap) := by
  have hmid : unitInterval.symm midpointTime = midpointTime :=
    Subtype.ext (by change (1 - 1 / 2 : ℝ) = 1 / 2; norm_num)
  apply Prod.ext
  · change
      p.1 + q (p.2.val 1) + q ((reverseLiftedPath q p).2.val midpointTime) =
        p.1 + q (p.2.val midpointTime)
    rw [reverseLiftedPath_increment, hmid, map_sub]
    abel
  · apply Prod.ext
    · change midpointPast (reverseLiftedPath q p).2 = midpointFuture p.2
      apply basedRealPath_ext
      intro r
      simp only [midpointPast_apply, midpointFuture_apply, reverseLiftedPath_increment, hmid]
      have h : unitInterval.symm (midpointPastTime r) = midpointFutureTime r :=
        Subtype.ext (by change 1 - (1 - (r : ℝ)) / 2 = (1 + (r : ℝ)) / 2; ring)
      rw [h]
      abel
    · change midpointFuture (reverseLiftedPath q p).2 = midpointPast p.2
      apply basedRealPath_ext
      intro r
      simp only [midpointPast_apply, midpointFuture_apply, reverseLiftedPath_increment, hmid]
      have h : unitInterval.symm (midpointFutureTime r) = midpointPastTime r :=
        Subtype.ext (by change 1 - (1 + (r : ℝ)) / 2 = (1 - (r : ℝ)) / 2; ring)
      rw [h]
      abel

theorem reverseLiftedPath_involutive (q : E →+ T) (hq : Continuous q) :
    Function.Involutive (reverseLiftedPath q) := by
  intro p
  apply (midpointLiftedPathHomeomorph q hq).injective
  rw [midpointLiftedPath_reverse, midpointLiftedPath_reverse]
  rfl

/-- The actual projected physical position along a full lifted path. -/
def liftedPathPosition (q : E →+ T) (p : T × BasedRealPath E) (r : I) : T :=
  p.1 + q (p.2.val r)

omit [IsTopologicalAddGroup T] [TopologicalSpace T] in
theorem reverseLiftedPath_position (q : E →+ T) (p : T × BasedRealPath E) (r : I) :
    liftedPathPosition q (reverseLiftedPath q p) r =
      liftedPathPosition q p (unitInterval.symm r) := by
  change
    p.1 + q (p.2.val 1) + q ((reverseLiftedPath q p).2.val r) =
      p.1 + q (p.2.val (unitInterval.symm r))
  rw [reverseLiftedPath_increment, map_sub]
  abel

/-- Borel equivalence of the complete native path coordinates and split product. -/
def midpointLiftedPathMeasurableEquiv [SecondCountableTopology E]
    [MeasurableSpace T] [BorelSpace T] (q : E →+ T) (hq : Continuous q) :
    (T × BasedRealPath E) ≃ᵐ (T × (BasedRealPath E × BasedRealPath E)) :=
  (midpointLiftedPathHomeomorph q hq).toMeasurableEquiv

/-- Actual finite real increment paths on a product of circles. -/
def midpointTorusLiftedPathHomeomorph {d : ℕ} (period : Fin d → ℝ) :
    ((∀ i : Fin d, AddCircle (period i)) × BasedRealPath (Fin d → ℝ)) ≃ₜ
      ((∀ i : Fin d, AddCircle (period i)) ×
        (BasedRealPath (Fin d → ℝ) × BasedRealPath (Fin d → ℝ))) :=
  midpointLiftedPathHomeomorph (liftedPathTorusQuotient period)
    (continuous_liftedPathTorusQuotient period)

/-- Borel midpoint split for the actual torus quotient. -/
def midpointTorusLiftedPathMeasurableEquiv {d : ℕ} (period : Fin d → ℝ) :
    (LiftedPathTorus period × BasedRealPath (Fin d → ℝ)) ≃ᵐ
      (LiftedPathTorus period × (BasedRealPath (Fin d → ℝ) × BasedRealPath (Fin d → ℝ))) :=
  midpointLiftedPathMeasurableEquiv (liftedPathTorusQuotient period)
    (continuous_liftedPathTorusQuotient period)

/-- The visible displacement is a difference of real endpoints of the legs. -/
theorem midpointTorusLiftedPath_visibleEndpoint {d : ℕ} (period : Fin d → ℝ) (vis : Fin d)
    (p : (∀ i : Fin d, AddCircle (period i)) × BasedRealPath (Fin d → ℝ)) :
    p.2.val 1 vis =
      ((midpointTorusLiftedPathHomeomorph period p).2.2).val 1 vis -
        ((midpointTorusLiftedPathHomeomorph period p).2.1).val 1 vis :=
  congrArg (fun x : Fin d → ℝ => x vis)
    (midpointLiftedPath_endpoint (liftedPathTorusQuotient period)
      (continuous_liftedPathTorusQuotient period) p)

end C201.AppendixB
