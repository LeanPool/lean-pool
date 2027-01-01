/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank. -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Harp.Score

/-! # Dual scores and chords of rods -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp

open NSA Growth ScaleSeq Igneous

open EC

theorem volume_mod {E : Env} {q} (hq : (master E)⁻¹ ^ 2 ≤ q)
    {G b} (a : Audible G b) : G.Mod ((4 * octaveTotal E q b)⁻¹) := by
  have d := octaveTotal_lower E hq b
  rcases a with rfl | ⟨rfl,h⟩ <;> trop

variable {E : Env}

open scoped Classical in
/-- The score of the rod `u`: the sum of the atom scores of its probe notes at `false` and `true`.
-/
def dual (u : Rod E) : Score E :=
  Score.atom (probeNote u (std false)) + Score.atom (probeNote u (std true))

open scoped Classical in
@[legal] theorem legal_dual : Legal (@dual E) := by unfold dual; legal

open scoped Classical in
/-- The part chord at rung `i`: a pedal score switching on where the emission holds, applied to the
octave multiple of `u`. -/
def partChord (u : Rod E) (q : ℝˢ) (i : Rung E) : Score E :=
  Score.pedal (fun b => if EmitAt E q b (hval i) then 1 else 0)
    (dual ((octave E (hval i)) • u)) (by legal)
    (fun _ => by split <;> trop)

open scoped Classical in
@[legal] theorem legal_partChord : Legal (@partChord E) := by unfold partChord; legal

open scoped Classical in
/-- Probe pair with octave emission prefix.
At band zero for literal rates: sum of the two probe notes scaled by 1/(4q). -/
def chord (u : Rod E) (q : ℝˢ) (hq : (master E)⁻¹ ^ 2 ≤ q) : Score E :=
  Score.pedal (fun b => (4 * octaveTotal E q b)⁻¹)
    (Score.sum (partChord u q)) (by legal) (volume_mod hq)

open scoped Classical in
@[legal] theorem legal_chord : Legal (@chord E) := by unfold chord; legal

open Stencil

variable (E : Env)

open scoped Classical in
/-- Score of a stencil: probe along its frequency readout,
charged at the specified resolution (clamped from below outside
the intended domain). -/
def stem (r : Row) (t : ℝˢ) (s : Stencil) : Score E :=
  chord (rod E r s)
    (max (rate s E r t) ((master E)⁻¹ ^ 2)) (le_max_right ..)

open scoped Classical in
theorem stem_eq (r) {t} (ht : |t| ≤ clockCap) {s} (hs : Sized s) :
    stem E r t s = chord (rod E r s) (rate s E r t) (rate_bounds hs E r ht).1 := by
  unfold stem
  congr 1
  exact max_eq_left (rate_bounds hs E r ht).1

open scoped Classical in
@[legal] theorem legal_stem : Legal (stem E) := by unfold stem; legal

open scoped Classical in
/-- Sum over the raw grid axes. -/
def bank (r : Row) (t : ℝˢ) :=
  Score.sum (fun i => stem E r t (axis i))

open scoped Classical in
@[legal] theorem legal_bank : Legal (bank E) := by unfold bank; legal

open scoped Classical in
/-- Trace rate, normalized by marker count. -/
def j (r : Row) (t : ℝˢ) :=
  Score.scale m⁻¹ (
    Score.scale hedge (bank E r t) +
    Score.sum (fun i => stem E r t (extra i)))

open scoped Classical in
/-- Physical direction. -/
def axial (r : Row) (t : ℝˢ) (x : Vec) :=
  stem E r t (physical x)

open scoped Classical in
/-- Tilt penalty. -/
def pen (r : Row) :=
  Score.scale (Q 1100) (Score.sum (fun i : Col =>
    Score.sum (fun l : Check => Score.atom (tiltNote (peg E r i) l))))

open scoped Classical in
/-- Ignition rate. -/
def ign (r : Row) (t : ℝˢ) :=
  j E r t + pen E r

open scoped Classical in
/-- Flash pulse rate, before scaling by pulse time. -/
def flash (r : Row) (t : ℝˢ) (k : Marker) :=
  axial E r t (hsingle (markCol k) 1) + Score.scale hedge (j E r t) + pen E r

open scoped Classical in
/-- Ignition proxy rate (axis-only). -/
def proxy (r : Row) (t : ℝˢ) :=
  Score.scale (Q 900) (bank E r t) + pen E r

open scoped Classical in
@[legal] theorem legal_j : Legal (j E) := by unfold j; legal
open scoped Classical in
@[legal] theorem legal_axial : Legal (axial E) := by unfold axial; legal
open scoped Classical in
@[legal] theorem legal_pen : Legal (pen E) := by unfold pen; legal
open scoped Classical in
@[legal] theorem legal_ign : Legal (ign E) := by unfold ign; legal
open scoped Classical in
@[legal] theorem legal_flash : Legal (flash E) := by unfold flash; legal
open scoped Classical in
@[legal] theorem legal_proxy : Legal (proxy E) := by unfold proxy; legal

end OAI.NumberTheory.RankCircuits.Harp
