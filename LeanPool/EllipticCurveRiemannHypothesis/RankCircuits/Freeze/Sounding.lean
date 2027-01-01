/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Freeze.ClickSlope
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Freeze.Cruise
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Freeze.Footprint
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Tunnel.Stand

/-! # Soundings of points -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open Arena Square HX Crystal.Deck Tunnel Harp Dynamo Hearth

variable {g : Scale} {z : Archive} {s : Slot}

variable [z.Ukulele] [z.Printer]
variable [z.Weld] [z.PitchEngine]

/-- A bay is ready for pairs: its histories and duets give touched twin points at all clocks of size
at most `3 * W^3`. -/
def ReadyPair (z : Archive) [z.Ukulele] [z.Printer] (a : Bay) : Prop :=
  ∀ {h d}, a.Has h d → ∀ {c : Clocks},
    |ifst c| ≤ 3*W^3 → |isnd c| ≤ 3*W^3 →
      ∀ {r t}, (both d c).Has r t →
        z.harp.Touched h.retire r t (z.harp.twin z.seed h d c)

/-- Energy inputs. -/
structure Chart (z : Archive) [z.Ukulele] [z.Printer] (a : Bay) : Prop where
  tone : z.harp.ClearTone z.seed
  click : Click z
  pairs : ReadyPair z a

/-- A sounding of `X` at level `k`, row `r` and time `t`: retirement is OK, some flame fired on `X`,
the harp is touched, clear in tone, and click holds. -/
structure Sounding (k : ℕˢ) (r : Row) (t : ℝˢ) (X : z.Z.Pt) : Prop where
  ok : RetireOK k
  fired : ∃ f c, z.Fired (.all k) (.burn f c) X ∧ f.Has r t
  touch : z.harp.Touched k r t X
  tone : z.harp.ClearTone z.seed
  click : Click z

omit [z.Weld] [z.PitchEngine] in
theorem Cruise.Valid.sounding {R : Cruise z} {a : Bay} (v : R.Valid a)
    (h : Chart z a) {p : Pano z} (b : NS p)
    {r t} (u : (both R.C.duet (R.clocks p)).Has r t) :
    Sounding R.k r t (R.pair p) := by
  refine ⟨v.ok.retire,⟨_,_,z.harp.fired_activate_all z.seed v.ok
    ((centered_both _ _).mpr (v.center b)),u⟩,
    h.pairs v.has ?_ ?_ u,h.tone,h.click⟩
  · rw [clocks_a]; trop only [v.time,b.pan_a.bounded]
  · rw [clocks_b]; trop only [v.time,b.pan_b.bounded]

theorem flash_lash (E : EC.Env) {k : ℕˢ} (h : RetireOK k) :
    flash E k (hsingle (std (stern E)) 1) = Instrument.lash k := by
  rw [flash_single,← last,last_wick E k h]

namespace Sounding
variable {k : ℕˢ} {r : Row} {t : ℝˢ} {X : z.Z.Pt} (h : Sounding k r t X)
include h

omit [z.Weld] [z.PitchEngine] in
theorem pitch {x : Lights z.E} (b : hvnorm x ≼ 1) :
    z.harp.pitchAt r t (flash z.E k x) X =ₐ[2] hvnorm x ^ 2 := by
  obtain ⟨_,_,f,u⟩ := h.fired
  have e := h.tone (by simpa using h.ok) f u (install z.E k x)
  rw [install_norm] at e
  have s : ∀ i, i ∉ pool (Permit.all k).retire → install z.E k x i = 0 := by
    intro i hi
    have n := mt (zone_pool z.E k h.ok i) (by simpa using hi)
    standardize with n; exact Berth.fill_out _ _ _ n
  rw [show flash z.E k x = Igneous.pad (install z.E k x) by standardize; rfl]
  xtrop only [b,h.touch.rate,e s (by trop only [b])]

omit [z.Weld] [z.PitchEngine] in
theorem unit_pitch : z.harp.pitchAt r t (Instrument.lash k) X =ₐ[2] 1 := by
  rw [← flash_lash z.E h.ok]
  have e : hvnorm (hsingle (std (stern z.E)) 1 : Lights z.E) = 1 := by
      standardize; simp [OAI.NumberTheory.RankCircuits.Grid.vnorm]
  simpa only [e,one_pow] using h.pitch (x:=hsingle (std (stern z.E)) 1) (by rw [e]; trop)

theorem stage : z.StageRow r t X := by
  obtain ⟨_,_,f,u⟩ := h.fired
  exact f.stageRow ((Tag.has_burn ..).mpr u)

variable {v : Pole} {q : ℝˢ} {T : Pick z.E}

theorem echoes (j : Priced T) {x : Lights z.E} (b : hvnorm x ≼ 1)
    (d : Points z.E (QS 1400) r t v q (flash z.E k x)) :
    (z.rowQuery r v T q X).val =ₐ[2] hvnorm x ^ 2 := by
  refine AlmostEq.trans ?_ (h.pitch b)
  change _ =ₐ[2] (z.rowAx r t (flash z.E k x) X).val
  trop only [(h.stage.plays (by trop)).points d j]

omit [z.Weld] [z.PitchEngine] in
theorem slope (j : Priced T) (d : Points z.E (QS 1400) r t v q (Instrument.lash k))
    (F : z.Z.Pt) (b : X.d F ≼ 1) :
    1 - topS.ofReal (Real.sqrt 3) * X.d F ≤ₐ[2] z.rowQuery r v T q F := by
  obtain ⟨_,_,f,u⟩ := h.fired
  obtain ⟨y,i,_⟩ := h.click h.ok f u h.touch h.unit_pitch d j
  exact i.slope h.touch.near y F b

omit [z.Weld] [z.PitchEngine] in
theorem pulse (j : Priced T) (d : Points z.E (QS 1400) r t v q (Instrument.lash k)) :
    Almost W (topS.res pulseTime • z.rowQuery r v T q) X (z.harp.pulse r t (wick k) X) := by
  obtain ⟨_,_,f,u⟩ := h.fired
  exact (h.click h.ok f u h.touch h.unit_pitch d j).2.2

end OAI.NumberTheory.RankCircuits.Igneous.Freeze.Sounding
