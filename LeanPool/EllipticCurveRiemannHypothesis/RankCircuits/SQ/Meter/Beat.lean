/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Meter.Dial
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Flags.Round

/-! # Grain, fineness and snapping on grids -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Meter.Rail

open Growth NSA Tally HX HX.Obj

variable {G : Scale} {A ε : ℝˢ} (s : Rail G A ε)

open scoped Classical in
theorem grained {κC : HX.Sig G} {C : HX G κC} {V : C.Obj} (f : ℝˢ → V.Sub)
    (anti : Antitone f)
    (lo : ∀ t, t ≤ -A → f t = ⊤)
    (hi : ∀ t, A < t → f t = ⊥)
    (eq : ∀ i t u, s.grid.Has i t → s.grid.Has i u → f t = f u) :
    Grained f s.grid where
  full h := lo _ ((h _ s.grid.lo_mem).trans s.lo.le)
  empty h := hi _ (s.hi.ge.trans_lt (h _ s.grid.hi_mem))
  le {x y} h := by
    rcases s.grid.cases x with l|u|⟨i,hx⟩
    · rw [lo _ ((h _ s.grid.lo_mem l).trans s.lo.le)]
      exact le_top
    · rw [hi _ (s.hi.ge.trans_lt u)]
      exact bot_le
    rw [eq i _ _ hx (s.grid.has_right i)]
    exact anti (h _ (s.grid.right_mem i) hx.2)

open scoped Classical in
theorem fine : s.grid.Fine ε := ⟨s.pos.le,fun i => (s.width i).le⟩

variable (p : s.grid.Pick) {x : ℝˢ}

open scoped Classical in
theorem outside (h : ¬ In A x) : p.snap x = x :=
  dite_eq_right fun hi => h ((s.inside _).mp hi)

open scoped Classical in
theorem pick_has {i} (h : s.grid.Has i x) : s.grid.Has i (p.snap x) := by
  rw [p.snap_cell h]; exact p.has i

open scoped Classical in
theorem pick_in (h : In A x) : In A (p.snap x) :=
  s.in_of_has (s.pick_has p (s.has h))

open scoped Classical in
theorem pick_together (x) : Together ε x (p.snap x) := by
  by_cases h : In A x
  · exact s.together (s.has h) (s.pick_has p (s.has h))
  rw [s.outside p h]; exact fun _ _ => Iff.rfl

open scoped Classical in
theorem snap_mono : Monotone p.snap := by
  intro x y le
  by_cases hx : In A x
  · by_cases hy : In A y
    · rw [p.snap_cell (s.has hx),p.snap_cell (s.has hy)]
      rcases ((s.has hx).mono (s.has hy) le).eq_or_lt with e|lt
      · rw [s.grid.right_injective e]
      · exact ((p.has _).lt (p.has _) lt).le
    rw [s.outside p hy]
    xtrop only [le,hx,hy,s.pick_in p hx]
  rw [s.outside p hx]
  by_cases hy : In A y
  · xtrop only [le,hx,hy,s.pick_in p hy]
  rwa [s.outside p hy]

end OAI.NumberTheory.RankCircuits.SQ.Meter.Rail
