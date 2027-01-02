/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Assembly.Sector
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Assembly.Route

/-! # Sector arcs of strips -/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth Square

theorem Strip.sector_I (q : Strip) (D : Dial) (ε : ℝˢ) (a : D.Arc) :
    ((q.slot ε).sector a).I = q.arc D a := by
  rw [Slot.sector_I,Slot.rim,Slot.threadWidth,q.slot_ell,q.slot_a,
    show hlog (std q.s) = std q.x by standardize; exact Real.log_exp _,
    add_comm]
  rfl

theorem Strip.sector_eq (q : Strip) (D : Dial) (ε : ℝˢ) (a : D.Arc)
    (s : Slot) (h : s.I = q.arc D a) (w : s.t = (q.slot ε).t) :
    s = (q.slot ε).sector a :=
  Slot.ext (h.trans (q.sector_I D ε a).symm) (w.trans (Slot.sector_t ..).symm)

end OAI.NumberTheory.RankCircuits.Assembly
