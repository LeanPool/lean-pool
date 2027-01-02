/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.VF.Agreement
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.VF.Ypt
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Transfer.Close

/-! # Pooled points of output and dawn data -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.VF

open NSA Growth ScaleSeq Square HX HX.Obj Igneous

variable {z : Archive}

/-- The pooled `Y` through gS. Defined on all s.
For a dawn and low s this is also the projection from high. -/
def Output.Poolpt (o : Output z) (s : Slot) : (z.Pool s).Pt :=
  (z.Pool s).project ((z.main.poolLow s hiSlot).map ((o.Y s).clip amplitude))
    ((Flag.fits_clip (by trop) (by trop)).map _)

@[legal] theorem Output.legal_Poolpt : Legal (@Output.Poolpt z) := by unfold Poolpt; legal

variable {o : Output z} {s : Slot} {a : Flank}

theorem Dawn.Poolpt_low (d : Dawn o) (s) :
    (z.Pool s).Projects ((z.main.poolLow s hiSlot).map (o.Y s)) (o.Poolpt s) := by
  unfold Output.Poolpt
  have b := d.boxY s
  simp only [b.clip]
  exact (z.Pool s).projects_project _ _

theorem Dawn.Poolpt_high (d : Dawn o) (l : Low s) :
    (z.Pool s).Projects ((z.main.poolHigh s hiSlot).map (o.Y hiSlot)) (o.Poolpt s) := by
  refine ⟨((d.boxY _).fits (small43 z).2.2.1).map _, Eq.trans (Eq.symm ?_) (d.Poolpt_low s).eq⟩
  rw [(z.Pool s).project_eq]
  change gS.Tiny ((_ / (z.Pool s).unit).val)
  rtrop -triggers only [d.pool_d₁ l, edge_v (gS_G z)]

variable (r : Region z a)

theorem Dawn.Poolpt (d : Dawn o) :
    (z.Pool r.s).Projects (r.send.map (o.Y r.slot)) (o.Poolpt r.s) := by
  cases a
  · exact d.Poolpt_low _
  · exact d.Poolpt_high r.low

theorem Dawn.expense (d : Dawn o) (u) :
    r.expense ((o.Y r.slot).cut u) ≤ z.main.G.res (Q 4300) :=
  (div_le_iff₀ r.base_pos).mpr ((d.budget r.slot_good u).trans r.allowance_le)

theorem Dawn.charge_bound (d : Dawn o) :
    r.charge (o.Y r.slot) ≤ z.main.G.res (Q 4400) := by
  have m := (small43 z).2.2.2
  have h : -amplitude ≤ amplitude := by trop only
  rw [r.charge_eq,(d.boxY _).lift h r.expense m.neg m,r.expense_bot,mul_zero,sub_zero]
  apply le_trans (b := _ + (z.main.G.res amplitude - z.main.G.res (-amplitude)) *
      z.main.G.res (Q 4300))
    (add_le_add le_rfl ?_)
  · have m₁ := (small43 z).2.1.mono (gS_G z)
    have n : z.main.G.Mod (Q 4400) ∧ amplitude + amplitude * Q 4300 ≺ Q 4400 ∧ 0 < amplitude
        ∧ 1 < Q 4400 := by trop only
    rw [Scale.res_neg]
    rtrop -triggers only [r.expense_top,m,m₁,n,(small43 z).1,
      edge_v (brisk_G z),Scale.res_approx m,Scale.res_approx m₁,Scale.res_approx n.1]
  · rw [← lineInt_const h _ (ma:=m.neg) (mb:=m)]
    layer u
    split
    · exact d.expense r _
    · exact le_rfl

end OAI.NumberTheory.RankCircuits.VF
