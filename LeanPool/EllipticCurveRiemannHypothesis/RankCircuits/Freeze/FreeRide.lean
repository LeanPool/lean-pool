/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Freeze.Transit
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.VF.Sideways
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Tunnel.Turnstile
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Tunnel.Stand

/-! # Free rides and landing costs -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open Arena Square HX Crystal.Deck VF Tunnel

variable {g : Scale} {z : Archive} {s : Slot}

private theorem cheap_two {a b n : ℝˢ} (p : 0 < n)
    (f : b ≤ wickRatio * n / Q 2000000) (g : a ≤ wickRatio ^ 5) :
    a * n + b ≤ wickRatio * n / Q 1900000 := by trop

theorem free_expense {a} (r : Region z a) {c} {i : (z.main.X r.slot).Aut}
    (f : z.main.Freight r.slot i.hom c)
    (cheap : c ≤ r.unit / Q 1900000)
    (U) :
    r.expense (i.image U) =ₐ[z.main.G.res gS.v] r.expense U := by
  have t := r.expense_aut (f.sq z.vf (by trop) z.vf.ready_coat) U
  rtrop only [t,cheap,r.base_pin,r.unit_ok,r.base_pos,pin_f z]

variable (l : Low s)

theorem Course.free_landing (C : Course z) :
    ∀ U, (z.hReg l).expense ((z.main.pilot hiSlot C.landing).image U)
      =ₐ[z.main.G.res gS.v] (z.hReg l).expense U := by
  refine free_expense (z.hReg l) (C.landing_pm.freight (s := hiSlot) (by trop)) ?_
  change _ ≤ hiSlot.mu / _
  exact (frost_high z).trans
      (div_le_div_of_nonneg_left hiSlot.mu_pos.le (by trop only) (by trop only))

theorem Course.landing_cost (C : Course z) {X : (z.main.X hiSlot).Flag} (h : X.Fits gS) :
    highCost z ((z.main.pilot hiSlot C.landing).move X)
      =ₐ[z.main.G.res gS.v] highCost z X := by
  have t := (z.hReg low0_low).bar.cost_of _ (C.free_landing low0_low) h
  have eq (X) : (z.hReg low0_low).bar.charge X = (z.hReg low0_low).charge X :=
    Region.bar_charge ..
  rw [eq] at t
  exact Eq.mp (congrArg (fun b => (z.hReg low0_low).charge _ =ₐ[z.main.G.res gS.v] b) (eq _)) t

theorem Clearance.local_couple {U : z.main.branch} (h : Clearance U)
    {c} (f : z.main.Freight s (z.main.pilot s U).hom c)
    (cheap : c ≤ wickRatio * s.nu / Q 1900000) :
    (z.localTube l).Couples (atSlot s U) (inbound s U) :=
  z.localTube_couples l _ _ (h.tether l (by trop [l.good]))
    (free_expense (z.lReg l) f cheap)

theorem Course.scaled_couple (C : Course z) :
    (z.localTube l).Couples (atSlot s (C.board (C.scaled s.a)))
      (inbound s (C.board (C.scaled s.a))) := by
  have h := C.admits_scaled l.1
  refine h.clearance.local_couple l (h.freight (by trop [l.good])) ?_
  exact cheap_two s.nu_pos (frost_low z l) (C.scaled_cheap l.1)

theorem Torch.returner_couple (T : Torch z) {j} (hj : SmallStep s j) :
    (z.localTube l).Couples (atSlot s (T.returner j)) (inbound s (T.returner j)) := by
  refine (T.returner_clearance l hj).local_couple l
    ((T.small_signal l hj).freight _ (by trop [l.good]) (by trop)) ?_
  exact (add_comm ..).le.trans (cheap_two s.nu_pos (frost_low z l) le_rfl)

end OAI.NumberTheory.RankCircuits.Igneous.Freeze
