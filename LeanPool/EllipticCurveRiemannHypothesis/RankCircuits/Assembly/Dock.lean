/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Assembly.Post
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Assembly.Receipt
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.VF.Ypt
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Transfer.Close
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.WFlags.Honor

/-! # Lengthening and billing estimates for good slots -/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth HX HX.Obj Square Igneous Freeze VF

variable {z : Archive}

open ScaleSeq

private theorem trim {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj} (gg : g < G)
    {x : ℝˢ} (mx : g.Mod x) (px : 0 < G.res x) (U W : V.Sub)
    (e : (U.leak W + W.leak U) / G.res x =ₐ[G.res g.v] 0) :
    W ≡ₐ[g] U := by
  constructor <;> rw [Sub.leAt_eye] <;> rtrop [U.leak_nonneg W,W.leak_nonneg U]

private theorem adist {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj} (gg : g < G)
    {U W : V.Flag} {a} (ma : g.Mod a)
    (u : U.box a) (w : W.box a)
    (e : U.nd₁ W =ₐ[G.res g.v] 0) : U.nd W ≺ₐ[G.res g.v] 1 := by
  have h := (u.unitPt (by trop)).d_sq_le (w.unitPt (by trop))
  have m : G.res a ≼ₐ[G.res g.v] 1 := by rtrop
  trop only [m,e,h]

/-- VF output with section price label q. -/
structure Ticketed (o : Output z) (q : ℝ) : Prop extends Dawn o where
  label {x} : Wide x → Capped (sectionCost z x (o.K x)) q

namespace Ticketed
variable {o : Output z} {q : ℝ} (d : Ticketed o q) {s : Slot}
include d

lemma lengthened (hs : s.Good z.torque.f) :
    (o.K s.mu).nd (o.Y s) ≺ₐ[z.main.G.res gS.v] 1 :=
  adist (by trop) (by trop) (d.boxK _) (d.boxY _) (by
    rw [Flag.nd₁_eq,z.main.volumeUnit_X (by trop)]
    exact d.criticalD (by trop) (by trop))

lemma crit_cut (hs : s.Good z.torque.f) (t : ℝˢ) :
    (o.Y s).cut t ≡ₐ[gS] (o.K s.mu).cut t :=
  trim (by trop) (by trop) (by rtrop) _ _ (d.criticalCut (by trop) (by trop) t)

omit d in
private theorem paid {G g : Scale} (gg : g < G)
    {x : ℝˢ} (mx : g.Mod x) (ix : g.Mod x⁻¹) (px : 0 < x)
    {v : G.R} (u : v ≤ 0)
    (le : Capped (-v / G.res x) q) : g.Mod v := by
  rtrop

lemma bill (hs : s.Good z.torque.f) :
    z.torque.f.Mod ((z.main.sec s.mu).dg (o.K s.mu)) :=
  paid (by trop) (by trop) (by trop) s.mu_pos (SQ.Setup.sec_floor _) (d.label (by trop))

lemma receipt (hs : s.Good z.torque.f) :
    z.torque.Receipt (s:=s) (o.K s.mu) := by
  refine .issue hs (by trop) (by trop) (d.boxK _) (fun t => ?_) (d.bill hs)
  exact ((d.stable (by trop) t).weaken (by trop)).congr
    ((d.crit_cut hs t).weaken_eye (by trop))

end Ticketed

namespace Cab
variable (F : Cab z)

/-- Nondiagonal section rent bound. -/
def Lease := ∃ K : ℝ, 1 ≤ K ∧ ∀ p : Panel (Dot z.E),
  Ticketed (F.Y (std p)) (K*p.charge)

theorem diag (p : Panel (Dot z.E)) (h : p.Diagonal) :
    Ticketed (F.Y (std p)) p.charge :=
  ⟨F.dawn (ns_std _),fun {_} hw => by
    have e := F.charge (ns_std p) (by standardize; exact h) hw
    rw [HPanel.charge_std,Scale.res_std] at e; exact e⟩

theorem ticket_ret (p : Param) :
    Ticketed (F.ret (std p)) ((p.panel (Dot z.E)).charge) := by
  unfold ret
  rw [show HParam.dome z.E (std p) = std (p.panel (Dot z.E)) by standardize; rfl]
  exact F.diag _ ⟨_,rfl⟩

end Cab

end OAI.NumberTheory.RankCircuits.Assembly
