/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Sampling.Transmit

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Transfer.Pixel

/-! # Local action of hue elements -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup.Sail

open Growth NSA Tally HX HX.Obj Square Square.Curve

open scoped Square.CastFees

variable {z : Station} (k : Setup z) (s : Slot) (i : k.Rix)

open scoped Classical in
theorem act_killed : k.act s i (z.powMat (k.prime i) (k.depth (k.prime i))) = 0 := by
  have r := z.le_hi_ker (e := k.depth (k.prime i)) (k.pairing s i) (by
    rw [show (k.prime i).num ^ (1 : ℕˢ) = (k.prime i).num from by standardize; exact pow_one _]
    trop [k.depth_lower (k.prime i)])
  refine cancelₕ (k.hi_surj s i) ?_
  rw [k.act_hi s ((z.ok_powMat ..).integralAt _)]
  apply Hom.ext
  intro x
  rw [Hom.comp_apply, Hom.comp_apply, Hom.zero_apply]
  exact Hom.mem_ker.mp (r (Hom.apply_mem_range _ x))

open scoped Classical in
theorem act_agree {x y} (hy : NF.Whole y)
    (h : k.agrees (k.prime i) x y) :
    k.act s i (z.scalar x) = k.act s i (z.scalar y) := by
  obtain ⟨c,hc,e⟩ := k.agrees_diff h
  have e : z.scalar x = z.powMat (k.prime i) (k.depth (k.prime i)) * z.scalar c + z.scalar y := by
    standardize with e; exact sub_eq_iff_eq_add.mp e
  rw [e, k.act_add s _ ((z.ok_scalar hy).integralAt _),
    k.act_mul s ((z.ok_powMat ..).integralAt _) ((z.ok_scalar hc).integralAt _),
    act_killed]
  · exact Hom.ext fun _ => by simp
  · exact ((z.ok_powMat ..).mul (z.ok_scalar hc)).integralAt _

open scoped Classical in
theorem dial_int (d) :
    z.k.IntegralAt (k.prime i) (z.scalar (k.dial d i)) :=
  (z.ok_scalar (k.dial_whole d i)).integralAt _

open Sampling

open scoped Classical in
/-- The action on node `i` of the scalar given by the lift of `a` at `i`. -/
def localHue (a : k.reg.panel.hue) (i : k.Rix) : k.node s i ⟶ₕ k.node s i :=
  k.act s i (z.scalar (k.reg.lift a i))

open scoped Classical in
@[legal] theorem legal_localHue : Legal (localHue k s) := by unfold localHue; legal

open scoped Classical in
/-- The block-diagonal endomorphism of the screen built from the local actions of `a`. -/
def hue (a : k.reg.panel.hue) : k.screen s ⟶ₕ k.screen s :=
  Hom.block (localHue k s a)

open scoped Classical in
theorem lift_int (a) : z.k.IntegralAt (k.prime i) (z.scalar (k.reg.lift a i)) :=
  (z.ok_scalar (k.reg.whole _ _)).integralAt _

open scoped Classical in
theorem localHue_one : localHue k s 1 i = Hom.id _ := by
  unfold localHue
  rw [act_agree k s i (by standardize; exact isIntegral_one) (k.reg.one i),
    z.scalar_one,k.act_one]

open scoped Classical in
private theorem wholes {x y : z.k.K} (a : NF.Whole x) (b : NF.Whole y) :
    NF.Whole (x+y) ∧ NF.Whole (x*y) := by
  standardize with a b
  exact ⟨a.add b,a.mul b⟩

open scoped Classical in
theorem localHue_add (a d) : localHue k s (a+d) i = localHue k s a i + localHue k s d i := by
  unfold localHue
  have x := k.reg.whole a i
  have y := k.reg.whole d i
  rw [act_agree k s i (wholes x y).1 (k.reg.add a d i),
    z.scalar_add, k.act_add s (lift_int k i a) (lift_int k i d)]

open scoped Classical in
theorem localHue_mul (a d) :
    localHue k s (a*d) i = (localHue k s a i).comp (localHue k s d i) := by
  unfold localHue
  have x := k.reg.whole a i
  have y := k.reg.whole d i
  rw [act_agree k s i (wholes x y).2 (k.reg.mul a d i),
    z.scalar_mul, k.act_mul s (lift_int k i a) (lift_int k i d)]

open scoped Classical in
theorem hue_screen : k.reg.panel.Screen (hue k s) where
  legal := by unfold hue; legal
  one := by
    unfold hue; ext x i
    have legal_hue : Legal (localHue k s 1) := by legal
    refine (Hom.eval_block (g := localHue k s 1) (x := x)).trans ?_
    rw [localHue_one]
    exact (Hom.id_apply _).trans (congrArg (·.eval i) (Hom.id_apply x).symm)
  add x y := by
    unfold hue; ext v i
    rw [Hom.add_apply]
    refine (Hom.eval_block (g := localHue k s (x+y)) (x := v)).trans ?_
    rw [localHue_add,Hom.add_apply]
    refine Eq.trans ?_ (Obj.El.eval_add ..).symm
    exact (congrArg₂ (· + ·) (Hom.eval_block (g := localHue k s x))
      (Hom.eval_block (g := localHue k s y))).symm
  mul x y := by
    unfold hue; ext v i
    refine (Hom.eval_block (g := localHue k s (x*y)) (x := v)).trans ?_
    rw [localHue_mul]
    refine (Hom.comp_apply ..).trans (Eq.symm ?_)
    refine (congrArg (fun t => El.eval t i) (Hom.comp_apply _ _ v)).trans ?_
    exact ((Hom.eval_block (g := localHue k s x)).trans
      (congrArg _ (Hom.eval_block (g := localHue k s y))))

open scoped Classical in
/-- Sample rotations as a color walk. -/
def wheel : Correction.Wheel (k.port s) where
  turn := (hue_screen k s).turn
  legal₀ := (hue_screen k s).legal_turn
  transmits M h d := (hue_screen k s).transmit k.reg.vivid
    (k.reg.panel.etched k.reg.clean) (s := z.h)
    (by trop) (by trop only [k.reg.small]) M h _

open scoped Classical in
theorem command_scalar {x : z.k.K} (h : NF.Whole x) {l : Scale} (gl : k.g ≤ l) (lg : l ≤ z.G)
    (M : (k.screen s).Sub)
    (low : ∀ d, l.Tiny (((k.spin s d).image M).leak M)) :
    l.Tiny (((k.command s (z.scalar x)).image M).leak M) := by
  obtain ⟨a,e⟩ := k.reg.capture _ h
  have b : k.command s (z.scalar x) = hue k s a := by
    unfold command hue
    congr 1
    funext i
    exact act_agree k s i (k.reg.whole _ _) (e i)
  rw [b]
  exact (hue_screen k s).transmit k.reg.vivid (k.reg.panel.etched k.reg.clean)
    lg (by trop only [gl,k.reg.small]) M (fun d _ => low d) a

open scoped Classical in
/-- Cost is rotation price. -/
theorem cost_eq (U) : k.cost s U = (wheel k s).price (k.read s U) := rfl

end OAI.NumberTheory.RankCircuits.SQ.Setup.Sail
