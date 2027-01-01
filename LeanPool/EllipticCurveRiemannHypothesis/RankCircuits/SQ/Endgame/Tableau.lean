/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Endgame.Money
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Eng.Contract
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Relay.Family

/-! # Scales and sums of a tableau -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Eng

open Growth NSA Tally HX HX.Obj Square Square.Curve Setup Meter

open scoped Square.CastFees HX.Sizes DeckSums Sweep.SumPlus

variable {z : Station} {k : Setup z} {I : Type} [Fintype I]
open scoped Classical in
/-- Basic ENG data. One board with payment. -/
structure Tableau (k : Setup z) (I : Type) [Fintype I] extends Board z I where
  /-- The scale `m` of the tableau. -/
  m : Scale
  /-- The internal real parameter `ε` of the tableau. -/
  ε : ℝˢ
  /-- The internal real parameter `lam` of the tableau. -/
  lam : ℝˢ
  /-- The internal real parameter `b` of the tableau. -/
  b : ℝˢ
  /-- The internal real parameter `τ`, used in the anchor payment condition `pay`. -/
  τ : ℝˢ
  /-- The anchor slot `a` of the tableau. -/
  a : Slot
  /-- The first flag `X` of the space of the setup. -/
  X : k.space.Flag
  /-- The second flag `Y` of the space of the setup. -/
  Y : k.space.Flag
  /-- The first flag on the object `z.X a` of the anchor slot. -/
  xa : (z.X a).Flag
  /-- The second flag on the object `z.X a` of the anchor slot. -/
  ya : (z.X a).Flag
  /-- The first family of flags on the board. -/
  x : toBoard.Flags
  /-- The second family of flags on the board. -/
  y : toBoard.Flags
  valid : toBoard.Valid k m ε lam b a X Y xa ya x y
  pay : AnchorPay k m ε lam τ a xa ya

namespace Tableau

variable (t : Tableau k I)

open scoped Classical in
/-- A main slot setting. -/
abbrev Flag (i) := (z.X (t.s i)).Flag
open scoped Classical in
/-- Anchor setting. -/
abbrev AN := (z.X t.a).Flag

open scoped Classical in
@[scoped trop_trigger Scale.v] theorem scales :
    1 ≺ t.m.v ∧ ⊥ < t.m ∧ t.m < k.g := by
  xtrop only [t.valid.weather.scales]

open scoped Classical in
@[scoped trop_trigger ε] theorem movement :
    0 < t.ε ∧ t.ε ≺ 1 ∧ t.m.Mod t.ε⁻¹ := t.valid.weather.movement
open scoped Classical in
@[scoped trop_trigger lam] theorem slope :
    0 < t.lam ∧ t.lam ≼ 1 ∧ 1 ≼ t.lam := t.valid.weather.slope
open scoped Classical in
@[scoped trop_trigger b] theorem slow :
    0 < t.b ∧ 1 ≺ t.b ∧ t.b * t.ε ≺ 1 := t.valid.weather.slow
open scoped Classical in
@[scoped trop_trigger τ] theorem allow :
    t.τ ≼ 1 := t.pay.1

open scoped Classical in
@[scoped trop_trigger Board.p] theorem freq (i) :
    0 < t.p i ∧ t.p i ≤ 1/4 ∧ 1 ≼ t.p i := t.valid.fair.active i
open scoped Classical in
@[scoped trop_trigger Board.d] theorem radius (i) :
    0 < t.d i ∧ t.d i ≼ t.ε ∧ t.ε ≼ t.d i := t.valid.fair.radius i

open scoped Classical in
theorem good_m (i) : (t.s i).Good t.m := by
  xtrop only [t.valid.fair.freq i,t.valid.fair.broad i,t.valid.fair.thickness i]

open scoped Classical in
theorem good (i) : (t.s i).Good k.g := by xtrop only [t.good_m i]

open scoped Classical in
@[scoped trop_trigger Slot.mu] theorem volume (i) :
    0 < (t.s i).mu ∧ (t.s i).mu ≼ t.ε ∧ t.ε ≼ (t.s i).mu := by
  xtrop only [t.valid.fair.freq i,t.valid.fair.broad i,t.valid.fair.thickness i]

open scoped Classical in
@[scoped trop_trigger Slot.nu] theorem width (i) :
    0 < (t.s i).nu ∧ (t.s i).nu ≼ t.ε ∧ t.ε ≼ (t.s i).nu := by
  xtrop only [t.valid.fair.freq i,t.valid.fair.broad i,t.valid.fair.thickness i]

open scoped Classical in
@[scoped trop_trigger Fixture.tax] theorem due (i) :
    (t.s i).mu * (t.s i).nu ≤ 2 * k.tax (t.s i) ∧ k.tax (t.s i) ≼ t.ε ^ 2 := by
  xtrop +cash only [t.valid.fair.freq i,t.valid.fair.broad i,t.valid.fair.thickness i,
    show k.tax (t.s i) = k.K * (t.s i).self from rfl]

open scoped Classical in
/-- Vertical weight. -/
def vw (i) := t.α i * (t.s i).mu
open scoped Classical in
/-- Horizontal weight. -/
def hw (i) := t.α i * (t.s i).nu
open scoped Classical in
/-- Main blemish. -/
def blot (i) := t.p i * k.tax (t.s i)

open scoped Classical in
@[scoped trop_trigger vw] theorem vw_size (i) :
    0 < t.vw i ∧ t.vw i ≼ 1 ∧ 1 ≼ t.vw i := by
  unfold vw; xtrop

open scoped Classical in
@[scoped trop_trigger hw] theorem hw_size (i) :
    0 < t.hw i ∧ t.hw i ≼ 1 ∧ 1 ≼ t.hw i := by
  unfold hw; xtrop

open scoped Classical in
@[scoped trop_trigger blot] theorem blot_size (i) :
    0 ≤ t.blot i ∧ t.blot i ≼ t.ε ^ 2 := by
  unfold blot; xtrop

open scoped Classical in
theorem hw_d (i) : t.hw i * t.d i = t.p i * (t.s i).nu / 2 := by
  unfold hw Board.α; field_simp [(t.radius i).1.ne']
open scoped Classical in
theorem vw_d (i) : t.vw i * t.d i = t.p i * (t.s i).mu / 2 := by
  unfold vw Board.α; field_simp [(t.radius i).1.ne']

open scoped Classical in
theorem blot_lower (i) :
    (t.hw i * t.d i) * (t.vw i * t.d i) ≤ t.blot i := by
  rw [hw_d,vw_d,blot]; xtrop +cash [t.p i * k.tax (t.s i), t.p i * ((t.s i).mu * (t.s i).nu)]

open scoped Classical in
/-- Unscaled horizontal, vertical and blemish totals. -/
def H := ∑ i, t.hw i * t.d i
open scoped Classical in
/-- The sum over `i` of `t.vw i * t.d i`. -/
def V := ∑ i, t.vw i * t.d i
open scoped Classical in
/-- The sum over `i` of `t.blot i`. -/
def J := ∑ i, t.blot i

open scoped Classical in
@[scoped trop_trigger H] theorem H_size : 0 ≤ t.H ∧ t.H ≼ t.ε :=
  ⟨Finset.sum_nonneg (fun _ _ => by xtrop), growth_sum _ (fun _ => by xtrop)⟩
open scoped Classical in
@[scoped trop_trigger V] theorem V_size : 0 ≤ t.V ∧ t.V ≼ t.ε :=
  ⟨Finset.sum_nonneg (fun _ _ => by xtrop), growth_sum _ (fun _ => by xtrop)⟩
open scoped Classical in
@[scoped trop_trigger J] theorem J_size : 0 ≤ t.J ∧ t.J ≼ t.ε ^ 2 :=
  ⟨Finset.sum_nonneg (fun _ _ => by xtrop), growth_sum _ (fun _ => by xtrop)⟩

open scoped Classical in
theorem h_eq : t.h t.ε = t.H / t.ε := by
  simp only [Board.h,H,Finset.sum_div,hw_d,div_div]
open scoped Classical in
theorem v_eq : t.v t.ε = t.V / t.ε := by
  simp only [Board.v,V,Finset.sum_div,vw_d,div_div]
open scoped Classical in
theorem j_eq : t.j k t.ε = t.J / t.ε ^ 2 := by
  simp only [Board.j,Board.blemish,J,blot,Finset.sum_div]

open scoped Classical in
@[scoped trop_trigger Slot.mu] theorem thin : t.m.Tiny t.a.mu :=
  t.valid.anchor.thin.1
open scoped Classical in
@[scoped trop_trigger Slot.nu] theorem deep : t.m.Tiny t.a.nu⁻¹ :=
  t.valid.anchor.deep
open scoped Classical in
@[scoped trop_trigger Fixture.tax] theorem cheap :
    t.m.Tiny (k.tax t.a / t.a.nu) := t.valid.anchor.cheap

open scoped Classical in
/-- Unscaled score. -/
def gain (i) (T R : t.Flag i) :=
  t.vw i * (price k t.lam (t.s i) (t.x i) R - price k t.lam (t.s i) (t.x i) T)

open scoped Classical in
theorem score_eq (i T R) :
    t.score k t.ε t.lam i (t.x i) R T = t.gain i T R / t.ε ^ 2 := rfl

open scoped Classical in
/-- Sweep pitch. -/
def η := k.pitch t.m.v

open scoped Classical in
theorem vol_live : k.Live t.m.v := by xtrop

open scoped Classical in
@[scoped trop_trigger η] theorem fine :
    0 < t.η ∧ k.g.Tiny t.η ∧ k.f.Mod t.η⁻¹ := k.pitch_spec t.vol_live

open scoped Classical in
/-- Radius rounded up to pitch. -/
def r (i) := hnceil (t.d i / t.η) * t.η

open scoped Classical in
@[scoped trop_trigger r] theorem r_eq (i) :
    t.d i ≤ t.r i ∧ t.r i =ₐ[t.m.v] t.d i := by
  unfold r; xtrop +cash

open scoped Classical in
theorem r_mark (i) : Mark t.η (t.r i) := mark_mul _

open scoped Classical in
theorem mark : Mark t.η t.m.v := (k.pitchRail t.vol_live).mark

open scoped Classical in
theorem mark_ofNat (n : ℕ) : Mark t.η ((n : ℝˢ)*t.m.v) :=
  t.mark.trans (by simpa using mark_mul (ε := t.m.v) (n:ℕˢ))

end Tableau

end OAI.NumberTheory.RankCircuits.SQ.Eng
