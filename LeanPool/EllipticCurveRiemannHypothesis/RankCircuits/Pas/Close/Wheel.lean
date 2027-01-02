/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Pas.Compression.Half
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Pas.RebateSeam
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete

/-! # Ranges of sizes and admissible turns -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX HX.Obj VF Assembly Pas

namespace Pas

local notation "qq" => Q 10000000

/-- The size `m` divided by `pencilWidth`. -/
@[internal,trop_unfold] def turnRate (m : ℕˢ) := m / pencilWidth

/-- The size `m` lies between `qq ^ 18 * pencilWidth` and `volLong`. -/
@[internal,trop_unfold] def Range (m : ℕˢ) :=
  qq ^ (18:ℕ) * pencilWidth ≤ (m:ℝˢ) ∧ (m:ℝˢ) ≤ volLong

/-- The integer `t` satisfies `drive * t ≼ shearBase` at the scale `Q 5000000`. -/
@[trop_unfold] def Turn (t : ℤˢ) := drive * (t:ℝˢ) ≼ₐ[Q 5000000] shearBase

/-- We bill returns at t via roll by **minus** t, so that bit
compression always bills the return at half the length itself. -/
@[internal] def back (S : NSA.Obj.{0}) (t : ℤˢ) := -(iconst S t)

variable {m : ℕˢ} {s : Slot} {t : ℤˢ} {p : HPrime}

lemma Range.limit (h : Range m) : (m:ℝˢ) ≤ volLong := h.2
lemma Range.vol (h : Range m) : Vol m := by trop

lemma Range.priced (h : Range m) : PriceRate (turnRate m) := by
  unfold PriceRate turnRate
  rw [le_div_iff₀ (by trop only), div_le_iff₀ (by trop only), mul_comm (qq ^ (20:ℕ)),
      ← volLong_real]
  exact h

lemma Turn.size (h : Turn t) : (t:ℝˢ) ≼ₐ[pasFuel] pencilWidth := by trop

lemma Turn.ready {S} (h : Turn t) (x : HP S (HFin m)) (hm : Vol m) :
    Pas.Ready x (back S t) := (Ready.const hm x h.size).neg

lemma turn_size (hm : (m : ℝˢ) ≤ volLong) : Turn m := by
  unfold Turn; push_cast; trop

lemma range_long : Range volLong := by trop

/-- Compression depth room. -/
@[trop_unfold] def Thin (m : ℕˢ) (p : HPrime) (e : ℕˢ) :=
  p.num * e ≤ m / (2:ℝˢ)

lemma Thin.le {e} (h : Thin (2 * m) p e) : p.nat * e ≤ m+1 := by
  unfold Thin at h
  push_cast at h
  rw [mul_div_cancel_left₀ _ (by norm_num)] at h
  have : p.nat * e ≤ m := by
    unfold HPrime.num at h; exact_mod_cast h
  exact le_trans this (by standardize; omega)

/-- The quantity `shallow` at the turn rate of `m` and the prime `p`. -/
abbrev seep (m : ℕˢ) (p : HPrime) := shallow (turnRate m) p

lemma thin_seep (hm : Range m) (hp : InPacket p) : Thin m p (seep m p) := by
  have e : turnRate m * pencilWidth = m := div_mul_cancel₀ _ (by trop only)
  have k := shallow_est (turnRate m) p
  rw [e] at k
  unfold seep
  have d : p.num ≤ m / (4:ℝˢ) := by trop only [hm,hp]
  unfold Thin; cash only [k.2,d,p.num_pos]

variable {e : ℕˢ}
lemma Thin.lower (h : Thin m p e) (hm : Range m) (hp : InPacket p) :
    e ≤ Shore.inside.deep := by
  exact_mod_cast (show (e:ℝˢ) ≤ Shore.inside.deep by trop)

attribute [local trop_trigger hintCast] hintCast_hnatCast

lemma fare_seep (z : Archive) (hm : Range m) (hp : InPacket p) :
    1 ≼ₐ[Q 20000000] z.main.fare p (seep m p) := by unfold seep; trop

lemma hold_seep (z : Archive) (hm : Range m) (hp : InPacket p) (hs : s.Good gS) :
    Hold z s p (seep m p) :=
  ⟨hs,hp,by trop only [hm,hp,thin_seep hm hp],fare_seep z hm hp⟩

end Pas

namespace Assembly.Cab
open Shore
variable {z : Archive} {F : Cab z} {s : Slot} {p : HPrime} {q r : HParam}
variable {m e : ℕˢ} {t : ℤˢ}
local notation "Axis" n:max => HP z.Spect (HFin n)

lemma Radar.sonar (h : F.Radar s p q) (hm : Range m) (thin : Thin m p e)
    (fare : 1 ≼ₐ[Q 20000000] z.main.fare p e) :
    F.Sonar s p e q :=
  ⟨h,⟨h.good,h.packet,by trop only [hm,h.packet,thin],fare⟩,thin.lower hm h.packet⟩

lemma Radar.seeping (h : F.Radar s p q) (hm : Range m) :
    F.Sonar s p (seep m p) q :=
  h.sonar hm (thin_seep hm h.packet) (fare_seep z hm h.packet)

/-- The torch roll of `F` on port `x` by the steps `back z.Spect t`. -/
abbrev furl (F : Cab z) (s) (x : Axis m) (t) := F.torch.roll s x (back z.Spect t)

@[legal] lemma legal_furl (F : Cab z) : Legal (fun m => furl (m:=m) F) := by
  unfold furl; legal

lemma caravan_furl (F : Cab z) (hm : Vol m) (x : Axis m) (ht : Turn t) :
    Caravan (fun s => F.furl s x t)
      (fun _ _ K => K.roll F.torch x (back z.Spect t)) :=
  Caravan.roll F.torch (ht.ready x hm)

lemma neat_furl (F : Cab z) (s) (x : Axis m) (t) : Neat (F.furl s x t) :=
  Neat.roll ..

/-- Cold short toll, billing a single full-length step. -/
def shortToll (F : Cab z) (s) (q) (x : Axis m) :=
  bite (F.furl s x m • F.lamp s q) (F.lamp s q)

@[legal] lemma legal_shortToll (F : Cab z) : Legal (fun m => shortToll (m:=m) F) := by
  unfold shortToll bite; legal

end Assembly.Cab
end OAI.NumberTheory.RankCircuits
