/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gate.Tag.Seal
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gate.Song.Response
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Spindle.Prism
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.W.Rules

/-! # Slot and play blocks of posters -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart

open Theater Frame
variable {t : Theater} {r : Shard}

open OAI.NumberTheory.RankCircuits.Spectrum

open Housing
namespace Theater

variable {F : t.Frame r}

open scoped Classical in
/-- The pair of tracks obtained by multiplying both components of `x` by `t.slotMul r s`. -/
abbrev slotPlay (s) (x : F.Duet) :=
  (x.fst.map (t.slotMul r s)).pair (x.snd.map (t.slotMul r s))

open scoped Classical in
/-- The pair of tracks obtained by playing `b` with table `a` on both components of `x`. -/
abbrev playPair (b : F.Band) (a) (x : F.Duet) :=
  (b.play a x.fst).pair (b.play a x.snd)

open scoped Classical in
lemma slotBlock {s} (hs : Scalar t.stock s) (x : F.Duet) (i z) :
    t.block i z ∘ (slotPlay s x).sig =
      ∑ᶠ u, s z u • (t.block i u ∘ x.sig) := by
  let := Fintype.ofFinite t.stock.slot
  funext v a
  rw [finsum_eq_sum_of_fintype,Finset.sum_apply,Finset.sum_apply,← finsum_eq_sum_of_fintype]
  cases a with
  | inl k => exact t.slotMul_coord r hs (x.fst.sig v i) z k
  | inr k => exact t.slotMul_coord r hs (x.snd.sig v i) z k

open scoped Classical in
lemma playBlock (b : F.Band) (a) (x : F.Duet) (i z) :
    t.block i z ∘ (playPair b a x).sig =
      ∑ᶠ v : t.stock.Y × t.stock.slot, a z v.2 v.1 •
        Item.blot (t.area i z) (t.block i v.2 ∘ x.sig) (t.mic b.mic i v.1) := by
  let := Fintype.ofFinite t.stock.slot
  let := Fintype.ofFinite t.stock.Y
  rw [FSum.prod]
  funext v j
  rcases j with k|k
  · change t.ear _ (i,z,k) (t.wave b.mic a x.fst.sig) v = _
    rw [wave_note]
    simp only [finsum_eq_sum_of_fintype, Finset.sum_apply]; rfl
  · change t.ear _ (i,z,k) (t.wave b.mic a x.snd.sig) v = _
    rw [wave_note]
    simp only [finsum_eq_sum_of_fintype, Finset.sum_apply]; rfl

variable {A : t.Item} {x : F.Duet}

open scoped Classical in
lemma poster_slot (h : Seal A x) {s} (hs : Scalar t.stock s) :
    Poster A (slotPlay s x) := by
  intro i z
  rw [slotBlock hs]
  have c : (Nat.card t.stock.slot : ℝ) ≤ t.eps⁻¹ := by gpay geometry t [t.fits.count_slot]
  refine glyph_sum c fun u => glyph_trit (hs.trit ..) fun n => ?_
  rw [Stage.area, hs.color n]
  exact (h i u).draft.mono
    (le_add_of_nonneg_right (mul_nonneg (by norm_num) t.eps_pos.le)) t.face_bulk (t.mist_nn _)

open scoped Classical in
/-- Apply wave to a seal: still suitable for guard test against
another seal. -/
lemma poster_play (est : Estate t.kit)
    (h : Seal A x) (b : F.Band) {a} (ha : Gate t.stock a) :
    Poster A (playPair b a x) := by
  intro i z
  rw [playBlock]
  have c : (Nat.card (t.stock.Y × t.stock.slot) : ℝ) ≤ t.eps⁻¹ := by
    rw [Nat.card_prod]
    gpay geometry t [t.fits.count_slot,t.fits.count_brick]
  refine glyph_sum c fun v => glyph_trit (ha.trit ..) fun n => ?_
  refine (h i v.2).dye est (fuel_flake (A := t.fire 0) est b.mic i.1 v.1)
    (b.live.map fun y => y i.1 v.1) (grazes_slice ?_)
  intro p hp q hq hz s
  exact (ha.range t.valid t.fits (t.offset_le _) n hp hq hz s).2.trans (by gpay geometry t)

end Theater
end OAI.NumberTheory.EllipticRank.Gate
