/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.Kayak.Stable

/-! # Roads chosen by flips -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XTR.Kayak
open NSA Growth Tally

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current

/-- The type `Toss rounds` of flips, one coin per round. -/
abbrev Flip := Toss rounds

open scoped Classical in
/-- The mask `left t p` if the bit `b` is false and `rhs t p` otherwise. -/
def choose (t) (p) (b : Bit) := if b = std false then left t p else rhs t p
open scoped Classical in
@[legal] theorem legal_choose : Legal choose := by unfold choose; legal

open scoped Classical in
theorem getRoad :
    ∃ R : fixed ℕ ⟶ᵢ Stream ⟶ᵢ Flip ⟶ᵢ Mask, ∀ t w b i,
      i ∈ R t w b ↔ i ∈ bulk ∨ ∃ j : Time, t ≤ hval j ∧ i ∈ choose (hval j) (w j) (b j) := by
  unfold choose left rhs
  standardize
  exact ⟨fun t w b => Finset.univ.filter _,fun _ _ _ _ =>
    Finset.mem_filter.trans ((and_iff_right (Finset.mem_univ _)))⟩

open scoped Classical in
/-- Bulk + a block from each round from t onwards (memoize choices in b). -/
def road (t : ℕˢ) (w : Stream) (b : Flip) := getRoad.choose t w b
open scoped Classical in
@[legal] theorem legal_road : Legal road := by unfold road; legal

open scoped Classical in
theorem mem_road {t w b i} :
    i ∈ road t w b ↔ i ∈ bulk ∨ ∃ j : Time, t ≤ hval j ∧ i ∈ choose (hval j) (w j) (b j) :=
  getRoad.choose_spec ..

open scoped Classical in
theorem bulk_road {t w b} : bulk ⊆ road t w b :=
  fun _ h => mem_road.mpr (.inl h)

open scoped Classical in
theorem clear_road {t w b i} (m : t ≤ rounds) (h : i ∈ road t w b) :
    i ∉ deck ∧ i ∉ past t := by
  rcases mem_road.mp h with u | ⟨j,l,c⟩
  · exact ⟨fun e => not_bulk e u, fun e => bulk_clear u (past_mono m e)⟩
  obtain ⟨a,n⟩ := HFinset.mem_sdiff.mp (show i ∈ past (hval j+1) \ past (hval j) by
    unfold choose at c; split at c
    · exact (blocks ..).1 c
    · exact (blocks ..).2.1 c)
  exact ⟨fun e => deck_clear e _ a, fun e => n (past_mono l e)⟩

open scoped Classical in
theorem road_congr {t} {w w' : Stream} {b b' : Flip}
    (hw : ∀ j, t ≤ hval j → w j = w' j)
    (hb : ∀ j, t ≤ hval j → b j = b' j) :
    road t w b = road t w' b' := by
  apply HFinset.ext; intro
  rw [mem_road,mem_road]
  refine or_congr Iff.rfl (exists_congr fun j => ?_)
  by_cases m : t ≤ hval j <;> simp [m,hw,hb]

open scoped Classical in
theorem road_step (i : Time) (w b) :
    road (hval i) w b =
      road (hval i+1) w b ∪ choose (hval i) (w i) (b i) := by
  apply HFinset.ext; intro j
  rw [mem_road,HFinset.mem_union,mem_road]
  have a (k : Time) : hval i ≤ hval k ↔ hval i+1 ≤ hval k ∨ k = i := by standardize; omega
  simp only [a, or_and_right, exists_or, exists_eq_left, or_assoc]

open scoped Classical in
theorem road_fresh (i : Time) (w b p) :
    road (hval i + 1) (put w i p) b = road (hval i + 1) w b := by
  apply road_congr _ (by simp)
  intro j l; exact put_other _ _ (by standardize with l; omega)

open scoped Classical in
theorem road_toss (i : Time) (w b p) :
    road (hval i) w (put b i p) =
      road (hval i + 1) w b ∪ choose (hval i) (w i) p := by
  rw [road_step,put_here]
  rw [show road (hval i+1) w (put b i p) = road (hval i+1) w b from
    road_congr (by simp) (fun j l => put_other _ _ (by standardize with l; omega))]

open scoped Classical in
theorem mean_toss (i : Time) (w : Stream) (d : Mask → G.R) (ld : Legal d := by legal) :
    ravg (fun b => d (road (hval i) w b)) =
    ravg (fun b => (d (road (hval i+1) w b ∪ left (hval i) (w i))
      + d (road (hval i+1) w b ∪ rhs (hval i) (w i)))/2) := by
  have n : (std true : Bit) ≠ std false := by standardize; decide
  rw [ravg_put i _]
  congr 1; funext
  rw [ravg_bit _]; simp [road_toss,choose,n]

end OAI.NumberTheory.RankCircuits.XTR.Kayak
