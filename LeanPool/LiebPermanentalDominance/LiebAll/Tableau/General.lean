/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.Endpoint
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.Bridge

/-! # A short-character test with no restriction on the width -/

public section

namespace Lieb.Tableau
namespace Machine.Data

open YoungDiagram Frac LiebAll.Cycles.Bands

variable {n : ℕ} {d : Data}

/-- The general endpoint chord can be used for any nonnegative cap. -/
@[expose] def generalMoments (d : Data) (j : ℕ) : Box :=
  let a := ofPair d.a
  let e := ofPair d.first
  let f := ofPair d.last
  let B := d.second
  let top := 1 + d.slopeAt j * B
  match j with
  | 0 => box 1 1
  | 1 => box f e
  | 2 => box (f*f-1) (B-1)
  | 3 => box (upper (-top) (upper (-(ofPair (109,100))) (-2*e)))
      (lower top (lower (a*B-2*f) (upper ((a*a-2)*e) ((a*a-2)*f))))
  | _ => box (upper (-top) (-(ofInt (j+1)))) top

theorem Bounds.generalMoments {p : Nat.Partition (n + 1)} {z : ℝ} (hb : d.Bounds p z) (j : ℕ) :
    (d.generalMoments j).Contains ↑(starMean p z (fun x => starValue x j)) := by
  match j with
  | 0 =>
    have h : starMean p z (fun x => starValue x 0) = 1 := by
      simp [starMean, starValue, sum_parentWeight]
    rw [h]
    exact box_contains (by simp : (1 : Frac).val ≤ 1) (by simp : (1 : ℝ) ≤ (1 : Frac).val)
  | 1 =>
    change (box _ _).Contains _
    apply box_contains
    · rw [val_ofPair]; exact hb.low
    · rw [val_ofPair]; exact hb.high
  | 2 =>
    have h := starMean_degree_two hb.low (by unfold ratio; positivity) hb.sq
    change (box _ _).Contains _
    apply box_contains
    · simpa only [val_mul, val_sub, val_one, val_ofPair, pow_two] using h.1
    · simpa only [val_sub, val_one] using h.2
  | 3 =>
    have ht := abs_le.mp (hb.endpoint_tail (by decide : 2 ≤ 3))
    have hl := starMean_degree_three_lower (fun q hq => (hb.support q hq).1) hb.high
    have hu := starMean_degree_three_upper hb.support (by unfold ratio; positivity)
      hb.low hb.high hb.sq
    change (box _ _).Contains _
    apply box_contains
    · simp only [val_upper, val_neg, val_ofPair, val_add, val_mul, val_one, val_ofNat]
      apply max_le ht.1
      rw [show ratio (109,100) = 1.09 by norm_num [ratio]]
      exact hl
    · simp only [val_lower, val_upper, val_mul, val_sub, val_add, val_ofNat, val_one, val_ofPair]
      exact le_min ht.2 (by simpa only [pow_two] using hu)
  | j+4 =>
    have ht := abs_le.mp (hb.endpoint_tail (by omega : 2 ≤ j+4))
    change (box _ _).Contains _
    apply box_contains
    · rw [val_upper]
      apply max_le
      · simpa only [val_neg, val_add, val_mul, val_one] using ht.1
      · rw [val_neg, val_ofInt, Int.cast_add, Int.cast_one, Int.cast_natCast]
        exact starMean_lower (fun q hq => (hb.support q hq).1) _
    · simpa only [val_add, val_mul, val_one] using ht.2

/-- The interval machine input built from general moment bounds on the order range. -/
@[expose] def generalInput (d : Data) : Input := ⟨d.lo, d.hi, d.generalMoments⟩

/-- Checks the coefficients and energy bounds using the general moment input. -/
@[expose] def generalTest (d : Data) (z : Cell) (t : Targets) : Bool :=
  decide (20 ≤ d.lo) &&
    check {z with lo := d.lo, hi := d.hi} t (Wide.read (Wide.loop d.generalInput 20))

theorem Spec.generalAdmissible {p : Nat.Partition n} (hd : d.Spec p) (hlo : 0 < d.lo)
    (hrow : ∀ i < (ofPartition p).colLen 0, (ofPartition p).colLen 0 ≤ (ofPartition p).rowLen i) :
    Admissible d.generalInput p (invRoot n) 20 := by
  have hn := hlo.trans_le hd.lower
  refine ⟨hlo, hd.lower, hd.upper, invRoot_sq hn, ?_⟩
  cases n with
  | zero => omega
  | succ n =>
    intro i j _
    rw [invRoot, markedTrace_starPoly]
    exact (hd.bounds hlo hrow).generalMoments j

theorem Spec.generalEstimates {p : Nat.Partition n} {z : Cell} {t : Targets}
    (hd : d.Spec p) (ht : d.generalTest z t = true)
    (hrow : ∀ i < (ofPartition p).colLen 0, (ofPartition p).colLen 0 ≤ (ofPartition p).rowLen i) :
    Estimates p z t := by
  obtain ⟨hlo, htest⟩ := Bool.and_eq_true_iff.mp ht
  have hm := of_decide_eq_true hlo
  have hpos : 0 < d.generalInput.lo := by change 0 < d.lo; omega
  have hpos' : 0 < d.generalInput.hi := by
    change 0 < d.hi
    exact (show 0 < d.lo by omega).trans_le (hd.lower.trans hd.upper)
  rw [Wide.read_loop _ hpos hpos'] at htest
  have hv := (hd.generalAdmissible (by omega) hrow).run 20
  obtain ⟨he, hs⟩ := check_sound hv (z := {z with lo := d.lo, hi := d.hi}) hm
    hd.lower hd.upper htest
  refine ⟨?_, hs⟩
  intro j hj
  match j with
  | 0 | 1 | _+2 => exact he _ hj

end Machine.Data

end Lieb.Tableau
