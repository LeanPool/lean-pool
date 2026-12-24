/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Assembly.Base
public import LeanPool.LiebPermanentalDominance.LiebAll.Shift.Calibrate
public import LeanPool.LiebPermanentalDominance.LiebAll.Shift.Checked
public import LeanPool.LiebPermanentalDominance.LiebAll.Response.Condition
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.Large
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.LargePeel

/-! # The unconditional permanent envelope and the comparison at orders 529–960 -/

public section
namespace Lieb.AllOrders
open Matrix YoungDiagram Real Lieb.Frame Phase LiebAll.Cycles LiebAll.Cycles.Bands
    LiebAll.Cycles.Shape
open scoped ComplexOrder

theorem calibrated : Shift.Calibrated := by
  intro u hu
  rcases le_or_gt u 2 with h|h
  · obtain ⟨i,hi,hl,hr⟩ := Shift.locate hu h
    exact Shift.Cell.witness (Shift.good_all i hi) (Shift.pass_all i hi) hl hr h
  exact Shift.witness_far h

theorem loss_free : BaseBound (15/4) (14/100) (59/100) (279849/5000000) :=
  base_bound calibrated Response.condition

theorem permanent_envelope {n : ℕ} (A : Mat n) (ha : A.PosSemidef) (hd : ∀ i, A i i = 1) :
    ∃ H x : ℝ, 0 ≤ H ∧ 0 ≤ x ∧ SignedHypothesis A H x (15/4) (matchCap n) ∧
      ∀ m : ℕ, n ≤ m → exp (H + envelope m x) ≤ A.permanent.re :=
  frame_comparison loss_free A ha hd

theorem large_comparison {n : ℕ} (p : Nat.Partition n)
    (hl : 529 ≤ n) (hu : n ≤ 960) (hh : 12 ≤ (ofPartition p).colLen 0)
    (hrow : ∀ i < (ofPartition p).colLen 0, (ofPartition p).colLen 0 ≤ (ofPartition p).rowLen i)
    (hwide : (ofPartition p).rowLen 0 ≤ LiebAll.Rank.upperWidth n ((ofPartition p).colLen 0))
    (A : Mat n) (ha : A.PosSemidef) (hd : ∀ i, A i i = 1) :
    (normImmanant p A).re ≤ A.permanent.re := by
  obtain ⟨H,x,hH,hx,hs,henv⟩ := permanent_envelope A ha hd
  obtain ⟨m,hm,h⟩ := immanant_le_large p rfl hl hu hh hrow hwide
    (fun he => Tableau.Machine.estimates_large he hrow) hd hH hx hs
  exact h.trans (henv m hm)

end Lieb.AllOrders
