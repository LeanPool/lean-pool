/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.MomentProof
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.Estimates

/-! # From a shape interval to the short-support estimates -/

public section

namespace Lieb.Tableau
namespace Machine

open YoungDiagram LiebAll.Cycles.Bands

variable {n c : ℕ} {p : Nat.Partition n} {d : Data} {z : Cell} {t : Targets}

theorem Data.Spec.admissible (hd : d.Spec p) (hlo : 0 < d.lo) (hc : d.chord c = true)
    (hrow : ∀ i < (ofPartition p).colLen 0, (ofPartition p).colLen 0 ≤ (ofPartition p).rowLen i) :
    Admissible (d.machine c) p (invRoot n) 20 := by
  have hn := hlo.trans_le hd.lower
  refine ⟨hlo, hd.lower, hd.upper, invRoot_sq hn, ?_⟩
  cases n with
  | zero => omega
  | succ n =>
    intro i j _
    rw [invRoot, markedTrace_starPoly]
    exact (hd.bounds hlo hrow).moments hc j

theorem Data.Spec.estimates (hd : d.Spec p) (ht : d.test c z t = true)
    (hrow : ∀ i < (ofPartition p).colLen 0, (ofPartition p).colLen 0 ≤ (ofPartition p).rowLen i) :
    Estimates p z t := by
  obtain ⟨h, htest⟩ := Bool.and_eq_true_iff.mp ht
  obtain ⟨hlo, hc⟩ := Bool.and_eq_true_iff.mp h
  have hm := of_decide_eq_true hlo
  have hpos : 0 < (d.machine c).lo := by change 0 < d.lo; omega
  have hpos' : 0 < (d.machine c).hi := by
    change 0 < d.hi
    exact (show 0 < d.lo by omega).trans_le (hd.lower.trans hd.upper)
  rw [Wide.read_loop _ hpos hpos'] at htest
  have hv := (hd.admissible (by omega) hc hrow).run 20
  obtain ⟨he, hs⟩ := check_sound hv (z := {z with lo := d.lo, hi := d.hi}) hm
    hd.lower hd.upper htest
  refine ⟨?_, hs⟩
  intro j hj
  match j with
  | 0 | 1 | _+2 => exact he _ hj

end Machine
end Lieb.Tableau
