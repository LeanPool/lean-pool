/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Assembly.Reduction
public import LeanPool.LiebPermanentalDominance.LiebAll.Assembly.Width
public import LeanPool.LiebPermanentalDominance.LiebAll.Assembly.Permanent
import LeanPool.LiebPermanentalDominance.Lieb.Rep.SchurWeyl
import LeanPool.LiebPermanentalDominance.Lieb.Permanent.BlockPermanent

/-! # Final reduction by height and order -/

public section
namespace Lieb.AllOrders
open Matrix YoungDiagram Lieb.Frame LiebAll.Cycles
open scoped ComplexOrder

theorem finish (hplan : ValidSchedule)
    (small : ∀ {n : ℕ} (p : Nat.Partition n),
      144 ≤ n → n ≤ 528 → 12 ≤ (ofPartition p).colLen 0 →
      (∀ i < (ofPartition p).colLen 0, (ofPartition p).colLen 0 ≤ (ofPartition p).rowLen i) →
      (ofPartition p).rowLen 0 ≤ LiebAll.Rank.widthBound n ((ofPartition p).colLen 0) →
      ∀ A : Mat n, A.PosSemidef → (∀ i, A i i = 1) →
        (normImmanant p A).re ≤ A.permanent.re)
    (large : ∀ {n : ℕ} (p : Nat.Partition n),
      961 ≤ n →
      (∀ i < (ofPartition p).colLen 0, (ofPartition p).colLen 0 ≤ (ofPartition p).rowLen i) →
      1000 * (ofPartition p).rowLen 0 ≤ Mesh.widthFactor n * (ofPartition p).colLen 0 →
      ∀ A : Mat n, A.PosSemidef → (∀ i, A i i = 1) →
        (normImmanant p A).re ≤ A.permanent.re)
    (n : ℕ) (hn : 1 ≤ n) (A : Mat n) (ha : A.PosSemidef) (p : Nat.Partition n) :
    (normImmanant p A).im = 0 ∧ A.permanent.im = 0 ∧
      (normImmanant p A).re ≤ A.permanent.re := by
  refine ⟨normImmanant_im_eq_zero_of_posSemidef p ha,
    permanent_im_eq_zero_of_posSemidef ha, ?_⟩
  by_contra! hv
  obtain ⟨B,μ,hb,hd,hgt,hmax,hmin,hrow,_,hh,hsq,hw⟩ := counterexample hn ha hv
  let h := (ofPartition μ).colLen 0
  let r := h-1
  have he : h = r+1 := (Nat.sub_add_cancel (by change 1 ≤ (ofPartition μ).colLen 0; omega)).symm
  have hr : 11 ≤ r := Nat.le_sub_one_of_lt hh
  have h₁ := narrow hplan μ he rfl hr (by rw [← he]; exact hrow) B hb hmax hmin hw
  rw [← he] at h₁
  apply hgt.not_ge
  have hn' : 144 ≤ n := by nlinarith
  rcases le_or_gt n 528 with h₂|h₂
  · exact small μ hn' h₂ hh hrow (h₁.1 h₂) B hb hd
  rcases le_or_gt n 960 with h₃|h₃
  · exact large_comparison μ h₂ h₃ hh hrow (h₁.2.1 h₂ h₃) B hb hd
  exact large μ h₃ hrow (h₁.2.2 h₃) B hb hd

end Lieb.AllOrders
