/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Assembly.Infinite
public import LeanPool.LiebPermanentalDominance.LiebAll.Assembly.Reduction
import LeanPool.LiebPermanentalDominance.Lieb.Rep.SchurWeyl
import LeanPool.LiebPermanentalDominance.Lieb.Permanent.BlockPermanent

/-! # The order range needing no refined width certificates -/

public section
namespace Lieb
open scoped ComplexOrder
open YoungDiagram AllOrders

theorem normImmanant_le_permanent_of_ge_6400 :
    ∀ n : ℕ, 6400 ≤ n → ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef →
      ∀ p : Nat.Partition n,
        (normImmanant p A).im = 0 ∧ A.permanent.im = 0 ∧
          (normImmanant p A).re ≤ A.permanent.re := by
  intro n hn A ha p
  refine ⟨normImmanant_im_eq_zero_of_posSemidef p ha,
    permanent_im_eq_zero_of_posSemidef ha, ?_⟩
  by_contra! hv
  obtain ⟨B,μ,hb,hd,hgt,_,_,hrow,_,_,_,hw⟩ := counterexample (by omega) ha hv
  refine hgt.not_ge (infinite_comparison μ (by omega) hrow ?_ B hb hd)
  unfold LiebAll.Cycles.Mesh.widthFactor
  split_ifs <;> omega

end Lieb
