/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Assembly.Finish
public import LeanPool.LiebPermanentalDominance.LiebAll.Assembly.Infinite
public import LeanPool.LiebPermanentalDominance.LiebAll.Assembly.Small
public import LeanPool.LiebPermanentalDominance.LiebAll.Assembly.Certificates

/-! # Ordinary permanental dominance -/

public section
namespace Lieb.AllOrders
open scoped ComplexOrder

theorem dominance :
    ∀ n : ℕ, 1 ≤ n → ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef →
      ∀ p : Nat.Partition n,
        (normImmanant p A).im = 0 ∧ A.permanent.im = 0 ∧
          (normImmanant p A).re ≤ A.permanent.re :=
  finish validSchedule (@small_comparison) (@infinite_comparison)

end Lieb.AllOrders
