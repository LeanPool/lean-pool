/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Information.Quadratic
public import LeanPool.LiebPermanentalDominance.LiebAll.Response.Basic
import LeanPool.LiebPermanentalDominance.LiebAll.Deletion.Two

/-! # The quadratic permanent bound at squared row cap 11/4 -/

public section
namespace Lieb.Frame
open Matrix Finset Real
open scoped ComplexOrder

variable {n : ℕ} {A V : Mat n} {q : Fin n → ℝ}

theorem quadratic (ha : A.PosSemidef) (hd : ∀ i, A i i = 1)
    (hr : ∀ i, rowSq A 1 i ≤ 11 / 4) :
    Response.κ * mass A 1 ≤ log A.permanent.re := by
  match n with
  | 0 | 1 =>
    have hz (i j : Fin _) : off A i j = 0 := by simp [off, Subsingleton.elim i j]
    simpa [mass, rowSq, hz] using log_nonneg (one_le_permanent_of_corr ha hd)
  | _+2 =>
    exact Information.quadratic ha hd
      (fun ht hu i j => Deletion.two_deletion ha hd ht hu i j) hr

theorem quadratic_thin (hd : ∀ i, (V * Vᴴ) i i = 1)
    (hq : ∀ i, 0 ≤ q i) (hu : ∀ i, q i ≤ 1)
    (hr : ∀ i, rowSq (V * Vᴴ) q i ≤ 11 / 4) :
    Response.κ * mass (V * Vᴴ) q ≤ log (thin (V * Vᴴ) q).permanent.re := by
  have he (i) : rowSq (thin (V * Vᴴ) q) 1 i = rowSq (V * Vᴴ) q i := by
    simpa only [rowSq, Pi.one_apply, one_mul] using rowSq_thin (V * Vᴴ) hq i
  have h := quadratic (thin_psd V hu) (thin_diag hd hq)
    (fun i => (he i).trans_le (hr i))
  simpa only [mass, he] using h

end Lieb.Frame
