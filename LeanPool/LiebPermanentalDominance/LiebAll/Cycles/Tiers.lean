/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.TierShape
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Mesh961
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Mesh1296
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Mesh2401
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Mesh6400

/-! # Width ratios and comparisons for the four order ranges -/

public section

namespace LiebAll.Cycles.Mesh

open Lieb YoungDiagram Real Tableau Bands

/-- The scaled ratio of width to height required at each infinite-order tier. -/
@[expose] def widthFactor (n : ℕ) : ℕ :=
  if n ≤ 1295 then 2500 else if n ≤ 2400 then 2680 else if n ≤ 6399 then 3080 else 4076

theorem valid961 : tier961.Valid := by
  constructor
  all_goals first
    | exact hook_check (by decide +kernel) (by decide +kernel)
    | norm_num [tier961, fraction, coeff]

theorem valid1296 : tier1296.Valid := by
  constructor
  all_goals first
    | exact hook_check (by decide +kernel) (by decide +kernel)
    | norm_num [tier1296, fraction, coeff]

theorem valid2401 : tier2401.Valid := by
  constructor
  all_goals first
    | exact hook_check (by decide +kernel) (by decide +kernel)
    | norm_num [tier2401, fraction, coeff]

theorem valid6400 : tier6400.Valid := by
  constructor
  all_goals first
    | exact hook_check (by decide +kernel) (by decide +kernel)
    | norm_num [tier6400, fraction, coeff]

theorem compare_of_checks {n : ℕ} {p : Nat.Partition n}
    {t : Tier} {z : Cell} {u : Targets} {d : Band} {as : List Strip}
    (hs : t.Shape p) (hc : check t 5 as = true) (hf : Checked t z u d)
    {A : Matrix (Fin n) (Fin n) ℂ} (hdiag : ∀ i, A i i = 1)
    {H x : ℝ} (hH : 0 ≤ H) (hx : 0 ≤ x)
    (hsigned : SignedHypothesis A H x (15 / 4) (matchCap n))
    (hmin : 220 ≤ z.lo) (hlo : z.lo ≤ n) (hhi : z.hi ≠ 0 → n ≤ z.hi)
    (ht : z.hi ≠ 0 →
      (Machine.Data.generalTest
        ⟨z.lo, z.hi, (t.w, 1000), (t.U, 1000000), (t.c, 1000), (0, 1)⟩ z u = true)) :
    (normImmanant p A).re ≤ exp (H + envelope n x) := by
  exact immanant_le_of_front hs.toBounds hc hdiag hH hx hsigned
    (hf.front_le (hs.data hmin hlo hhi ht) hx)

end LiebAll.Cycles.Mesh
