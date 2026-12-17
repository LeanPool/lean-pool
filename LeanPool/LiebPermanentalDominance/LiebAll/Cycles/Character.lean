/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Support
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Endpoints
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.Support

/-! # Cycle coefficients for the normalized Specht character

The support moment used in the cycle estimate agrees with the tableau
support mass. Character orthogonality gives the complementary endpoint
bound for supports above the order where growth estimates stop.
-/

public section

namespace LiebAll.Cycles

open Equiv Lieb Real

variable {l n k lo hi : ℕ}

/-- Absolute value of the normalized character restricted to the first
`l` letters. -/
@[expose] noncomputable def charNorm (p : Nat.Partition n) (hl : l ≤ n)
    (f : Perm (Fin l)) : ℝ :=
  ‖spechtChar p (embedPerm hl f) / spechtChar p 1‖

theorem energy_charNorm (p : Nat.Partition n) (hl : l ≤ n) :
    energy l (charNorm p hl) = Tableau.supportMass p hl := by
  rw [energy, Tableau.supportMass, div_eq_inv_mul]
  rfl

/-- A hook estimate at the actual order is enough for a uniform bound
throughout the band. -/
theorem supportMass_le_endpoints (p : Nat.Partition n)
    (hlo : lo ≤ n) (hhi : n ≤ hi) (hl : l ≤ n) (hl' : 0 < l)
    {a : ℝ} (h : (n.factorial : ℝ) / (sytCount (YoungDiagram.ofPartition p) : ℝ) ^ 2 ≤
      exp (a * n)) :
    Tableau.supportMass p hl ≤ max (hookCost a l (max lo l)) (hookCost a l hi) := by
  apply le_trans _ (hookCost_le_endpoints a (le_max_right _ _) (max_le hlo hl) hhi)
  apply (Tableau.supportMass_le p le_rfl hl hl').trans
  rw [Tableau.moment_self]
  exact div_le_div_of_nonneg_right ((sub_le_self _ zero_le_one).trans h) (Nat.cast_nonneg _)

/-- The uncharged coefficient, before division by `k!` in the series. -/
@[expose] noncomputable def charCoeff (p : Nat.Partition n) (hl : l ≤ n)
    (k : ℕ) (M R : ℝ) : ℝ :=
  R * k.factorial * M^(l-2*k) * mass l k (charNorm p hl)

/-- The rounded contribution at one support and cycle count.
`R` is the matching factor and `V` includes any positive rescaling applied
to that cycle count. -/
theorem charCoeff_le_roundedTerm (p : Nat.Partition n) (hl : l ≤ n) (hk : 2 * k ≤ l)
    {M R V C : ℝ} (hM : 0 < M) (hR : 0 ≤ R) (hV : 0 ≤ V)
    (hC : Tableau.supportMass p hl ≤ C)
    {c u v : ℕ} (hc : (8 / M ^ 2) ^ k * (V * R) ≤ c) (hv : 0 < v)
    (hcost : C * (M ^ 2 / 8) ^ l / l.factorial ≤ u / (v : ℝ)) :
    V * charCoeff p hl k M R ≤ roundedTerm l k c u v := by
  rw [charCoeff, ← mul_assoc, ← mul_assoc, ← mul_assoc]
  exact mass_le_roundedTerm l k (charNorm p hl) hk hM (mul_nonneg hV hR)
    ((energy_charNorm p hl).trans_le hC) hc hv hcost

end LiebAll.Cycles
