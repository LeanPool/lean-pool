/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteRingFermionSupport.C174FourierBath
public import LeanPool.FiniteRingFermionSupport.C174GramFilters

/-!
# Square Gram filter rows on the finite CAR ring

Summing the translated jumps over every row gives exactly the gain and loss
rates of the normalized Gram feasibility problem.
-/

open Matrix
open scoped BigOperators

@[expose] public section

noncomputable section

namespace C174Fourier

variable {N r : ℕ} [NeZero N]
variable {d : Type*}

local notation "Op" => Matrix d d ℂ
local notation "Filter" => Matrix (Fin r) (Fin r) ℂ

/-- All translates of each loss filter row as individual site jumps. -/
def lossRows (a : Fin N → Op) (W : Filter) (i : Fin r) (j : Fin N) : Op :=
  ∑ s, W i s • siteAnn a (siteAt j s)

/-- All translates of each gain filter row, with conjugated coefficients. -/
def gainRows (a : Fin N → Op) (W : Filter) (i : Fin r) (j : Fin N) : Op :=
  ∑ s, star (W i s) • (siteAnn a (siteAt j s))ᴴ

theorem amplitude_eq_mulVec (W : Filter) (i : Fin r) (m : Fin N) :
    amplitude (W i) m = (W *ᵥ C174GramFilters.powerVector r (node m)) i := by
  rfl

variable [Fintype d]

theorem sum_schD_lossRows (a : Fin N → Op) (W : Filter) (X : Op) :
    (∑ i, ∑ j, schD (lossRows a W i j) X) =
      ∑ m, C174GramFilters.filterRate W (node m) • schD (a m) X := by
  simp only [lossRows, sum_schD_lossRow]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, amplitude_eq_mulVec, C174GramFilters.filterRate]

theorem sum_schD_gainRows (a : Fin N → Op) (W : Filter) (X : Op) :
    (∑ i, ∑ j, schD (gainRows a W i j) X) =
      ∑ m, C174GramFilters.filterRate W (node m) • schD (a m)ᴴ X := by
  simp only [gainRows, sum_schD_gainRow]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, amplitude_eq_mulVec, C174GramFilters.filterRate]

theorem sum_heisD_lossRows (a : Fin N → Op) (W : Filter) (X : Op) :
    (∑ i, ∑ j, heisD (lossRows a W i j) X) =
      ∑ m, C174GramFilters.filterRate W (node m) • heisD (a m) X := by
  simp only [lossRows, sum_heisD_lossRow]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, amplitude_eq_mulVec, C174GramFilters.filterRate]

theorem sum_heisD_gainRows (a : Fin N → Op) (W : Filter) (X : Op) :
    (∑ i, ∑ j, heisD (gainRows a W i j) X) =
      ∑ m, C174GramFilters.filterRate W (node m) • heisD (a m)ᴴ X := by
  simp only [gainRows, sum_heisD_gainRow]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, amplitude_eq_mulVec, C174GramFilters.filterRate]

/-- Exact equality of the site and mode Schrödinger generators in (18) and (19). -/
theorem sum_schD_filterRows (a : Fin N → Op) (U V : Filter) (X : Op) :
    (∑ i, ∑ j, (schD (lossRows a V i j) X + schD (gainRows a U i j) X)) =
      ∑ m, (C174GramFilters.filterRate V (node m) • schD (a m) X +
        C174GramFilters.filterRate U (node m) • schD (a m)ᴴ X) := by
  simp only [Finset.sum_add_distrib, sum_schD_lossRows, sum_schD_gainRows]

/-- Exact equality of the site and mode Heisenberg generators. -/
theorem sum_heisD_filterRows (a : Fin N → Op) (U V : Filter) (X : Op) :
    (∑ i, ∑ j, (heisD (lossRows a V i j) X + heisD (gainRows a U i j) X)) =
      ∑ m, (C174GramFilters.filterRate V (node m) • heisD (a m) X +
        C174GramFilters.filterRate U (node m) • heisD (a m)ᴴ X) := by
  simp only [Finset.sum_add_distrib, sum_heisD_lossRows, sum_heisD_gainRows]

end C174Fourier

end

end
