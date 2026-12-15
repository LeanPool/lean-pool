/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntSparseCount
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! Probability bounds for lists of distinct-layer exceedances. -/

public section

namespace FPPLattice

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

/-- Some admissible list of length l exceeds the prescribed level at every visit. -/
@[expose] def intSparseBad {Ω : Type*} {k : ℕ} (Z : Fin k → Ω → ℤ → ℝ)
    (l D : ℕ) (v : ℝ) : Set Ω :=
  ⋃ p : intVisitLists k l D, ⋂ j, {ω | v < Z (p.val.1 j) ω (p.val.2 j)}

private theorem int_sparse_measure_visits {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {k l D : ℕ} {Z : Fin k → Ω → ℤ → ℝ} (hI : iIndepFun Z P) {q v : ℝ}
    (hq : 0 ≤ q) (htail : ∀ j i, P {ω | v < Z j ω i} ≤ ENNReal.ofReal q)
    (p : intVisitLists k l D) :
    P (⋂ j, {ω | v < Z (p.val.1 j) ω (p.val.2 j)}) ≤ ENNReal.ofReal (q ^ l) := by
  have h := hI.precomp p.prop.1.injective
  rw [h.meas_iInter, ENNReal.ofReal_pow hq]
  · have hb := Finset.prod_le_prod (s := Finset.univ)
      (fun j : Fin l ↦ fun _ ↦ htail (p.val.1 j) (p.val.2 j))
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hb
  · intro j
    exact ⟨{x | v < x (p.val.2 j)},
      measurableSet_lt measurable_const (measurable_pi_apply _), rfl⟩

/-- The counting estimate times the product of the one-layer tail bounds. -/
theorem int_sparse_measure_bad_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {k l D : ℕ} {Z : Fin k → Ω → ℤ → ℝ} (hI : iIndepFun Z P) {q v : ℝ}
    (hq : 0 ≤ q) (htail : ∀ j i, P {ω | v < Z j ω i} ≤ ENNReal.ofReal q)
    (hl : 0 < l) (hk : k ≤ D) :
    P (intSparseBad Z l D v) ≤ ENNReal.ofReal (((32 * (D : ℝ) / l) ^ 2 * q) ^ l) := by
  by_cases hlk : l ≤ k
  · have hfin := Set.finite_of_encard_le_coe (int_visitLists_encard_le k l D hl hk)
    let : Fintype (intVisitLists k l D) := hfin.fintype
    have hc := int_visitLists_encard_le_rpow k l D hl hlk hk
    rw [← ENat.card_coe_set_eq, ENat.card_eq_coe_fintype_card] at hc
    change (Fintype.card (intVisitLists k l D) : ℝ) ≤ _ at hc
    have hs : P (intSparseBad Z l D v) ≤
        ∑' _p : intVisitLists k l D, ENNReal.ofReal (q ^ l) :=
      (measure_iUnion_le _).trans (tsum_le_tsum (int_sparse_measure_visits P hI hq htail))
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hs
    refine hs.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_right hc (pow_nonneg hq _)
  · have hempty : IsEmpty (intVisitLists k l D) :=
      ⟨fun p ↦ hlk (by simpa only [Fintype.card_fin] using
        Fintype.card_le_of_injective p.val.1 p.prop.1.injective)⟩
    let := hempty
    simp [intSparseBad]

end FPPLattice
