/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowEndpoint.Pin
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import LeanPool.FPPFluctuations.Lattice.CorIncrement.Isometry
import LeanPool.FPPFluctuations.Lattice.PowEndpoint.Dyadic
public import LeanPool.FPPFluctuations.Lattice.PowEndpoint.Rates
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.Floor.Ring
import LeanPool.FPPFluctuations.Lattice.CorChart.PassageTime

/-! The two reversed linear problems confine the pinned optimizers to a dyadic window. -/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem same_measure_linear_reflected
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : ℤ → Ω → ℝ)
    {C : ℝ} (hC : 0 ≤ C)
    (hint : ∀ i j, Integrable (fun ω => (Z i ω - Z j ω) ^ 2) P)
    (hbound : ∀ i j, (∫ ω, (Z i ω - Z j ω) ^ 2 ∂P) ≤ C * |(i : ℝ) - j|)
    (m : ℕ) (a : ℤ) {q : ℝ} (hq : 0 < q) :
    P {ω | ∃ y : ℤ, y ≤ a - 2 ^ m ∧ q * ((a : ℝ) - y) < |Z y ω - Z a ω|} ≤
      ENNReal.ofReal ((80000 / 3) * C * (5 / 8 : ℝ) ^ m / q ^ 2) := by
  let Z' (y : ℤ) := Z (-y)
  have hbound' (i j : ℤ) :
      (∫ ω, (Z' i ω - Z' j ω) ^ 2 ∂P) ≤ C * |(i : ℝ) - j| := by
    simpa only [Z', Int.cast_neg, neg_sub_neg, abs_sub_comm] using hbound (-i) (-j)
  refine (measure_mono ?_).trans
    (pow_endpoint_measure_linear P Z' hC (fun i j => hint (-i) (-j)) hbound' m (-a) hq)
  rintro ω ⟨y, hy, hω⟩
  refine ⟨-y, by omega, ?_⟩
  simpa only [Int.cast_neg, neg_sub_neg, Z', neg_neg] using hω

/-- On the event with ordered optimizing starts for the two linear problems,
the probability that a pinned cost is at most its value at the pin outside the
dyadic window is bounded by the two half-line excursion probabilities. -/
theorem same_measure_not_confined
    (P : Measure (Config 1)) {n : ℕ} (hn : 2 ≤ n) {i j a : ℤ} (hij : i < j)
    (p : ℝ) {lam C : ℝ} (hlam : 0 < lam) (hC : 0 ≤ C) (m : ℕ)
    (hfin : ∀ᵐ ω ∂P, ∀ q ∈ ({p - lam / 2, p + lam / 2} : Set ℝ), ∀ y : ℤ,
      ∃ r : ℝ, powLinearCost n q y ω = (r : EReal))
    (hint : ∀ q ∈ ({p - lam / 2, p + lam / 2} : Set ℝ), ∀ i j,
      Integrable (fun ω => ((powLinearCost n q i ω).toReal - (powLinearCost n q j ω).toReal) ^ 2) P)
    (hbound : ∀ q ∈ ({p - lam / 2, p + lam / 2} : Set ℝ), ∀ i j,
      (∫ ω, ((powLinearCost n q i ω).toReal - (powLinearCost n q j ω).toReal) ^ 2 ∂P) ≤
        C * |(i : ℝ) - j|) :
    P {ω | ∃ k : ℤ, (k = i ∨ k = j) ∧ ∃ y : ℤ, (y < a - 2 ^ m ∨ a + 2 ^ m < y) ∧
      powEndpointTime n ω k y - powEndpointTime n ω k a -
        p * ((y : ℝ) - a) + lam * |(y : ℝ) - a| ≤ 0} ≤
    P {ω | ¬ ((∃ s : ℤ, j < s ∧ powLinearCost n (p - lam / 2) a ω =
        ((powEndpointTime n ω s a + (p - lam / 2) * ((s : ℝ) - a) : ℝ) : EReal)) ∧
        (∃ s : ℤ, s < i ∧ powLinearCost n (p + lam / 2) a ω =
        ((powEndpointTime n ω s a + (p + lam / 2) * ((s : ℝ) - a) : ℝ) : EReal)))} +
      ENNReal.ofReal ((2560000 / 3) * C * (5 / 8 : ℝ) ^ m / lam ^ 2) := by
  let qMinus := p - lam / 2
  let qPlus := p + lam / 2
  let ZMinus (r : ℤ) (ω : Config 1) := (powLinearCost n qMinus r ω).toReal
  let ZPlus (r : ℤ) (ω : Config 1) := (powLinearCost n qPlus r ω).toReal
  let G := {ω | (∃ s : ℤ, j < s ∧ powLinearCost n qMinus a ω =
      ((powEndpointTime n ω s a + qMinus * ((s : ℝ) - a) : ℝ) : EReal)) ∧
      (∃ s : ℤ, s < i ∧ powLinearCost n qPlus a ω =
      ((powEndpointTime n ω s a + qPlus * ((s : ℝ) - a) : ℝ) : EReal))}
  let N := {ω | ¬ ∀ q ∈ ({qMinus, qPlus} : Set ℝ), ∀ y : ℤ,
    ∃ r : ℝ, powLinearCost n q y ω = (r : EReal)}
  let BMinus := {ω | ∃ y : ℤ, a + 2 ^ m ≤ y ∧
    lam / 4 * ((y : ℝ) - a) < |ZMinus y ω - ZMinus a ω|}
  let BPlus := {ω | ∃ y : ℤ, y ≤ a - 2 ^ m ∧
    lam / 4 * ((a : ℝ) - y) < |ZPlus y ω - ZPlus a ω|}
  have hqMinus : qMinus ∈ ({qMinus, qPlus} : Set ℝ) := mem_insert _ _
  have hqPlus : qPlus ∈ ({qMinus, qPlus} : Set ℝ) := mem_insert_of_mem _ (mem_singleton _)
  have hN : P N = 0 := ae_iff.mp hfin
  have hsub : {ω | ∃ k : ℤ, (k = i ∨ k = j) ∧ ∃ y : ℤ, (y < a - 2 ^ m ∨ a + 2 ^ m < y) ∧
      powEndpointTime n ω k y - powEndpointTime n ω k a -
        p * ((y : ℝ) - a) + lam * |(y : ℝ) - a| ≤ 0} ⊆ (Gᶜ ∪ N) ∪ (BMinus ∪ BPlus) := by
    rintro ω ⟨k, hk, y, hy, hcost⟩
    by_cases hw : ω ∈ G
    · by_cases hwN : ω ∈ N
      · exact Or.inl (Or.inr hwN)
      have hf : ∀ q ∈ ({qMinus, qPlus} : Set ℝ), ∀ y : ℤ,
        ∃ r : ℝ, powLinearCost n q y ω = (r : EReal) := not_not.mp hwN
      obtain ⟨⟨sMinus, hsMinus, hmMinus⟩, ⟨sPlus, hsPlus, hmPlus⟩⟩ := hw
      have hpow : (0 : ℤ) ≤ 2 ^ m := by positivity
      have hkMinus : k < sMinus := by rcases hk with rfl | rfl <;> omega
      have hkPlus : sPlus < k := by rcases hk with rfl | rfl <;> omega
      rcases hy with hy | hy
      · have ha : y < a := by omega
        have hinc := pow_endpoint_increment_ge_left hn ω hkPlus ha qPlus hmPlus (hf qPlus hqPlus y)
        have hya : (y : ℝ) - a ≤ 0 := sub_nonpos.mpr (by exact_mod_cast ha.le)
        rw [abs_of_nonpos hya] at hcost
        refine Or.inr (Or.inr ⟨y, hy.le, ?_⟩)
        have habs := neg_le_abs (ZPlus y ω - ZPlus a ω)
        change ZPlus y ω - ZPlus a ω + qPlus * ((y : ℝ) - a) ≤ _ at hinc
        dsimp only [qPlus] at hinc
        have hdist : 0 < (a : ℝ) - y := sub_pos.mpr (by exact_mod_cast ha)
        linarith only [hinc, hcost, habs, mul_pos hlam hdist]
      · have ha : a < y := by omega
        have hinc := pow_endpoint_increment_ge hn ω hkMinus ha qMinus hmMinus (hf qMinus hqMinus y)
        have hya : 0 ≤ (y : ℝ) - a := sub_nonneg.mpr (by exact_mod_cast ha.le)
        rw [abs_of_nonneg hya] at hcost
        refine Or.inr (Or.inl ⟨y, hy.le, ?_⟩)
        have habs := neg_le_abs (ZMinus y ω - ZMinus a ω)
        change ZMinus y ω - ZMinus a ω + qMinus * ((y : ℝ) - a) ≤ _ at hinc
        dsimp only [qMinus] at hinc
        have hdist : 0 < (y : ℝ) - a := sub_pos.mpr (by exact_mod_cast ha)
        linarith only [hinc, hcost, habs, mul_pos hlam hdist]
    · exact Or.inl (Or.inl hw)
  have hbMinus := pow_endpoint_measure_linear P ZMinus hC (hint qMinus hqMinus) (hbound qMinus
  hqMinus) m a
    (show 0 < lam / 4 by positivity)
  have hbPlus := same_measure_linear_reflected P ZPlus hC (hint qPlus hqPlus) (hbound qPlus hqPlus)
    m a (show 0 < lam / 4 by positivity)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add (measure_union_le _ _) ((measure_union_le _ _).trans (add_le_add hbMinus
  hbPlus))).trans_eq ?_
  rw [hN, add_zero, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 2
  ring

/-- The dyadic window used for confinement fits inside the exact ceiling in pl:1585. -/
theorem same_radius_le_ceil {n : ℕ} (hlog : 1 < Real.log n) :
    (2 : ℕ) ^ (powEndpointDepth n - 3) ≤ ⌈Real.log n ^ (16 : ℕ)⌉₊ := by
  let L := ⌈Real.log n ^ (16 : ℕ)⌉₊
  have hx : 1 < Real.log n ^ (16 : ℕ) := one_lt_pow₀ hlog (by decide)
  have hL : 1 < L := by exact_mod_cast hx.trans_le (Nat.le_ceil _)
  have he : powEndpointDepth n - 3 = 3 * (Nat.clog 8 L - 1) := by
    change 3 * Nat.clog 8 L - 3 = _
    omega
  rw [he, pow_mul]
  exact (Nat.pow_pred_clog_lt_self 8 hL).le

theorem same_depth_decay {n : ℕ} (hlog : 1 < Real.log n) :
    (5 / 8 : ℝ) ^ (powEndpointDepth n - 3) ≤
      (8 / 5 : ℝ) ^ (3 : ℕ) * (Real.log n) ^ (-32 / 3 : ℝ) := by
  have hx : 1 < Real.log n ^ (16 : ℕ) := one_lt_pow₀ hlog (by decide)
  have hL : 1 < ⌈Real.log n ^ (16 : ℕ)⌉₊ := by exact_mod_cast hx.trans_le (Nat.le_ceil _)
  have hd : 3 ≤ powEndpointDepth n := by
    unfold powEndpointDepth
    have := Nat.clog_pos (by decide : 1 < (8 : ℕ)) hL
    omega
  have he : (5 / 8 : ℝ) ^ (powEndpointDepth n - 3) =
      (8 / 5 : ℝ) ^ (3 : ℕ) * (5 / 8 : ℝ) ^ powEndpointDepth n := by
    conv_rhs => rw [← Nat.sub_add_cancel hd, pow_add]
    ring_nf
  exact he.le.trans (mul_le_mul_of_nonneg_left (pow_endpoint_dyadic_decay hlog.le) (by positivity))

end FPPCurvature
