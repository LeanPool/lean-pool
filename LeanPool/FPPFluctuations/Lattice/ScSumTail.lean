/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import LeanPool.FPPFluctuations.Lattice.ScSumTail.Arith
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.MeasureTheory.OuterMeasure.Basic

/-!
# The cost of a collection of steps

The joint threshold bound is uniform on the admissible grid lists. A finite
union bound then supplies the prefactor, with the grid size and the bound on
the number of tests fixed before the probability space and events.
-/

public section

namespace FPPLattice

open MeasureTheory Set Finset
open scoped ENNReal

private theorem sc_sumtail_prod_exp_rpow {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (a p : ℝ) :
    (∏ i ∈ S, Real.exp (-(a * f i))) ^ p =
      Real.exp (-(p * a * ∑ i ∈ S, f i)) := by
  rw [← Real.exp_sum, ← Real.exp_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]
  congr 1
  ring

private theorem sc_sumtail_measure_iUnion_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) (E : ι → Set Ω) {W : ℝ}
    (hE : ∀ i, P (E i) ≤ ENNReal.ofReal W) :
    P (⋃ i, E i) ≤ ENNReal.ofReal ((Fintype.card ι : ℝ) * W) := by
  calc
    _ ≤ ∑' i, P (E i) := measure_iUnion_le E
    _ ≤ ∑' _ : ι, ENNReal.ofReal W := tsum_le_tsum hE
    _ = _ := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

/-- **SC-SUMTAIL** (scales.tex eq. `sumtail`, l.309–327): at most `C₀ k` tests with marginal tails
`exp(−c₁ x min(k^ρ u, (k^ρ u)^{1/2}))` at threshold `u` and joint threshold events bounded by the
product of the marginal bounds raised to the power `cJ`; the union of the joint threshold events
  over
the grid lists with total at least `d/2` has probability at most `C_k exp(−c k^{ρ/2} x)`. -/
theorem sc_sumtail {ρ c₁ cJ C₀ d : ℝ} (hρ : 0 < ρ) (hc₁ : 0 < c₁) (hcJ : 0 < cJ) (hC₀ : 0 < C₀)
    (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 1 ≤ k → ∃ Ck : ℝ, 0 < Ck ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (m : ℕ),
        (m : ℝ) ≤ C₀ * k → ∀ (x : ℝ), 0 < x →
        ∀ D : Finset (Fin m) → (Fin m → ℝ) → Set Ω,
          (∀ (S : Finset (Fin m)) (u : Fin m → ℝ), (∀ i ∈ S, d / (4 * C₀ * k) ≤ u i) →
            P (D S u) ≤ ENNReal.ofReal ((∏ i ∈ S, Real.exp (-(c₁ * x *
              min ((k : ℝ) ^ ρ * u i) (Real.sqrt ((k : ℝ) ^ ρ * u i))))) ^ cJ)) →
          P (⋃ (S : Finset (Fin m)) (j : Fin m → Fin (⌈4 * C₀ * k⌉₊ + 1))
              (_ : d / 2 ≤ ∑ i ∈ S, (j i : ℝ) * (d / (4 * C₀ * k))) (_ : ∀ i ∈ S, 0 < (j i : ℕ)),
              D S (fun i => (j i : ℝ) * (d / (4 * C₀ * k)))) ≤
            ENNReal.ofReal (Ck * Real.exp (-(c * (k : ℝ) ^ (ρ / 2) * x))) := by
  classical
  let δ := min (d / 4) (Real.sqrt (d / 4))
  let c := cJ * c₁ * δ
  have hδ : 0 < δ := lt_min (by positivity) (Real.sqrt_pos_of_pos (by positivity))
  refine ⟨c, by dsimp only [c]; positivity, ?_⟩
  intro k hk
  let N := ⌈4 * C₀ * (k : ℝ)⌉₊ + 1
  let M := ⌊C₀ * (k : ℝ)⌋₊
  let Ck : ℝ := ((2 * N : ℕ) : ℝ) ^ M
  have hN : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le _)
  have hbase : 1 ≤ (2 * N : ℕ) := by omega
  have hbase_real : 1 ≤ ((2 * N : ℕ) : ℝ) := by exact_mod_cast hbase
  refine ⟨Ck, pow_pos (zero_lt_one.trans_le hbase_real) _, ?_⟩
  intro Ω _ P _ m hm x hx D hD
  have hk_real : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  let a := d / (4 * C₀ * (k : ℝ))
  have ha : 0 < a := div_pos hd (by positivity : 0 < 4 * C₀ * (k : ℝ))
  let W := Real.exp (-(c * (k : ℝ) ^ (ρ / 2) * x))
  have hW : 0 ≤ W := (Real.exp_pos _).le
  let u (j : Fin m → Fin N) (i : Fin m) : ℝ := (j i : ℝ) * a
  let E (p : Finset (Fin m) × (Fin m → Fin N)) : Set Ω :=
    if (d / 2 ≤ ∑ i ∈ p.1, u p.2 i) ∧ (∀ i ∈ p.1, 0 < (p.2 i : ℕ)) then
      D p.1 (u p.2)
    else ∅
  have hcover :
      (⋃ (S : Finset (Fin m)) (j : Fin m → Fin N)
          (_ : d / 2 ≤ ∑ i ∈ S, u j i) (_ : ∀ i ∈ S, 0 < (j i : ℕ)), D S (u j)) ⊆
        ⋃ p, E p := by
    intro ω hω
    simp only [Set.mem_iUnion] at hω ⊢
    obtain ⟨S, j, hsum, hj, hω⟩ := hω
    exact ⟨(S, j), by simpa only [E, ite_eq_left (And.intro hsum hj)] using hω⟩
  have hE (p : Finset (Fin m) × (Fin m → Fin N)) : P (E p) ≤ ENNReal.ofReal W := by
    obtain ⟨S, j⟩ := p
    by_cases hj : (d / 2 ≤ ∑ i ∈ S, u j i) ∧ (∀ i ∈ S, 0 < (j i : ℕ))
    · have hgrid (i : Fin m) (hi : i ∈ S) : a ≤ u j i := by
        have hval : 1 ≤ (j i : ℝ) := by exact_mod_cast hj.2 i hi
        simpa only [u, one_mul] using mul_le_mul_of_nonneg_right hval ha.le
      let f (i : Fin m) := min ((k : ℝ) ^ ρ * u j i) (Real.sqrt ((k : ℝ) ^ ρ * u j i))
      have hsum : δ * (k : ℝ) ^ (ρ / 2) ≤ ∑ i ∈ S, f i :=
        sc_sumtail_exponent_le_sum S (u j) hk_real hρ.le hd
          (fun i hi => ha.le.trans (hgrid i hi)) hj.1
      simp only [E, ite_eq_left hj]
      refine (hD S (u j) hgrid).trans (ENNReal.ofReal_le_ofReal ?_)
      change (∏ i ∈ S, Real.exp (-((c₁ * x) * f i))) ^ cJ ≤ W
      rw [sc_sumtail_prod_exp_rpow]
      apply Real.exp_le_exp.mpr
      have hscaled := mul_le_mul_of_nonneg_left hsum (show 0 ≤ cJ * (c₁ * x) by positivity)
      rw [show c * (k : ℝ) ^ (ρ / 2) * x = cJ * (c₁ * x) * (δ * (k : ℝ) ^ (ρ / 2)) by
        dsimp only [c]
        ring]
      exact neg_le_neg hscaled
    · simp only [E, ite_eq_right hj, measure_empty, zero_le]
  have hcard : Fintype.card (Finset (Fin m) × (Fin m → Fin N)) ≤ (2 * N) ^ M := by
    rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, ← mul_pow]
    exact pow_le_pow_right₀ hbase (Nat.le_floor hm)
  calc
    _ ≤ P (⋃ p, E p) := measure_mono hcover
    _ ≤ ENNReal.ofReal ((Fintype.card (Finset (Fin m) × (Fin m → Fin N)) : ℝ) * W) :=
      sc_sumtail_measure_iUnion_le P E hE
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (show (Fintype.card (Finset (Fin m) × (Fin m → Fin N)) : ℝ) ≤ Ck by
        simpa only [Ck, Nat.cast_pow] using (Nat.cast_le (α := ℝ)).mpr hcard) hW)

end FPPLattice
