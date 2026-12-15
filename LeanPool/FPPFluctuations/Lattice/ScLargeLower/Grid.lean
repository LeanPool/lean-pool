/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.BK.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import LeanPool.FPPFluctuations.Lattice.BK
import LeanPool.FPPFluctuations.Lattice.ScSumTail
import Mathlib.Tactic.Linarith

/-! Strict grid thresholds for lists of certified path shortfalls. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory Set
open scoped NNReal ENNReal BigOperators

/-- Truncating at `d` and rounding strictly down preserves at least half the total. -/
theorem scLargeLower_grid_cover {m k : ℕ} (hk : 1 ≤ k) {C₀ d : ℝ} (hC₀ : 0 < C₀)
    (hd : 0 < d) (hm : (m : ℝ) ≤ C₀ * k)
    (z : Fin m → ℝ) (hz : d < ∑ i, max 0 (z i)) :
    ∃ (S : Finset (Fin m)) (j : Fin m → Fin (⌈4 * C₀ * (k : ℝ)⌉₊ + 1)),
      d / 2 ≤ ∑ i ∈ S, (j i : ℝ) * (d / (4 * C₀ * k)) ∧
        ∀ i ∈ S, 0 < (j i : ℕ) ∧ (j i : ℝ) * (d / (4 * C₀ * k)) < z i := by
  classical
  have hk₀ : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  let H := 4 * C₀ * (k : ℝ)
  let a := d / H
  have hH : 0 < H := by dsimp [H]; positivity
  have ha : 0 < a := div_pos hd hH
  have hHa : H * a = d := by rw [mul_comm, div_mul_cancel₀ _ hH.ne']
  have hma : (m : ℝ) * a ≤ d / 4 := by
    have hh := mul_le_mul_of_nonneg_right hm ha.le
    have he : H * a = 4 * (C₀ * (k : ℝ) * a) := by dsimp only [H]; ring
    linarith only [hh, hHa, he]
  let b (i : Fin m) := min d (max 0 (z i))
  have hb (i : Fin m) : 0 ≤ b i := le_min hd.le (le_max_left _ _)
  have hbs : d ≤ ∑ i, b i := by
    by_cases h : ∃ i, d ≤ max 0 (z i)
    · obtain ⟨i, hi⟩ := h
      exact (min_eq_left hi).ge.trans
        (Finset.single_le_sum (f := b) (fun j _ => hb j) (Finset.mem_univ i))
    · have he (i : Fin m) : b i = max 0 (z i) := min_eq_right (le_of_not_ge (fun h' => h ⟨i, h'⟩))
      simpa only [he] using hz.le
  let p (i : Fin m) := ⌈b i / a⌉₊
  let jn (i : Fin m) := p i - 1
  have hp (i : Fin m) : p i ≤ ⌈H⌉₊ := Nat.ceil_mono ((div_le_iff₀ ha).2 (hHa ▸ min_le_left _ _))
  let j (i : Fin m) : Fin (⌈H⌉₊ + 1) := ⟨jn i, by have := hp i; dsimp [jn]; omega⟩
  let S := Finset.univ.filter fun i => 0 < jn i
  have hs (i : Fin m) : b i ≤ (jn i : ℝ) * a + a := by
    have hceil := Nat.le_ceil (b i / a)
    have hle : (p i : ℝ) ≤ (jn i : ℝ) + 1 := by
      exact_mod_cast (show p i ≤ jn i + 1 by dsimp [jn]; omega)
    rw [show (jn i : ℝ) * a + a = ((jn i : ℝ) + 1) * a by ring, ← div_le_iff₀ ha]
    exact hceil.trans hle
  have htotal := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hs i)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    at htotal
  have hS : ∑ i ∈ S, (jn i : ℝ) * a = ∑ i : Fin m, (jn i : ℝ) * a := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : 0 < jn i
    · rw [ite_eq_left hi]
    · simp [Nat.eq_zero_of_not_pos hi]
  refine ⟨S, j, ?_, ?_⟩
  · change d / 2 ≤ ∑ i ∈ S, (jn i : ℝ) * a
    rw [hS]
    linarith only [hbs, htotal, hma, hd]
  · intro i hi
    have hj : 0 < jn i := (Finset.mem_filter.mp hi).2
    have hjp : jn i < p i := by dsimp [jn] at hj ⊢; omega
    have hlt : (jn i : ℝ) * a < b i := by
      rw [← lt_div_iff₀ ha]
      exact Nat.lt_ceil.mp hjp
    refine ⟨hj, ?_⟩
    change (jn i : ℝ) * a < z i
    have hpos : 0 < b i := (mul_nonneg (Nat.cast_nonneg _) ha.le).trans_lt hlt
    have hz' : 0 < z i := by
      have := hpos.trans_le (min_le_right d (max 0 (z i)))
      simpa only [lt_max_iff, lt_self_iff_false, false_or] using this
    exact hlt.trans_le ((min_le_right _ _).trans (max_eq_right hz'.le).le)

/-- Union of the BK events for all admissible rounded lists. -/
@[expose] noncomputable def scLargeLowerGridEvent {m : ℕ} (k : ℕ) (C₀ d : ℝ)
    (W : Fin m → ℝ → Set (Finset (Edge 1) × ℝ)) : Set (Config 1) :=
  ⋃ (S : Finset (Fin m)) (j : Fin m → Fin (⌈4 * C₀ * (k : ℝ)⌉₊ + 1))
    (_ : d / 2 ≤ ∑ i ∈ S, (j i : ℝ) * (d / (4 * C₀ * k))) (_ : ∀ i ∈ S, 0 < (j i : ℕ)),
    disjointWitnessEvent (fun i : Fin (Fintype.card S) =>
      let l := (Fintype.equivFin S).symm i
      W l ((j l : ℝ) * (d / (4 * C₀ * k))))

theorem scLargeLower_mem_gridEvent {m k : ℕ} (hk : 1 ≤ k) {C₀ d : ℝ} (hC₀ : 0 < C₀)
    (hd : 0 < d) (hm : (m : ℝ) ≤ C₀ * k) {ω : Config 1}
    (W : Fin m → ℝ → Set (Finset (Edge 1) × ℝ))
    (z : Fin m → ℝ) (hz : d < ∑ i, max 0 (z i)) (e : Fin m → Finset (Edge 1))
    (he : Pairwise fun i j => Disjoint (e i) (e j))
    (hW : ∀ i u, u < z i → ∃ β, (e i, β) ∈ W i u ∧ ∑ a ∈ e i, (ω a : ℝ) < β) :
    ω ∈ scLargeLowerGridEvent k C₀ d W := by
  classical
  obtain ⟨S, j, hs, hj⟩ := scLargeLower_grid_cover hk hC₀ hd hm z hz
  simp only [scLargeLowerGridEvent, mem_iUnion]
  refine ⟨S, j, hs, fun i hi => (hj i hi).1, ?_⟩
  let l := (Fintype.equivFin S).symm
  have hβ (i : Fin (Fintype.card S)) := hW (l i)
    ((j (l i) : ℝ) * (d / (4 * C₀ * k))) (hj (l i) (l i).property).2
  choose β hβ hcost using hβ
  exact ⟨fun i => (e (l i), β i), hβ,
    fun i j hij => he (fun h => hij (l.injective (Subtype.ext h))), hcost⟩

/-- The probability exponent for each cell list comes from SC-SUMTAIL with BK power one. -/
theorem scLargeLower_grid_measure {ρ c₁ C₀ d : ℝ} (hρ : 0 < ρ) (hc₁ : 0 < c₁)
    (hC₀ : 0 < C₀) (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 1 ≤ k → ∃ Ck : ℝ, 0 < Ck ∧
      ∀ {F : Measure ℝ≥0} [IsProbabilityMeasure F] {P : Measure (Config 1)}
        [IsProbabilityMeasure P] (_hP : IsIIDWeights P F) {m : ℕ} (_hm : (m : ℝ) ≤ C₀ * k)
        {x : ℝ} (_hx : 0 < x) (W : Fin m → ℝ → Set (Finset (Edge 1) × ℝ)),
        (∀ i u, d / (4 * C₀ * k) ≤ u →
          P (witnessEvent (W i u)) ≤ ENNReal.ofReal (Real.exp (-(c₁ * x *
            min ((k : ℝ) ^ ρ * u) (Real.sqrt ((k : ℝ) ^ ρ * u)))))) →
        P (scLargeLowerGridEvent k C₀ d W) ≤
          ENNReal.ofReal (Ck * Real.exp (-(c * (k : ℝ) ^ (ρ / 2) * x))) := by
  classical
  obtain ⟨c, hc, h⟩ := sc_sumtail hρ hc₁ zero_lt_one hC₀ hd
  refine ⟨c, hc, fun k hk => ?_⟩
  obtain ⟨Ck, hCk, hsum⟩ := h k hk
  refine ⟨Ck, hCk, fun {F} _ {P} _ hP {m} hm {x} hx W ht => ?_⟩
  let D (S : Finset (Fin m)) (u : Fin m → ℝ) :=
    disjointWitnessEvent (fun i : Fin (Fintype.card S) => let l := (Fintype.equivFin S).symm i; W l
      (u l))
  apply hsum P m hm x hx D
  intro S u hu
  let f (i : Fin m) := Real.exp (-(c₁ * x *
    min ((k : ℝ) ^ ρ * u i) (Real.sqrt ((k : ℝ) ^ ρ * u i))))
  let l := (Fintype.equivFin S).symm
  rw [Real.rpow_one]
  calc
    P (D S u) ≤ ∏ i : Fin (Fintype.card S), P (witnessEvent (W (l i) (u (l i)))) :=
      measure_disjointWitnessEvent_le hP _
    _ ≤ ∏ i : Fin (Fintype.card S), ENNReal.ofReal (f (l i)) :=
      Finset.prod_le_prod fun i _ => ht (l i) (u (l i)) (hu (l i) (l i).property)
    _ = ENNReal.ofReal (∏ i ∈ S, f i) := by
      rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _)]
      congr 1
      rw [← Finset.prod_coe_sort S f]
      exact Fintype.prod_equiv l _ _ fun _ => rfl

end FPPLattice
