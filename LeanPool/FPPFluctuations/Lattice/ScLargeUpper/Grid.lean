/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import LeanPool.FPPFluctuations.Lattice.ScSumTail
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Grid bounds for sums with independent classes -/

public section

namespace FPPLattice

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators

private theorem scLargeUpper_class_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {k J : ℕ} (hJ : 0 < J) (color : Fin k → Fin J)
    (X : Fin k → Ω → ℝ)
    (hind : ∀ c, iIndepFun (fun i : {i // color i = c} => X i) P)
    (S : Finset (Fin k)) (u v : Fin k → ℝ)
    (h : ∀ i ∈ S, P {ω | u i < X i ω} ≤ ENNReal.ofReal (Real.exp (-(v i)))) :
    P (⋂ i ∈ S, {ω | u i < X i ω}) ≤
      ENNReal.ofReal ((∏ i ∈ S, Real.exp (-(v i))) ^ (1 / (J : ℝ))) := by
  classical
  let f (c : Fin J) := ∑ i ∈ S with color i = c, v i
  have hsum : ∑ c, f c = ∑ i ∈ S, v i := by
    exact Finset.sum_fiberwise_eq_sum_filter S Finset.univ color v |>.trans (by simp)
  have hJr : 0 < (J : ℝ) := by exact_mod_cast hJ
  have hmax : ∃ c, (∑ i ∈ S, v i) / (J : ℝ) ≤ f c := by
    by_contra! hlt
    have hu : (Finset.univ : Finset (Fin J)).Nonempty :=
      ⟨⟨0, hJ⟩, Finset.mem_univ _⟩
    have ht := Finset.sum_lt_sum_of_nonempty hu (fun c _ => hlt c)
    rw [hsum, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
      mul_div_cancel₀ _ hJr.ne'] at ht
    exact (lt_irrefl _ ht)
  obtain ⟨c, hc⟩ := hmax
  let S' : Finset {i // color i = c} := S.subtype fun i => color i = c
  let E (i : {i // color i = c}) : Set ℝ := Ioi (u i)
  have hmem {i : {i // color i = c}} (hi : i ∈ S') : i.val ∈ S :=
    Finset.mem_subtype.mp hi
  have hsum' : ∑ i ∈ S', -v i = -f c := by
    rw [Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_subtype_eq_sum_filter (s := S) (p := fun i => color i = c) v
  calc
    _ ≤ P (⋂ i ∈ S', X i ⁻¹' E i) := by
      apply measure_mono
      intro ω hω
      simp only [Set.mem_iInter, Set.mem_preimage] at hω ⊢
      exact fun i hi => hω i (hmem hi)
    _ = ∏ i ∈ S', P (X i ⁻¹' E i) :=
      (hind c).measure_inter_preimage_eq_mul S' (fun _ _ => measurableSet_Ioi)
    _ ≤ ∏ i ∈ S', ENNReal.ofReal (Real.exp (-v i)) :=
      Finset.prod_le_prod fun i hi => h i (hmem hi)
    _ = ENNReal.ofReal (Real.exp (-f c)) := by
      rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _), ← Real.exp_sum, hsum']
    _ ≤ _ := by
      rw [← Real.exp_sum, ← Real.exp_mul, Finset.sum_neg_distrib]
      apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr _)
      rwa [neg_mul, mul_one_div, neg_le_neg_iff]

private theorem scLargeUpper_grid_cover {k : ℕ} (hk : 0 < k) {d : ℝ} (hd : 0 < d)
    (z : Fin k → ℝ) (hz : d < ∑ i, max 0 (z i)) :
    ∃ (S : Finset (Fin k)) (j : Fin k → Fin (4 * k + 1)),
      d / 2 ≤ ∑ i ∈ S, (j i : ℝ) * (d / (4 * k)) ∧
        ∀ i ∈ S, 0 < (j i : ℕ) ∧ (j i : ℝ) * (d / (4 * k)) < z i := by
  classical
  let a := d / (4 * (k : ℝ))
  have ha : 0 < a := by dsimp [a]; positivity
  have hka : (k : ℝ) * a = d / 4 := by
    dsimp [a]
    field_simp [show (k : ℝ) ≠ 0 by exact_mod_cast hk.ne']
  let b (i : Fin k) := min d (max 0 (z i))
  have hb (i : Fin k) : 0 ≤ b i := le_min hd.le (le_max_left _ _)
  have hbs : d ≤ ∑ i, b i := by
    by_cases h : ∃ i, d ≤ max 0 (z i)
    · obtain ⟨i, hi⟩ := h
      exact (min_eq_left hi).ge.trans
        (Finset.single_le_sum (f := b) (fun j _ => hb j) (Finset.mem_univ i))
    · have he (i : Fin k) : b i = max 0 (z i) := min_eq_right (le_of_not_ge (fun h' => h ⟨i, h'⟩))
      simpa only [he] using hz.le
  let p (i : Fin k) := ⌈b i / a⌉₊
  let jn (i : Fin k) := p i - 1
  have hp (i : Fin k) : p i ≤ 4 * k := by
    apply Nat.ceil_le.mpr
    rw [Nat.cast_mul, Nat.cast_ofNat, div_le_iff₀ ha]
    have he : 4 * (k : ℝ) * a = d := by linarith only [hka]
    exact he ▸ min_le_left _ _
  let j (i : Fin k) : Fin (4 * k + 1) := ⟨jn i, by have := hp i; dsimp [jn]; omega⟩
  let S := Finset.univ.filter fun i => 0 < jn i
  have hs (i : Fin k) : b i ≤ (jn i : ℝ) * a + a := by
    have hceil := Nat.le_ceil (b i / a)
    have hle : (p i : ℝ) ≤ (jn i : ℝ) + 1 := by
      exact_mod_cast (show p i ≤ jn i + 1 by dsimp [jn]; omega)
    rw [show (jn i : ℝ) * a + a = ((jn i : ℝ) + 1) * a by ring, ← div_le_iff₀ ha]
    exact hceil.trans hle
  have htotal := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hs i)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    hka] at htotal
  have hS : ∑ i ∈ S, (jn i : ℝ) * a = ∑ i : Fin k, (jn i : ℝ) * a := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : 0 < jn i
    · rw [ite_eq_left hi]
    · simp [Nat.eq_zero_of_not_pos hi]
  refine ⟨S, j, ?_, ?_⟩
  · change d / 2 ≤ ∑ i ∈ S, (jn i : ℝ) * a
    rw [hS]
    linarith only [hbs, htotal, hd]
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

/-- A fixed number of independent classes suffices for the grid sum bound. -/
theorem scLargeUpper_grid_bound {ρ c₁ d : ℝ} (hρ : 0 < ρ) (hc₁ : 0 < c₁) (hd : 0 < d)
    {J : ℕ} (hJ : 0 < J) :
    ∃ (k : ℕ) (X₀ : ℝ), 2 ≤ k ∧ 1 ≤ X₀ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (color : Fin k → Fin J) (X : Fin k → Ω → ℝ)
        (_hind : ∀ c, iIndepFun (fun i : {i // color i = c} => X i) P)
        (x : ℝ), X₀ ≤ x →
        (∀ i u, d / (4 * k) ≤ u → u ≤ d →
          P {ω | u < X i ω} ≤ ENNReal.ofReal
            (Real.exp (-(c₁ * x * min ((k : ℝ) ^ ρ * u) (Real.sqrt ((k : ℝ) ^ ρ * u)))))) →
        P {ω | d < ∑ i, max 0 (X i ω)} ≤ ENNReal.ofReal (Real.exp (-x) / 2) := by
  classical
  have hJr : 0 < (J : ℝ) := by exact_mod_cast hJ
  obtain ⟨c, hc, hsum⟩ := sc_sumtail hρ hc₁ (one_div_pos.mpr hJr) zero_lt_one hd
  have he : ∀ᶠ n : ℕ in atTop, 2 / c ≤ (n : ℝ) ^ (ρ / 2) :=
    ((tendsto_rpow_atTop (half_pos hρ)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp he
  let k := max k₀ 2
  have hk : 2 ≤ k := le_max_right _ _
  have hk' : 1 ≤ k := (by decide : 1 ≤ 2).trans hk
  have hrate : 2 ≤ c * (k : ℝ) ^ (ρ / 2) := by
    simpa only [mul_comm] using (div_le_iff₀ hc).mp (hk₀ k (le_max_left _ _))
  obtain ⟨Ck, hCk, hgrid⟩ := hsum k hk'
  refine ⟨k, max 1 (2 * Ck), hk, le_max_left _ _, ?_⟩
  intro Ω _ P _ color X hind x hx htail
  have hx₀ : 0 < x := zero_lt_one.trans_le ((le_max_left _ _).trans hx)
  let a := d / (4 * (k : ℝ))
  have ha : 0 < a := by dsimp [a]; positivity
  let D (S : Finset (Fin k)) (u : Fin k → ℝ) : Set Ω :=
    if ∀ i ∈ S, u i ≤ d then ⋂ i ∈ S, {ω | u i < X i ω} else ∅
  have hD (S : Finset (Fin k)) (u : Fin k → ℝ) (hu : ∀ i ∈ S, a ≤ u i) :
      P (D S u) ≤ ENNReal.ofReal ((∏ i ∈ S, Real.exp
        (-(c₁ * x * min ((k : ℝ) ^ ρ * u i) (Real.sqrt ((k : ℝ) ^ ρ * u i))))) ^ (1 / (J : ℝ))) :=
          by
    by_cases h : ∀ i ∈ S, u i ≤ d
    · simp only [D, ite_eq_left h]
      exact scLargeUpper_class_bound P hJ color X hind S u _
        (fun i hi => htail i (u i) (hu i hi) (h i hi))
    · simp only [D, ite_eq_right h, measure_empty, zero_le]
  have hN : ⌈4 * (1 : ℝ) * (k : ℝ)⌉₊ = 4 * k := by
    rw [mul_one, ← Nat.cast_ofNat (R := ℝ), ← Nat.cast_mul, Nat.ceil_natCast]
  simp only [mul_one, one_mul] at hgrid
  have hgrid' := hgrid P k le_rfl x hx₀ D hD
  refine (measure_mono ?_).trans (hgrid'.trans (ENNReal.ofReal_le_ofReal ?_))
  · intro ω hω
    obtain ⟨S, j, hs, hj⟩ := scLargeUpper_grid_cover (zero_lt_one.trans_le hk') hd _ hω
    have hu (i : Fin k) : (j i : ℝ) * a ≤ d := by
      have hj' : (j i : ℝ) ≤ (4 : ℝ) * k := by
        exact_mod_cast (show (j i : ℕ) ≤ 4 * k by have := (j i).isLt; omega)
      exact (mul_le_mul_of_nonneg_right hj' ha.le).trans (by dsimp [a]; field_simp; rfl)
    simp only [Set.mem_iUnion]
    let j' (i : Fin k) := Fin.cast (congrArg (· + 1) hN.symm) (j i)
    refine ⟨S, j', hs, fun i hi => (hj i hi).1, ?_⟩
    have he : (fun i => (j' i : ℝ) * a) = fun i => (j i : ℝ) * a := rfl
    change ω ∈ D S (fun i => (j' i : ℝ) * a)
    rw [he]
    simp only [D, ite_eq_left (fun i _ => hu i), Set.mem_iInter]
    exact fun i hi => (hj i hi).2
  · have hre : Real.exp (-(c * (k : ℝ) ^ (ρ / 2) * x)) ≤ Real.exp (-(2 * x)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hrate hx₀.le))
    have hCx : 2 * Ck ≤ Real.exp x :=
      ((le_max_right _ _).trans hx).trans (by linarith only [Real.add_one_le_exp x])
    calc
      _ ≤ Ck * Real.exp (-(2 * x)) := mul_le_mul_of_nonneg_left hre hCk.le
      _ ≤ (Real.exp x / 2) * Real.exp (-(2 * x)) :=
        mul_le_mul_of_nonneg_right (by linarith only [hCx]) (Real.exp_nonneg _)
      _ = Real.exp (-x) / 2 := by
        rw [div_mul_eq_mul_div, ← Real.exp_add]
        congr 2
        ring

end FPPLattice
