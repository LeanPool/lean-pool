/-
Copyright (c) 2026 Quanyu Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.IrregularRegular.Discrepancy
public import LeanPool.IrregularRegular.Lattice
import Mathlib.Tactic

/-! The two weights defining the refined discrepancy in equations (24) and (29). -/

@[expose] public section

open Finset MeasureTheory
open scoped BigOperators

namespace IrregularRegular

/-- The paper's prefix weight, continued by zero at and beyond degree `d`. -/
def prefixWeight (d j k : ℕ) : ℤ := d - min d (max j k)

private theorem prefixWeight_bound (d j k : ℕ) : |prefixWeight d j k| ≤ (d : ℤ) := by
  unfold prefixWeight
  have h : (↑(min d (max j k)) : ℤ) ≤ d := by exact_mod_cast min_le_left d (max j k)
  have h' : (0 : ℤ) ≤ ↑(min d (max j k)) := by positivity
  rw [abs_le]
  omega

private theorem prefixWeight_lipschitz (d j a b : ℕ) :
    |prefixWeight d j a - prefixWeight d j b| ≤ |(a : ℤ) - b| := by
  unfold prefixWeight
  have h (x y : ℕ) (hxy : x ≤ y) : min d (max j x) ≤ min d (max j y) ∧
      min d (max j y) + x ≤ min d (max j x) + y := by
    constructor
    · exact min_le_min_left _ (max_le_max_left _ hxy)
    · omega
  rcases le_total a b with hab | hba
  · obtain ⟨h₁, h₂⟩ := h a b hab
    have h₁' : (↑(min d (max j a)) : ℤ) ≤ ↑(min d (max j b)) := by exact_mod_cast h₁
    have h₂' : (↑(min d (max j b)) : ℤ) + a ≤ ↑(min d (max j a)) + b := by exact_mod_cast h₂
    have hab' : (a : ℤ) ≤ b := by exact_mod_cast hab
    rw [abs_of_nonpos (sub_nonpos.mpr hab'), abs_le]
    omega
  · obtain ⟨h₁, h₂⟩ := h b a hba
    have h₁' : (↑(min d (max j b)) : ℤ) ≤ ↑(min d (max j a)) := by exact_mod_cast h₁
    have h₂' : (↑(min d (max j a)) : ℤ) + b ≤ ↑(min d (max j b)) + a := by exact_mod_cast h₂
    have hba' : (b : ℤ) ≤ a := by exact_mod_cast hba
    rw [abs_of_nonneg (sub_nonneg.mpr hba'), abs_le]
    omega

/-- The expression in (29), written using the linear weights in (24).
The sign of `P_j` is immaterial inside the absolute value. -/
noncomputable def refinedNorm {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (q : Fin (d + 1) → ℕ) (x : V → ℝ) : ℝ :=
  (∑ j ∈ range (d - 1), |(∑ i : Fin (d + 1), (prefixWeight d (j + 1) i.val : ℝ) * (q i : ℝ)) -
    ∑ v, (prefixWeight d (j + 1) ((thresholdGraph G x).degree v) : ℝ)|) +
  (d : ℝ) * |(∑ i : Fin (d + 1), (i.val : ℝ) * (q i : ℝ)) -
    ∑ v, ((thresholdGraph G x).degree v : ℝ)|

private theorem integrable_weighted_abs {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hG : G.IsRegularOfDegree d) (f : ℕ → ℝ)
    (h : ∀ k ≤ d, |f k| ≤ (d : ℝ)) (c : ℝ) :
    Integrable (fun x : V → ℝ => |c - ∑ v, f ((thresholdGraph G x).degree v)|) (labelMeasure V) :=
      by
  let X (x : V → ℝ) := ∑ v, f ((thresholdGraph G x).degree v)
  have hXm : Measurable X := Finset.measurable_fun_sum _ fun v _ =>
    (measurable_of_countable f).comp (measurable_threshold_degree G v)
  have hbd (x : V → ℝ) : |X x| ≤ (Fintype.card V : ℝ) * d := by
    unfold X
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _v : V, (d : ℝ) := sum_le_sum fun v _ => h _ (degree_le_of_spanning hG
        (thresholdGraph_le G x) v)
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  have hLp : MemLp X 2 (labelMeasure V) := memLp_of_bounded
    (Filter.Eventually.of_forall fun x => abs_le.mp (hbd x)) hXm.aestronglyMeasurable 2
  exact ((integrable_const c).sub (hLp.integrable (by norm_num))).abs

/-- The expected refined discrepancy, bounded explicitly by
`2d (d√n + d(d+1))`. This gives the order in Lemma 5.1 for `d ≥ 2`. -/
theorem expected_refinedNorm_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hG : G.IsRegularOfDegree d)
    (q : Fin (d + 1) → ℕ) (hq : Admissible d (Fintype.card V) q) :
    (∫ x, refinedNorm G d q x ∂labelMeasure V) ≤
      2 * (d : ℝ) * ((d : ℝ) * Real.sqrt (Fintype.card V : ℝ) + (d : ℝ) * ((d : ℝ) + 1)) := by
  classical
  let W (f : ℕ → ℤ) (x : V → ℝ) := |(∑ i : Fin (d + 1), (f i.val : ℝ) * (q i : ℝ)) -
    ∑ v, (f ((thresholdGraph G x).degree v) : ℝ)|
  let μ := labelMeasure V
  let L : ℝ := (d : ℝ) * Real.sqrt (Fintype.card V : ℝ) + (d : ℝ) * ((d : ℝ) + 1)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hInt (f : ℕ → ℤ) (h : ∀ k ≤ d, |f k| ≤ (d : ℤ)) : Integrable (W f) μ :=
    integrable_weighted_abs G hG (fun k => (f k : ℝ)) (fun k hk => by exact_mod_cast h k hk) _
  have hId (k : ℕ) (hk : k ≤ d) : |(k : ℤ)| ≤ (d : ℤ) := by
    simpa using (show (k : ℤ) ≤ d by exact_mod_cast hk)
  have hP (j : ℕ) : Integrable (W (prefixWeight d (j + 1))) μ := hInt _ fun k _ =>
    prefixWeight_bound d _ k
  change (∫ x, (∑ j ∈ range (d - 1), W (prefixWeight d (j + 1)) x) +
    (d : ℝ) * W (fun k => (k : ℤ)) x ∂μ) ≤ 2 * (d : ℝ) * L
  rw [integral_add (integrable_finsetSum _ (fun j _ => hP j)) ((hInt _ hId).const_mul _),
    integral_const_mul, integral_finsetSum _ (fun j _ => hP j)]
  have h₁ (j : ℕ) : (∫ x, W (prefixWeight d (j + 1)) x ∂μ) ≤ L :=
    weighted_discrepancy_le G hG q hq _ (prefixWeight_lipschitz d _) (fun k _ => prefixWeight_bound
      d _ k)
  have h₂ : (∫ x, W (fun k => (k : ℤ)) x ∂μ) ≤ L :=
    weighted_discrepancy_le G hG q hq _ (fun _ _ => le_rfl) hId
  have hsum : (∑ j ∈ range (d - 1), ∫ x, W (prefixWeight d (j + 1)) x ∂μ) ≤ (d : ℝ) * L := by
    calc
      _ ≤ ∑ _j ∈ range (d - 1), L := sum_le_sum fun j _ => h₁ j
      _ ≤ _ := by
        rw [sum_const, card_range, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le d 1) hL
  have hh := add_le_add hsum (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg d))
  linarith only [hh]

/-- The suffix of the prefix coordinates is the negative weighted sum in (24). -/
theorem suffix_prefix_eq_weight (d j : ℕ) (z : ℕ → ℤ) :
    suffix d (prefixCoord z) j = -(∑ k ∈ range (d + 1), prefixWeight d j k * z k) := by
  classical
  unfold suffix prefixCoord
  rw [Finset.sum_neg_distrib]
  congr 1
  have hh (i : ℕ) (hi : i ∈ Ico j d) : (∑ k ∈ range (i + 1), z k) =
      ∑ k ∈ range (d + 1), if k ≤ i then z k else 0 := by
    rw [← sum_filter]
    congr 1
    ext k
    simp only [mem_filter, mem_range]
    have hd := (mem_Ico.mp hi).2
    omega
  rw [sum_congr rfl hh, sum_comm]
  apply sum_congr rfl
  intro k _
  rw [← sum_filter]
  have h : (Ico j d).filter (fun i : ℕ => k ≤ i) = Ico (max j k) d := by
    ext i
    simp only [mem_filter, mem_Ico]
    omega
  rw [h, sum_const, nsmul_eq_mul, Nat.card_Ico]
  unfold prefixWeight
  by_cases hk : max j k ≤ d
  · rw [min_eq_right hk, Nat.cast_sub hk]
  · have hd : d ≤ max j k := by omega
    rw [min_eq_left hd, Nat.sub_eq_zero_of_le hd, Nat.cast_zero, sub_self]

/-- Markov's bound in the normalization used for the good-discrepancy event. -/
theorem refinedNorm_upper_tail {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hG : G.IsRegularOfDegree d)
    (q : Fin (d + 1) → ℕ) (hq : Admissible d (Fintype.card V) q)
    (B : ℝ) (hB : 0 < B) :
    (labelMeasure V) {x | B < refinedNorm G d q x} ≤
      ENNReal.ofReal ((2 * (d : ℝ) * ((d : ℝ) * Real.sqrt (Fintype.card V : ℝ) +
        (d : ℝ) * ((d : ℝ) + 1))) / B) := by
  classical
  let μ := labelMeasure V
  let R := refinedNorm G d q
  have hR0 (x : V → ℝ) : 0 ≤ R x := by
    unfold R refinedNorm
    positivity
  let W (f : ℕ → ℤ) (x : V → ℝ) := |(∑ i : Fin (d + 1), (f i.val : ℝ) * (q i : ℝ)) -
    ∑ v, (f ((thresholdGraph G x).degree v) : ℝ)|
  have hInt (f : ℕ → ℤ) (hf : ∀ k ≤ d, |f k| ≤ (d : ℤ)) : Integrable (W f) μ :=
    integrable_weighted_abs G hG (fun k => (f k : ℝ)) (fun k hk => by exact_mod_cast hf k hk) _
  have hId : ∀ k ≤ d, |(k : ℤ)| ≤ (d : ℤ) := by
    intro k hk
    simpa using (show (k : ℤ) ≤ d by exact_mod_cast hk)
  have hI : Integrable R μ := by
    change Integrable (fun x => (∑ j ∈ range (d - 1), W (prefixWeight d (j + 1)) x) +
      (d : ℝ) * W (fun k => (k : ℤ)) x) μ
    exact (integrable_finsetSum _ (fun j _ => hInt _ (fun k _ => prefixWeight_bound d _ k))).add
      ((hInt _ hId).const_mul _)
  have ht := meas_ge_le_lintegral_div (μ := μ) (f := fun x => ENNReal.ofReal (R x))
    hI.aemeasurable.ennreal_ofReal (ENNReal.ofReal_ne_zero_iff.mpr hB) ENNReal.ofReal_ne_top
  have hsub : {x | B < R x} ⊆ {x | ENNReal.ofReal B ≤ ENNReal.ofReal (R x)} := by
    intro x hx
    exact ENNReal.ofReal_le_ofReal (show B < R x from hx).le
  rw [← ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall hR0),
    ← ENNReal.ofReal_div_of_pos hB] at ht
  exact (measure_mono hsub).trans (ht.trans (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right (expected_refinedNorm_le G hG q hq) hB.le)))

end IrregularRegular
