/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.OuterMeasure.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-! Joint threshold bounds for sums of shortfalls and aperture errors. -/

public section

namespace FPPLattice

open MeasureTheory Set
open scoped ENNReal

/-- The nonnegative grid index obtained by rounding strictly down at positive grid points. -/
private noncomputable def shortfallIndex (a s : ℝ) : ℕ := ⌈s / a⌉₊ - 1

private theorem shortfallIndex_spec {a s : ℝ} (ha : 0 < a) :
    (0 < shortfallIndex a s → a * shortfallIndex a s < s) ∧
      s ≤ a * ((shortfallIndex a s : ℝ) + 1) := by
  constructor
  · intro hn
    have hlt : shortfallIndex a s < ⌈s / a⌉₊ := by
      unfold shortfallIndex at *
      omega
    simpa [mul_comm a] using (lt_div_iff₀ ha).mp (Nat.lt_ceil.mp hlt)
  · have hn : ⌈s / a⌉₊ ≤ shortfallIndex a s + 1 := by
      unfold shortfallIndex
      omega
    have hle : s / a ≤ ((shortfallIndex a s : ℝ) + 1) := by
      exact (Nat.le_ceil _).trans (by exact_mod_cast hn)
    simpa [mul_comm a] using (div_le_iff₀ ha).mp hle

private theorem shortfallIndex_mono (a : ℝ) (ha : 0 < a) :
    Monotone (shortfallIndex a) := by
  intro s t hst
  exact Nat.sub_le_sub_right (Nat.ceil_le_ceil (div_le_div_of_nonneg_right hst ha.le)) _

private theorem shortfall_tsum_pow (r : ℝ≥0∞) (m : ℕ) :
    (∑' v : Fin m → ℕ, r ^ (∑ i, v i)) = (∑' n : ℕ, r ^ n) ^ m := by
  induction m with
  | zero =>
    let _ := Fintype.ofSubsingleton (fun i : Fin 0 => Fin.elim0 i : Fin 0 → ℕ)
    simp [tsum_fintype]
  | succ m ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => ℕ)).tsum_eq]
    rw [tsum_prod']
    simp only [Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero,
      Fin.cons_succ, pow_add, ENNReal.tsum_mul_left, ih]
    rw [ENNReal.tsum_mul_right]
    rw [pow_one, mul_comm]

private theorem shortfall_tsum_exp (m : ℕ) :
    (∑' v : Fin m → ℕ, ENNReal.ofReal (Real.exp (-(∑ i, (v i : ℝ)) / 2))) =
      ENNReal.ofReal (((1 - Real.exp (-(1 : ℝ) / 2))⁻¹) ^ m) := by
  let r : ℝ := Real.exp (-(1 : ℝ) / 2)
  have hr : 0 < r := Real.exp_pos _
  have hr₁ : r < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hpow (v : Fin m → ℕ) :
      ENNReal.ofReal (Real.exp (-(∑ i, (v i : ℝ)) / 2)) =
        ENNReal.ofReal r ^ (∑ i, v i) := by
    rw [← ENNReal.ofReal_pow hr.le, show r = Real.exp (-(1 : ℝ) / 2) from rfl,
      ← Real.exp_natCast_mul, Nat.cast_sum]
    congr 2
    ring
  simp_rw [hpow]
  change (∑' v : Fin m → ℕ, ENNReal.ofReal r ^ (∑ i, v i)) =
    ENNReal.ofReal ((1 - r)⁻¹ ^ m)
  rw [shortfall_tsum_pow, ENNReal.ofReal_pow (inv_nonneg.mpr (sub_nonneg.mpr hr₁.le))]
  congr 1
  simp_rw [← ENNReal.ofReal_pow hr.le]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => pow_nonneg hr.le n)
    (summable_geometric_of_lt_one hr.le hr₁), tsum_geometric_of_lt_one hr.le hr₁]

/-- **Sum of rounded shortfalls** (aperture.tex l.685–689): if the joint threshold events of `m`
nonnegative shortfalls, rounded down in units `a`, cost at most `K^m e^{−Σ k_i}`, then the sum
exceeds `b` with probability at most `C₁ (C₂ K)^m e^{−c b/a}`; the constants are absolute. -/
theorem exists_measure_sum_gt_le :
    ∃ C₁ C₂ c : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < c ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (m : ℕ) (S : Fin m → Ω → ℝ) (a K : ℝ),
        0 < a → 1 ≤ K → (∀ i ω, 0 ≤ S i ω) →
        (∀ k : Fin m → ℕ, P {ω | ∀ i, 0 < k i → a * k i < S i ω} ≤
          ENNReal.ofReal (K ^ m * Real.exp (-(∑ i, (k i : ℝ))))) →
        ∀ b : ℝ, P {ω | b < ∑ i, S i ω} ≤
          ENNReal.ofReal (C₁ * (C₂ * K) ^ m * Real.exp (-(c * b / a))) := by
  let G : ℝ := (1 - Real.exp (-(1 : ℝ) / 2))⁻¹
  have hG : 0 < G := inv_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)))
  refine ⟨1, Real.exp (1 / 2) * G, 1 / 2, by norm_num, by positivity, by norm_num, ?_⟩
  intro Ω _ P m S a K ha hK _ htail b
  let E (v : Fin m → ℕ) : Set Ω :=
    if b / a - m ≤ ∑ i, (v i : ℝ) then {ω | ∀ i, 0 < v i → a * v i < S i ω} else ∅
  have hcover : {ω | b < ∑ i, S i ω} ⊆ ⋃ v, E v := by
    intro ω hω
    let v (i : Fin m) := shortfallIndex a (S i ω)
    have hsum : (∑ i, S i ω) ≤ a * ((∑ i, (v i : ℝ)) + m) := by
      have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m)))
        (fun i _ => (shortfallIndex_spec (s := S i ω) ha).2)
      rw [mul_add, Finset.mul_sum]
      simpa only [mul_add, mul_one, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm (m : ℝ)] using h
    have hv : b / a - m ≤ ∑ i, (v i : ℝ) := by
      apply sub_le_iff_le_add.mpr
      exact (div_le_iff₀ ha).mpr (by simpa [mul_comm a] using (le_of_lt hω).trans hsum)
    refine mem_iUnion.mpr ⟨v, ?_⟩
    simp only [E, ite_eq_left hv]
    exact fun i => (shortfallIndex_spec ha).1
  let A : ℝ := K ^ m * Real.exp (-(b / a - m) / 2)
  have hA : 0 ≤ A := mul_nonneg (pow_nonneg (zero_le_one.trans hK) _) (Real.exp_pos _).le
  have hbound (v : Fin m → ℕ) :
      P (E v) ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-(∑ i, (v i : ℝ)) / 2)) := by
    by_cases hv : b / a - m ≤ ∑ i, (v i : ℝ)
    · simp only [E, ite_eq_left hv, ← ENNReal.ofReal_mul hA]
      apply (htail v).trans (ENNReal.ofReal_le_ofReal ?_)
      dsimp only [A]
      rw [mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    · simp only [E, ite_eq_right hv, measure_empty, zero_le]
  calc
    _ ≤ P (⋃ v, E v) := measure_mono hcover
    _ ≤ ∑' v, P (E v) := measure_iUnion_le E
    _ ≤ ∑' v : Fin m → ℕ,
          ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-(∑ i, (v i : ℝ)) / 2)) :=
      tsum_le_tsum hbound
    _ = _ := by
      rw [ENNReal.tsum_mul_left, shortfall_tsum_exp, ← ENNReal.ofReal_mul hA]
      congr 1
      dsimp only [A, G]
      rw [show -(b / a - (m : ℝ)) / 2 = (m : ℝ) * (1 / 2) + -((1 / 2) * b / a) by ring,
        Real.exp_add, Real.exp_natCast_mul, mul_pow, mul_pow]
      ring

/-- On the positive grid, the convex part and the linear part both dominate the
same linear function of the threshold. -/
private theorem shortfall_min_rpow_ge {q z u : ℝ} (hq : 0 < q) (hz : 1 ≤ z)
    (hu : q / z ≤ u) :
    min 1 (q ^ ((3 : ℝ) / 7)) * z ^ ((1 : ℝ) / 21) * u ≤
      min ((z ^ ((1 : ℝ) / 3) * u) ^ ((10 : ℝ) / 7)) (z ^ ((1 : ℝ) / 3) * u) := by
  have hz₀ : 0 < z := zero_lt_one.trans_le hz
  have hu₀ : 0 ≤ u := (div_pos hq hz₀).le.trans hu
  let t := z ^ ((1 : ℝ) / 3) * u
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hscale : z ^ ((1 : ℝ) / 3) * (q / z) = q * z ^ (-(2 : ℝ) / 3) := by
    rw [show -(2 : ℝ) / 3 = 1 / 3 + -1 by norm_num,
      Real.rpow_add hz₀, Real.rpow_neg_one, div_eq_mul_inv]
    ring
  have hpow : q ^ ((3 : ℝ) / 7) * z ^ (-(2 : ℝ) / 7) ≤ t ^ ((3 : ℝ) / 7) := by
    have h := Real.rpow_le_rpow (show 0 ≤ q * z ^ (-(2 : ℝ) / 3) by positivity)
      (show q * z ^ (-(2 : ℝ) / 3) ≤ t by
        rw [← hscale]
        exact mul_le_mul_of_nonneg_left hu (by positivity)) (by norm_num : 0 ≤ (3 : ℝ) / 7)
    rw [Real.mul_rpow hq.le (by positivity), ← Real.rpow_mul hz₀.le,
      show (-(2 : ℝ) / 3) * (3 / 7) = -2 / 7 by norm_num] at h
    exact h
  apply le_min
  · have h := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (min_le_right 1 (q ^ ((3 : ℝ) / 7)))
        (by positivity : 0 ≤ z ^ (-(2 : ℝ) / 7))).trans hpow) ht
    have heq : t ^ ((3 : ℝ) / 7) * t = t ^ ((10 : ℝ) / 7) := by
      calc
        _ = t ^ ((3 : ℝ) / 7) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by
          rw [← Real.rpow_add' ht (by norm_num : (3 : ℝ) / 7 + 1 ≠ 0)]
          congr 1
          norm_num
    rw [heq] at h
    convert h using 1
    have hzpow : z ^ ((1 : ℝ) / 21) = z ^ (-(2 : ℝ) / 7) * z ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_add hz₀]
      congr 1
      norm_num
    rw [hzpow]
    dsimp only [t]
    ring
  · exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (by positivity) (min_le_left _ _) |>.trans
        (Real.rpow_le_rpow_of_exponent_le hz (by norm_num))) hu₀

private theorem shortfall_truncated_sum_ge {Ω : Type*} {m : ℕ} (S : Fin m → Ω → ℝ)
    (ω : Ω) {d : ℝ} (hd : 0 ≤ d) (hS : ∀ i, 0 ≤ S i ω) (hω : d ≤ ∑ i, S i ω) :
    d ≤ ∑ i, min d (S i ω) := by
  classical
  by_cases h : ∃ i, d ≤ S i ω
  · obtain ⟨i, hi⟩ := h
    calc
      d = min d (S i ω) := (min_eq_left hi).symm
      _ ≤ ∑ j, min d (S j ω) :=
        Finset.single_le_sum (fun j _ => le_min hd (hS j)) (Finset.mem_univ i)
  · have hi (i : Fin m) : min d (S i ω) = S i ω :=
      min_eq_right (not_le.mp (fun hle => h ⟨i, hle⟩)).le
    simpa only [hi] using hω

/-- **Sum of errors with a convex–linear tail** (aperture.tex eq. `sumtail` l.439–447): `m ≤ C₀ k`
nonnegative errors, each with marginal tail `P(u < S_i) ≤ C exp(−x min((k^{1/3}u)^{10/7},
  k^{1/3}u))`
(the inverse of eq. `unit`), whose joint threshold events cost at most the product of the marginal
bounds to the power `κ`: the sum exceeds `d` with probability at most `C' exp(−c' k^{1/21} x)`,
`C'` depending on `k, C₀, d, C, κ` and `c'` only on `C₀, d, κ`. -/
theorem exists_measure_sum_ge_le_of_tail (C₀ d κ : ℝ) (hC₀ : 0 < C₀) (hd : 0 < d) (hκ : 0 < κ)
    (hκ₁ : κ ≤ 1) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ (k : ℕ) (C : ℝ), 1 ≤ k → 1 ≤ C → ∃ C' : ℝ, 0 < C' ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (m : ℕ) (S : Fin m → Ω → ℝ) (x : ℝ),
        (m : ℝ) ≤ C₀ * k → 1 ≤ x → (∀ i ω, 0 ≤ S i ω) →
        (∀ u : Fin m → ℝ, (∀ i, 0 ≤ u i) →
          P {ω | ∀ i, 0 < u i → u i < S i ω} ≤
            ENNReal.ofReal (∏ i, (if 0 < u i then
              (C * Real.exp (-(x * min (((k : ℝ) ^ ((1 : ℝ) / 3) * u i) ^ ((10 : ℝ) / 7))
                ((k : ℝ) ^ ((1 : ℝ) / 3) * u i)))) ^ κ else 1))) →
        P {ω | d ≤ ∑ i, S i ω} ≤
          ENNReal.ofReal (C' * Real.exp (-(c' * (k : ℝ) ^ ((1 : ℝ) / 21) * x))) := by
  let q := d / (4 * C₀)
  let B := min 1 (q ^ ((3 : ℝ) / 7))
  have hq : 0 < q := by dsimp [q]; positivity
  have hB : 0 < B := lt_min zero_lt_one (Real.rpow_pos_of_pos hq _)
  refine ⟨κ * B * (d / 2), by positivity, ?_⟩
  intro k C hk hC
  have hk₁ : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  let a := q / (k : ℝ)
  have ha : 0 < a := div_pos hq (zero_lt_one.trans_le hk₁)
  let N := ⌈d / a⌉₊ + 1
  let M := ⌈C₀ * (k : ℝ)⌉₊
  let D := (N : ℝ) * C
  have hN : 1 ≤ (N : ℝ) := by
    exact_mod_cast (Nat.succ_le_succ (Nat.zero_le ⌈d / a⌉₊))
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le hN hC
  refine ⟨D ^ M, pow_pos (zero_lt_one.trans_le hD) _, ?_⟩
  intro Ω _ P m S x hm hx hS htail
  classical
  let u (v : Fin m → Fin N) (i : Fin m) : ℝ := a * (v i).val
  let E (v : Fin m → Fin N) : Set Ω :=
    if d / 2 ≤ ∑ i, u v i then {ω | ∀ i, 0 < u v i → u v i < S i ω} else ∅
  have hcover : {ω | d ≤ ∑ i, S i ω} ⊆ ⋃ v, E v := by
    intro ω hω
    let T (i : Fin m) := min d (S i ω)
    let v (i : Fin m) : Fin N :=
      ⟨shortfallIndex a (T i), by
        have h := shortfallIndex_mono a ha (min_le_left d (S i ω))
        have h' : shortfallIndex a d ≤ ⌈d / a⌉₊ := Nat.sub_le _ _
        exact Nat.lt_succ_of_le (h.trans h')⟩
    have hsum : d ≤ (∑ i, u v i) + a * m := by
      apply (shortfall_truncated_sum_ge S ω hd.le (fun i => hS i ω) hω).trans
      have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m)))
        (fun i _ => (shortfallIndex_spec (s := T i) ha).2)
      simpa only [T, v, u, mul_add, mul_one, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm (m : ℝ)] using h
    have hloss : a * m ≤ d / 4 := by
      refine (mul_le_mul_of_nonneg_left hm ha.le).trans_eq ?_
      dsimp [a, q]
      field_simp [ne_of_gt hC₀, ne_of_gt (zero_lt_one.trans_le hk₁)]
    refine mem_iUnion.mpr ⟨v, ?_⟩
    simp only [E, ite_eq_left (by linarith : d / 2 ≤ ∑ i, u v i)]
    intro i hi
    have hv : 0 < (v i).val := by
      by_contra! h
      simp [u, Nat.eq_zero_of_le_zero h] at hi
    exact ((shortfallIndex_spec ha).1 hv).trans_le (min_le_right d (S i ω))
  let F (t : ℝ) :=
    min (((k : ℝ) ^ ((1 : ℝ) / 3) * t) ^ ((10 : ℝ) / 7)) ((k : ℝ) ^ ((1 : ℝ) / 3) * t)
  let L : ℝ := B * (k : ℝ) ^ ((1 : ℝ) / 21)
  let W : ℝ := Real.exp (-((κ * B * (d / 2)) * (k : ℝ) ^ ((1 : ℝ) / 21) * x))
  have hW : 0 < W := Real.exp_pos _
  have hu (v : Fin m → Fin N) (i : Fin m) : 0 ≤ u v i := by dsimp [u]; positivity
  have hF (v : Fin m → Fin N) (i : Fin m) : L * u v i ≤ F (u v i) := by
    by_cases hi : 0 < u v i
    · have hval : 1 ≤ ((v i).val : ℝ) := by
        have hv : 0 < (v i).val := by
          by_contra! h
          simp [u, Nat.eq_zero_of_le_zero h] at hi
        exact_mod_cast hv
      apply shortfall_min_rpow_ge hq hk₁
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hval ha.le
    · have hz := le_antisymm (le_of_not_gt hi) (hu v i)
      simp [F, hz, Real.zero_rpow (by norm_num : (10 : ℝ) / 7 ≠ 0)]
  have hevent (v : Fin m → Fin N) : P (E v) ≤ ENNReal.ofReal (C ^ m * W) := by
    by_cases hv : d / 2 ≤ ∑ i, u v i
    · simp only [E, ite_eq_left hv]
      apply (htail (u v) (hu v)).trans (ENNReal.ofReal_le_ofReal ?_)
      have hfactor (i : Fin m) :
          (if 0 < u v i then (C * Real.exp (-(x * F (u v i)))) ^ κ else 1) ≤
            C * Real.exp (-(κ * x * F (u v i))) := by
        by_cases hi : 0 < u v i
        · rw [ite_eq_left hi, Real.mul_rpow (zero_le_one.trans hC) (Real.exp_pos _).le,
            ← Real.exp_mul, show -(x * F (u v i)) * κ = -(κ * x * F (u v i)) by ring]
          exact mul_le_mul_of_nonneg_right
            (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hC hκ₁)
            (Real.exp_pos _).le
        · have hz := le_antisymm (le_of_not_gt hi) (hu v i)
          simpa [ite_eq_right hi, F, hz, Real.zero_rpow (by norm_num : (10 : ℝ) / 7 ≠ 0)] using hC
      calc
        _ ≤ ∏ i, C * Real.exp (-(κ * x * F (u v i))) := by
          apply Finset.prod_le_prod₀
          · intro i _
            split <;> positivity
          · exact fun i _ => hfactor i
        _ = C ^ m * Real.exp (-(κ * x * ∑ i, F (u v i))) := by
          rw [Finset.prod_mul_distrib, ← Real.exp_sum]
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rw [Finset.mul_sum, Finset.sum_neg_distrib]
        _ ≤ C ^ m * W := by
          have hL : 0 ≤ L := by dsimp [L]; positivity
          have hsum : L * (d / 2) ≤ ∑ i, F (u v i) := by
            refine (mul_le_mul_of_nonneg_left hv hL).trans ?_
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum (fun i _ => hF v i)
          have hscaled := mul_le_mul_of_nonneg_left hsum
            (mul_nonneg hκ.le (zero_le_one.trans hx))
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.exp_le_exp.mpr
          rw [show κ * B * (d / 2) * (k : ℝ) ^ ((1 : ℝ) / 21) * x =
            κ * x * (L * (d / 2)) by dsimp [L]; ring]
          exact neg_le_neg hscaled
    · simp only [E, ite_eq_right hv, measure_empty, zero_le]
  calc
    _ ≤ P (⋃ v, E v) := measure_mono hcover
    _ ≤ ∑' v, P (E v) := measure_iUnion_le E
    _ ≤ ∑' _ : Fin m → Fin N, ENNReal.ofReal (C ^ m * W) := tsum_le_tsum hevent
    _ = ENNReal.ofReal (D ^ m * W) := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      simp only [Nat.cast_pow, D, mul_pow, mul_assoc]
    _ ≤ _ := by
      have hmM : m ≤ M := by
        exact_mod_cast hm.trans (Nat.le_ceil _)
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hD hmM) hW.le)

end FPPLattice
