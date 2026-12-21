/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.FieldProbability.Chain.ScaleMoment
import LeanPool.KPZDirectedLandscape.FieldProbability.Nets.PairReduction
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A sparse set of coarse edges controls all pairs within a starting radius. -/

public section

namespace KPZDirectedLandscape.FieldProbability

open MeasureTheory Set
open scoped ENNReal NNReal

/-- The (j)-th dyadic radius based at the diameter. -/
@[expose] noncomputable def fieldDyadicRadius (Δ : ℝ≥0) (j : ℕ) : ℝ≥0 :=
  Δ * (1 / 2 : ℝ≥0) ^ j

theorem fieldDyadicRadius_pos {Δ : ℝ≥0} (hΔ : 0 < Δ) (j : ℕ) :
    0 < fieldDyadicRadius Δ j :=
  mul_pos hΔ (pow_pos (by norm_num) _)

theorem fieldDyadicRadius_le (Δ : ℝ≥0) (j : ℕ) : fieldDyadicRadius Δ j ≤ Δ :=
  mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le (by norm_num))

/-- The sparse-edge budget at dyadic index (j). -/
@[expose] noncomputable def fieldDyadicBudget (C₀ Δ : ℝ≥0) (Q : ℝ) (j : ℕ) : ℕ :=
  (⌈((C₀ * (Δ / 2) ^ (-Q) : ℝ≥0) : ℝ)⌉₊ + 1) + ⌈Q⌉₊ * j

theorem fieldDyadicBudget_pos (C₀ Δ : ℝ≥0) (Q : ℝ) (j : ℕ) :
    0 < fieldDyadicBudget C₀ Δ Q j := by
  unfold fieldDyadicBudget
  omega

theorem fieldDyadicBudget_le (C₀ Δ : ℝ≥0) (Q : ℝ) (j : ℕ) :
    C₀ * (fieldDyadicRadius Δ j / 2) ^ (-Q) ≤ (2 : ℝ≥0) ^ fieldDyadicBudget C₀ Δ Q j := by
  let K₀ := ⌈((C₀ * (Δ / 2) ^ (-Q) : ℝ≥0) : ℝ)⌉₊ + 1
  let K₁ := ⌈Q⌉₊
  have hbase : C₀ * (Δ / 2) ^ (-Q) ≤ (2 : ℝ≥0) ^ K₀ := by
    have hc : ((C₀ * (Δ / 2) ^ (-Q) : ℝ≥0) : ℝ) ≤ (K₀ : ℝ) :=
      (Nat.le_ceil _).trans (by dsimp only [K₀]; exact_mod_cast Nat.le_add_right _ _)
    have hcast : ((K₀ : ℕ) : ℝ≥0) ≤ (2 : ℝ≥0) ^ K₀ := by
      exact_mod_cast (Nat.lt_pow_self (n := K₀) (show 1 < 2 by decide)).le
    exact (NNReal.coe_le_coe.mp hc).trans hcast
  change _ ≤ (2 : ℝ≥0) ^ (K₀ + K₁ * j)
  have hpow : (((1 / 2 : ℝ≥0) ^ j) ^ (-Q)) = ((2 : ℝ≥0) ^ Q) ^ j := by
    rw [← NNReal.rpow_natCast_mul, show (j : ℝ) * -Q = -(Q * j) by ring,
      NNReal.rpow_neg, NNReal.rpow_mul_natCast, ← inv_pow,
      show (1 / 2 : ℝ≥0) = (2 : ℝ≥0)⁻¹ by rw [one_div],
      NNReal.inv_rpow, inv_inv]
  rw [fieldDyadicRadius, mul_div_right_comm, NNReal.mul_rpow, ← mul_assoc, hpow,
    pow_add, pow_mul]
  refine mul_le_mul' hbase (pow_le_pow_left₀ zero_le ?_ _)
  rw [← NNReal.rpow_natCast]
  exact NNReal.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil Q)

private noncomputable def fieldCoarseFactor (C₀ : ℝ≥0) (Q q : ℝ) : ℝ≥0 :=
  2 * C₀ * (1 / 2 : ℝ≥0) ^ (-Q) * (5 : ℝ≥0) ^ q

/-- The factor in the close-pair moment, apart from the radius and budget powers. -/
noncomputable def fieldClosePairFactor (C₀ : ℝ≥0) (Q : ℝ) (p : ℝ≥0) (q : ℝ) : ℝ≥0 :=
  (4 : ℝ≥0) ^ (p : ℝ) * (fieldProjectionFactor C₀ Q p q + fieldCoarseFactor C₀ Q q)

private theorem field_projected_dist_le {S : Type*} [MetricSpace S] (π : S → S)
    (δ : ℝ) (hπ : ∀ x, dist x (π x) ≤ 2 * δ) {x y : S} (hxy : dist x y ≤ δ) :
    dist (π x) (π y) ≤ 5 * δ := by
  have hx := hπ x
  have hy := hπ y
  have ht := dist_triangle4 (π x) x y (π y)
  rw [dist_comm (π x) x] at ht
  linarith only [ht, hx, hy, hxy]

private theorem field_close_nndist_le {S Ω : Type*} (U : S → Ω → ℝ)
    (π : S → S) (E : Finset (S × S)) (P : Ω → ℝ≥0)
    (hP : ∀ x ω, nndist (U x ω) (U (π x) ω) ≤ P ω)
    {x y z : S} (hx : (z, π x) ∈ E) (hy : (z, π y) ∈ E) (ω : Ω) :
    nndist (U x ω) (U y ω) ≤ 4 * max (P ω) (fieldEdgeMax E U ω) := by
  let m := max (P ω) (fieldEdgeMax E U ω)
  have he (t : S) (ht : (z, π t) ∈ E) : nndist (U z ω) (U (π t) ω) ≤ m :=
    (Finset.le_sup (f := fun e => nndist (U e.1 ω) (U e.2 ω)) ht).trans (le_max_right _ _)
  have hproj (t : S) : nndist (U t ω) (U (π t) ω) ≤ m := (hP t ω).trans (le_max_left _ _)
  have hm : nndist (U (π x) ω) (U (π y) ω) ≤ m + m := by
    refine (nndist_triangle _ (U z ω) _).trans ?_
    rw [nndist_comm (U (π x) ω) (U z ω)]
    exact add_le_add (he x hx) (he y hy)
  calc
    _ ≤ nndist (U x ω) (U (π x) ω) +
        nndist (U (π x) ω) (U (π y) ω) + nndist (U (π y) ω) (U y ω) :=
      NNReal.coe_le_coe.mp (by
        simpa only [NNReal.coe_add, dist_nndist] using
          dist_triangle4 (U x ω) (U (π x) ω) (U (π y) ω) (U y ω))
    _ ≤ m + (m + m) + m := by
      rw [nndist_comm (U (π y) ω) (U y ω)]
      exact add_le_add (add_le_add (hproj x) hm) (hproj y)
    _ = _ := by change m + (m + m) + m = 4 * m; ring

private theorem field_close_moment_power_le {a b c : ℝ≥0} {p : ℝ} (hp : 0 ≤ p)
    (h : a ≤ 4 * max b c) :
    a ^ p ≤ (4 : ℝ≥0) ^ p * (b ^ p + c ^ p) := by
  refine (NNReal.rpow_le_rpow h hp).trans ?_
  rw [NNReal.mul_rpow]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  rcases le_total b c with hbc | hcb
  · rw [max_eq_right hbc]
    exact le_add_of_nonneg_left zero_le
  · rw [max_eq_left hcb]
    exact le_add_of_nonneg_right zero_le

private theorem field_coarse_bound {n : ℕ} (C₀ δ : ℝ≥0) (Q q : ℝ) (A : ℝ≥0)
    (k : ℕ) (hδ : 0 < δ) (hcard : (n : ℝ≥0) ≤ 2 * (C₀ * (δ / 2) ^ (-Q))) :
    (n : ℝ≥0) * (A * (5 * δ * (k : ℝ≥0)) ^ q) ≤
      A * ((fieldCoarseFactor C₀ Q q * δ ^ (q - Q)) * (k : ℝ≥0) ^ q) := by
  refine (mul_le_mul_of_nonneg_right hcard zero_le).trans_eq ?_
  rw [div_eq_mul_inv, NNReal.mul_rpow, NNReal.mul_rpow, NNReal.mul_rpow,
    show q - Q = -Q + q by ring, NNReal.rpow_add hδ.ne']
  simp only [fieldCoarseFactor, one_div]
  ring

private theorem field_lintegral_close_envelope {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (P S : Ω → ℝ≥0) (hP : Measurable P) (hS : Measurable S) {p : ℝ} (hp : 0 ≤ p)
    (A D a b u : ℝ≥0)
    (h₁ : ∫⁻ ω, (↑(P ω ^ p) : ℝ≥0∞) ∂μ ≤ (↑(A * (a * D)) : ℝ≥0∞))
    (h₂ : ∫⁻ ω, (↑(S ω ^ p) : ℝ≥0∞) ∂μ ≤ (↑(A * ((b * D) * u)) : ℝ≥0∞)) :
    ∫⁻ ω, (↑((4 : ℝ≥0) ^ p * (P ω ^ p + S ω ^ p)) : ℝ≥0∞) ∂μ ≤
      (↑(A * (((4 : ℝ≥0) ^ p * (a + b)) * D) * (1 + u)) : ℝ≥0∞) := by
  simp only [ENNReal.coe_mul, ENNReal.coe_add] at h₁ h₂ ⊢
  have hm : Measurable (fun ω => (↑(P ω ^ p) : ℝ≥0∞) + (↑(S ω ^ p) : ℝ≥0∞)) :=
    (measurable_fieldMomentPower hP hp).fun_add (measurable_fieldMomentPower hS hp)
  rw [lintegral_const_mul _ hm, lintegral_add_left (measurable_fieldMomentPower hP hp) _]
  refine (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) zero_le).trans ?_
  have hsum : a * D + b * D * u ≤ (a + b) * D * (1 + u) := calc
    _ ≤ a * D * (1 + u) + b * D * (1 + u) := add_le_add
      (by rw [mul_add, mul_one]; exact le_add_of_nonneg_right zero_le)
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le) zero_le)
    _ = _ := by ring
  have hbound :
      (4 : ℝ≥0) ^ p * (A * (a * D) + A * (b * D * u)) ≤
        A * ((4 : ℝ≥0) ^ p * (a + b) * D) * (1 + u) := by
    rw [← mul_add]
    calc
      _ ≤ (4 : ℝ≥0) ^ p * (A * ((a + b) * D * (1 + u))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum zero_le) zero_le
      _ = _ := by ring
  simpa only [ENNReal.coe_mul, ENNReal.coe_add] using ENNReal.coe_le_coe.mpr hbound

/-- A measurable envelope for increments of all pairs within the starting radius. -/
theorem exists_fieldClosePair_moment_le {K Ω : Type*} [MetricSpace K] [MeasurableSpace Ω]
    (s : Finset K) (μ : Measure Ω) (U : s → Ω → ℝ) (hU : ∀ x, Measurable (U x))
    (C₀ δ : ℝ≥0) (Q q : ℝ) (p A : ℝ≥0)
    (hδ : 0 < δ) (hδD : (δ : ℝ) ≤ Metric.diam (univ : Set K))
    (hq : Q < q) (hq₀ : 0 ≤ q) (hp : 0 < p)
    (hcover : ∀ r : ℝ≥0, 0 < r → (r : ℝ) ≤ Metric.diam (univ : Set K) →
      ∃ v : Finset K, (v.card : ℝ) ≤ (C₀ : ℝ) * (r : ℝ) ^ (-Q) ∧
        ∀ x : K, ∃ y ∈ v, dist x y ≤ r)
    (hA : ∀ x y, ∫⁻ ω, (↑(nndist (U x ω) (U y ω) ^ (p : ℝ)) : ℝ≥0∞) ∂μ ≤
      (↑(A * nndist x y ^ q) : ℝ≥0∞))
    (k : ℕ) (hk : 0 < k) (hkcard : C₀ * (δ / 2) ^ (-Q) ≤ (2 : ℝ≥0) ^ k) :
    ∃ F : Ω → ℝ≥0∞, Measurable F ∧
      (∀ x y : s, nndist x y ≤ δ → ∀ ω, (↑(nndist (U x ω) (U y ω) ^ (p : ℝ)) : ℝ≥0∞) ≤ F ω) ∧
      ∫⁻ ω, F ω ∂μ ≤
        (↑(A * ((fieldClosePairFactor C₀ Q p q * δ ^ (q - Q)) *
          (1 + (k : ℝ≥0) ^ q))) : ℝ≥0∞) := by
  obtain ⟨v, π, P, hv, hπ, hPm, hP, hPint⟩ :=
    exists_fieldProjection_moment_le s μ U hU C₀ δ Q q p A hδ hδD hq hq₀ hp hcover hA
  have hvk : v.card ≤ 2 ^ k := by exact_mod_cast hv.trans hkcard
  have hc : 0 < 5 * (δ : ℝ) := mul_pos (by norm_num) (NNReal.coe_pos.mpr hδ)
  obtain ⟨E, hEc, hEd, hEp⟩ := exists_sparse_fieldPairs v (5 * (δ : ℝ)) hc 2 k (by decide) hk hvk
  let S := fieldEdgeMax E U
  have hSm : Measurable S := measurable_fieldEdgeMax E hU
  have hpR : 0 < (p : ℝ) := NNReal.coe_pos.mpr hp
  have hcard : (E.card : ℝ≥0) ≤ 2 * (C₀ * (δ / 2) ^ (-Q)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hv zero_le)
    exact_mod_cast hEc
  have hrad (e : s × s) (he : e ∈ E) : nndist e.1 e.2 ≤ 5 * δ * (k : ℝ≥0) := by
    apply NNReal.coe_le_coe.mp
    simpa only [dist_nndist, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast]
      using (hEd e he).2.2
  have hSint :
      ∫⁻ ω, (↑(S ω ^ (p : ℝ)) : ℝ≥0∞) ∂μ ≤
        (↑(A * ((fieldCoarseFactor C₀ Q q * δ ^ (q - Q)) * (k : ℝ≥0) ^ q)) : ℝ≥0∞) :=
    (lintegral_fieldEdgeMax_pow_le μ E U hU hpR hq₀ A _ hA hrad).trans
      (ENNReal.coe_le_coe.mpr (field_coarse_bound C₀ δ Q q A k hδ hcard))
  refine ⟨fun ω => (↑((4 : ℝ≥0) ^ (p : ℝ) * (P ω ^ (p : ℝ) + S ω ^ (p : ℝ))) : ℝ≥0∞),
    ?_, ?_, ?_⟩
  · simpa only [ENNReal.coe_mul, ENNReal.coe_add] using
      ((measurable_fieldMomentPower hPm hpR.le).fun_add
        (measurable_fieldMomentPower hSm hpR.le)).const_mul
          (↑((4 : ℝ≥0) ^ (p : ℝ)) : ℝ≥0∞)
  · intro x y hxy ω
    have hd := field_projected_dist_le π δ (fun t => (hπ t).2) (NNReal.coe_le_coe.mpr hxy)
    obtain ⟨z, hx, hy⟩ := hEp (π x) (hπ x).1 (π y) (hπ y).1 hd
    exact ENNReal.coe_le_coe.mpr (field_close_moment_power_le hpR.le
      (field_close_nndist_le U π E P hP hx hy ω))
  · simpa only [fieldClosePairFactor, mul_assoc] using
      field_lintegral_close_envelope μ P S hPm hSm hpR.le A (δ ^ (q - Q))
        (fieldProjectionFactor C₀ Q p q) (fieldCoarseFactor C₀ Q q)
        ((k : ℝ≥0) ^ q) hPint hSint

end KPZDirectedLandscape.FieldProbability
