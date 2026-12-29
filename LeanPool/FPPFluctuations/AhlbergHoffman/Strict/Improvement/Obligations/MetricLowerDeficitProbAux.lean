/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MetricLowerDeficitProbAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ProxyPath
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ShapeNormLeMeanPassage

/-!
# Helpers for `metric_lowerDeficit_prob`: the assembly

* `pair_prob_le`: for a vertex pair at `ℓ¹` distance `R ≤ 4 C₁ n` the lower deficit `n^(9/10)` has
probability at
  most `C exp (-c n^(9/80))`, for `n` large. Distances `R ≤ n^(9/20)` use `T ≥ 0` and `μ ≤ μ_max
  |·|₁`; larger
  ones use `μ ≤ g` (`shapeNorm_le_meanPassage`), `C R^(7/8) ≤ n^(9/10)` and the tail of
  `proxy_path`, translated
  to the pair by invariance of the law, with `R^(1/4) ≥ n^(9/80)`.
* `box_prob_le`: the union bound over the at most `(2 C₁ n + 1)⁴` vertex pairs of a box, uniformly
in its centre.
* `tendsto_main`: the conclusion of `metric_lowerDeficit_prob`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.MetricLowerDeficitProbAux

/-- Two reals within `r` of `a` are within `2 r` of each other. -/
theorem abs_sub_le_two {u v a r : ℝ} (hu : |u - a| ≤ r) (hv : |v - a| ≤ r) : |v - u| ≤ 2 * r := by
  rw [abs_le] at hu hv ⊢
  constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]

/-- The probability that the lower deficit `n^(9/10)` occurs at a fixed vertex pair at distance `≤ 4
C₁ n`.
-/
theorem pair_prob_le
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (C₁ : ℝ) (hC₁ : 0 < C₁) :
    ∃ (C c : ℝ) (N₀ : ℕ), 0 < C ∧ 0 < c ∧ ∀ n : ℕ, N₀ ≤ n → ∀ x y : ℤ × ℤ,
      (((y - x).1.natAbs + (y - x).2.natAbs : ℕ) : ℝ) ≤ 4 * C₁ * n →
      P {ω | (passageTime ω x y : ℝ) < μ.val (toPlane y - toPlane x) - (n : ℝ) ^ (9 / 10 : ℝ)} ≤
        ENNReal.ofReal (C * Real.exp (-(c * (n : ℝ) ^ (9 / 80 : ℝ)))) := by
  obtain ⟨K₀, hK₀, C, c, hC, hc, hmain, -⟩ := proxy_path P F hPF p hp hMoment hAtom μ hμ
  set M : ℝ := μ.val (toPlane (1, 0)) + μ.val (toPlane (0, 1)) with hM
  set A : ℝ := C * (4 * C₁) ^ (7 / 8 : ℝ) with hA
  have hev : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ M ≤ (n : ℝ) ^ (9 / 20 : ℝ) ∧ A ≤ (n : ℝ) ^ (1 / 40 : ℝ) :=
    by
    have h1 := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 20)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop M
    have h2 := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 40)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop A
    filter_upwards [eventually_ge_atTop 1, h1, h2] with n hn h1 h2
    exact ⟨hn, h1, h2⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hev
  refine ⟨C, c, N₀, hC, hc, fun n hn x y hR => ?_⟩
  obtain ⟨hn1, hMn, hAn⟩ := hN₀ n hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  rw [toPlane_sub]
  set R : ℕ := (y - x).1.natAbs + (y - x).2.natAbs with hRdef
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hμz : μ.val (toPlane (y - x)) ≤ M * R := seminorm_toPlane_le μ.val (y - x)
  by_cases hsmall : (R : ℝ) ≤ (n : ℝ) ^ (9 / 20 : ℝ)
  · -- short pairs: the event is empty
    have hempty : {ω : Config | (passageTime ω x y : ℝ) <
        μ.val (toPlane (y - x)) - (n : ℝ) ^ (9 / 10 : ℝ)} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 fun ω hω => ?_
      have hω' : (passageTime ω x y : ℝ) < μ.val (toPlane (y - x)) - (n : ℝ) ^ (9 / 10 : ℝ) := hω
      have hT : (0 : ℝ) ≤ passageTime ω x y := NNReal.coe_nonneg _
      have hsq : (n : ℝ) ^ (9 / 20 : ℝ) * (n : ℝ) ^ (9 / 20 : ℝ) = (n : ℝ) ^ (9 / 10 : ℝ) := by
        rw [← Real.rpow_add hnpos]; norm_num
      have := mul_le_mul hMn hsmall hR0 (Real.rpow_nonneg hnpos.le _)
      linarith
    rw [hempty, measure_empty]
    exact zero_le
  · -- long pairs: `proxy_path`
    have hlarge : (n : ℝ) ^ (9 / 20 : ℝ) < R := not_le.1 hsmall
    have hn1' : (1 : ℝ) ≤ (n : ℝ) ^ (9 / 20 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hn1) (by norm_num)
    have hR1 : 1 ≤ R := by
      have : (1 : ℝ) < R := lt_of_le_of_lt hn1' hlarge
      exact_mod_cast this.le
    have htail := (hmain R hR1 (y - x) rfl).2.2.2
    have hg : μ.val (toPlane (y - x)) ≤ (meanPassage P (y - x)).toReal :=
      shapeNorm_le_meanPassage P F hPF p hp hMoment hAtom μ hμ (y - x)
    -- `C R^(7/8) ≤ n^(9/10)`
    have h78 : C * (R : ℝ) ^ (7 / 8 : ℝ) ≤ (n : ℝ) ^ (9 / 10 : ℝ) := by
      have h1 : (R : ℝ) ^ (7 / 8 : ℝ) ≤ (4 * C₁ * n) ^ (7 / 8 : ℝ) :=
        Real.rpow_le_rpow hR0 hR (by norm_num)
      rw [Real.mul_rpow (by positivity) hnpos.le] at h1
      have h2 : C * (R : ℝ) ^ (7 / 8 : ℝ) ≤ A * (n : ℝ) ^ (7 / 8 : ℝ) := by
        rw [hA, mul_assoc]
        exact mul_le_mul_of_nonneg_left h1 hC.le
      have h3 : A * (n : ℝ) ^ (7 / 8 : ℝ) ≤ (n : ℝ) ^ (1 / 40 : ℝ) * (n : ℝ) ^ (7 / 8 : ℝ) :=
        mul_le_mul_of_nonneg_right hAn (Real.rpow_nonneg hnpos.le _)
      have h4 : (n : ℝ) ^ (1 / 40 : ℝ) * (n : ℝ) ^ (7 / 8 : ℝ) = (n : ℝ) ^ (9 / 10 : ℝ) := by
        rw [← Real.rpow_add hnpos]; norm_num
      linarith
    have hsub : {ω : Config | (passageTime ω x y : ℝ) <
        μ.val (toPlane (y - x)) - (n : ℝ) ^ (9 / 10 : ℝ)} ⊆
        {ω : Config | (passageTime ω x y : ℝ) <
          (meanPassage P (y - x)).toReal - C * (R : ℝ) ^ (7 / 8 : ℝ)} := by
      intro ω hω
      have hω' : (passageTime ω x y : ℝ) < μ.val (toPlane (y - x)) - (n : ℝ) ^ (9 / 10 : ℝ) := hω
      change (passageTime ω x y : ℝ) < (meanPassage P (y - x)).toReal - C * (R : ℝ) ^ (7 / 8 : ℝ)
      linarith
    -- `R^(1/4) ≥ n^(9/80)`
    have h14 : (n : ℝ) ^ (9 / 80 : ℝ) ≤ (R : ℝ) ^ (1 / 4 : ℝ) := by
      have := Real.rpow_le_rpow (Real.rpow_nonneg hnpos.le _) hlarge.le (by norm_num : (0 : ℝ) ≤
        1 / 4)
      rwa [← Real.rpow_mul hnpos.le, show (9 / 20 : ℝ) * (1 / 4) = 9 / 80 by norm_num] at this
    calc P {ω : Config | (passageTime ω x y : ℝ) < μ.val (toPlane (y - x)) - (n : ℝ) ^ (9 / 10 : ℝ)}
        ≤ P {ω : Config | (passageTime ω x y : ℝ) <
            (meanPassage P (y - x)).toReal - C * (R : ℝ) ^ (7 / 8 : ℝ)} := measure_mono hsub
      _ = P {ω : Config | (passageTime ω 0 (y - x) : ℝ) <
            (meanPassage P (y - x)).toReal - C * (R : ℝ) ^ (7 / 8 : ℝ)} :=
          measure_passageTime_lt_translate hPF x y _
      _ ≤ ENNReal.ofReal (C * Real.exp (-(c * (R : ℝ) ^ (1 / 4 : ℝ)))) := htail
      _ ≤ ENNReal.ofReal (C * Real.exp (-(c * (n : ℝ) ^ (9 / 80 : ℝ)))) := by
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hC.le)
          exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left h14 hc.le))

/-- The union bound over the vertex pairs of a box, uniformly in its centre `a`. -/
theorem box_prob_le
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (C₁ : ℝ) (hC₁ : 0 < C₁) :
    ∃ (C c : ℝ) (N₀ : ℕ), 0 < C ∧ 0 < c ∧ ∀ n : ℕ, N₀ ≤ n → ∀ a : Plane,
      P {ω | ∃ x y : ℤ × ℤ,
          (∀ i : Fin 2, |toPlane x i - a i| ≤ C₁ * n) ∧ (∀ i : Fin 2, |toPlane y i - a i| ≤
            C₁ * n) ∧
          (passageTime ω x y : ℝ) < μ.val (toPlane y - toPlane x) - (n : ℝ) ^ (9 / 10 : ℝ)} ≤
        ENNReal.ofReal ((2 * (C₁ * n) + 1) ^ 4 * (C * Real.exp (-(c * (n : ℝ) ^ (9 / 80 : ℝ))))) :=
          by
  obtain ⟨C, c, N₀, hC, hc, hpair⟩ := pair_prob_le P F hPF p hp hMoment hAtom μ hμ C₁ hC₁
  refine ⟨C, c, N₀, hC, hc, fun n hn a => ?_⟩
  have hr : 0 ≤ C₁ * n := mul_nonneg hC₁.le (Nat.cast_nonneg n)
  set B : Finset (ℤ × ℤ) := latticeBox a (C₁ * n) with hB
  set b : ℝ := C * Real.exp (-(c * (n : ℝ) ^ (9 / 80 : ℝ))) with hb
  have hb0 : 0 ≤ b := by positivity
  have hsub : {ω : Config | ∃ x y : ℤ × ℤ,
          (∀ i : Fin 2, |toPlane x i - a i| ≤ C₁ * n) ∧ (∀ i : Fin 2, |toPlane y i - a i| ≤
            C₁ * n) ∧
          (passageTime ω x y : ℝ) < μ.val (toPlane y - toPlane x) - (n : ℝ) ^ (9 / 10 : ℝ)} ⊆
      ⋃ q ∈ B ×ˢ B, {ω : Config | (passageTime ω q.1 q.2 : ℝ) <
          μ.val (toPlane q.2 - toPlane q.1) - (n : ℝ) ^ (9 / 10 : ℝ)} := by
    rintro ω ⟨x, y, hx, hy, hxy⟩
    simp only [Set.mem_iUnion]
    exact ⟨(x, y), Finset.mem_product.2 ⟨mem_latticeBox.2 hx, mem_latticeBox.2 hy⟩, hxy⟩
  have hq : ∀ q ∈ B ×ˢ B, P {ω : Config | (passageTime ω q.1 q.2 : ℝ) <
      μ.val (toPlane q.2 - toPlane q.1) - (n : ℝ) ^ (9 / 10 : ℝ)} ≤ ENNReal.ofReal b := by
    intro q hq
    obtain ⟨hx, hy⟩ := Finset.mem_product.1 hq
    have hx' := mem_latticeBox.1 hx
    have hy' := mem_latticeBox.1 hy
    refine hpair n hn q.1 q.2 ?_
    have hx0 := hx' 0
    have hx1 := hx' 1
    have hy0 := hy' 0
    have hy1 := hy' 1
    simp only [toPlane, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hx0 hx1 hy0 hy1
    have hRcast : (((q.2 - q.1).1.natAbs + (q.2 - q.1).2.natAbs : ℕ) : ℝ) =
        |(q.2.1 : ℝ) - q.1.1| + |(q.2.2 : ℝ) - q.1.2| := by
      simp [Nat.cast_natAbs]
    rw [hRcast]
    have e0 := abs_sub_le_two hx0 hy0
    have e1 := abs_sub_le_two hx1 hy1
    linarith
  have hcard : (((B ×ˢ B).card : ℕ) : ℝ) ≤ (2 * (C₁ * n) + 1) ^ 4 := by
    have h1 := card_latticeBox_le a hr
    rw [Finset.card_product, Nat.cast_mul]
    calc (B.card : ℝ) * B.card ≤ (2 * (C₁ * n) + 1) ^ 2 * (2 * (C₁ * n) + 1) ^ 2 :=
          mul_le_mul h1 h1 (Nat.cast_nonneg _) (by positivity)
      _ = (2 * (C₁ * n) + 1) ^ 4 := by ring
  calc _ ≤ P (⋃ q ∈ B ×ˢ B, {ω : Config | (passageTime ω q.1 q.2 : ℝ) <
          μ.val (toPlane q.2 - toPlane q.1) - (n : ℝ) ^ (9 / 10 : ℝ)}) := measure_mono hsub
    _ ≤ ∑ q ∈ B ×ˢ B, P {ω : Config | (passageTime ω q.1 q.2 : ℝ) <
          μ.val (toPlane q.2 - toPlane q.1) - (n : ℝ) ^ (9 / 10 : ℝ)} := measure_biUnion_finset_le _
              _
    _ ≤ (B ×ˢ B).card • ENNReal.ofReal b := Finset.sum_le_card_nsmul _ _ _ hq
    _ = ENNReal.ofReal (((B ×ˢ B).card : ℝ) * b) := by
        rw [nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal ((2 * (C₁ * n) + 1) ^ 4 * b) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard hb0)

/-- The conclusion of `metric_lowerDeficit_prob`. -/
theorem tendsto_main
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (C₁ : ℝ) (hC₁ : 0 < C₁) (k : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ≥0∞) ^ k *
        ⨆ a : Plane, P {ω | ∃ x y : ℤ × ℤ,
          (∀ i : Fin 2, |toPlane x i - a i| ≤ C₁ * n) ∧ (∀ i : Fin 2, |toPlane y i - a i| ≤
            C₁ * n) ∧
          (passageTime ω x y : ℝ) < μ.val (toPlane y - toPlane x) - (n : ℝ) ^ (9 / 10 : ℝ)})
      atTop (𝓝 0) := by
  obtain ⟨C, c, N₀, hC, hc, hbox⟩ := box_prob_le P F hPF p hp hMoment hAtom μ hμ C₁ hC₁
  -- the real bound `n^k (2 C₁ n + 1)⁴ C exp (-c n^(9/80)) ≤ C (2 C₁ + 1)⁴ n^(k+4) exp (-c
  -- n^(9/80))`
  set G : ℕ → ℝ := fun n => C * (2 * C₁ + 1) ^ 4 *
    ((n : ℝ) ^ (k + 4) * Real.exp (-(c * (n : ℝ) ^ (9 / 80 : ℝ)))) with hG
  have hG0 : Tendsto G atTop (𝓝 0) := by
    have := (tendsto_pow_mul_exp_rpow (k + 4) hc (by norm_num : (0 : ℝ) < 9 / 80)).const_mul
      (C * (2 * C₁ + 1) ^ 4)
    simpa [hG] using this
  have hle : ∀ n : ℕ, max N₀ 1 ≤ n → (n : ℝ≥0∞) ^ k *
      ⨆ a : Plane, P {ω | ∃ x y : ℤ × ℤ,
          (∀ i : Fin 2, |toPlane x i - a i| ≤ C₁ * n) ∧ (∀ i : Fin 2, |toPlane y i - a i| ≤
            C₁ * n) ∧
          (passageTime ω x y : ℝ) < μ.val (toPlane y - toPlane x) - (n : ℝ) ^ (9 / 10 : ℝ)} ≤
      ENNReal.ofReal (G n) := by
    intro n hn
    have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
    have hnN : N₀ ≤ n := (le_max_left _ _).trans hn
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hsup : (⨆ a : Plane, P {ω | ∃ x y : ℤ × ℤ,
          (∀ i : Fin 2, |toPlane x i - a i| ≤ C₁ * n) ∧ (∀ i : Fin 2, |toPlane y i - a i| ≤
            C₁ * n) ∧
          (passageTime ω x y : ℝ) < μ.val (toPlane y - toPlane x) - (n : ℝ) ^ (9 / 10 : ℝ)}) ≤
        ENNReal.ofReal ((2 * (C₁ * n) + 1) ^ 4 * (C * Real.exp (-(c * (n : ℝ) ^ (9 / 80 : ℝ))))) :=
      iSup_le fun a => hbox n hnN a
    calc (n : ℝ≥0∞) ^ k * _ ≤ (n : ℝ≥0∞) ^ k *
          ENNReal.ofReal ((2 * (C₁ * n) + 1) ^ 4 * (C * Real.exp (-(c * (n : ℝ) ^ (9 / 80 : ℝ)))))
            :=
          mul_le_mul_right hsup _
      _ = ENNReal.ofReal ((n : ℝ) ^ k *
          ((2 * (C₁ * n) + 1) ^ 4 * (C * Real.exp (-(c * (n : ℝ) ^ (9 / 80 : ℝ)))))) := by
          rw [ENNReal.ofReal_mul (p := (n : ℝ) ^ k) (by positivity), ENNReal.ofReal_pow hnn,
            ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (G n) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h2 : 2 * (C₁ * n) + 1 ≤ (2 * C₁ + 1) * n := by nlinarith [hC₁]
          have h3 : (2 * (C₁ * n) + 1) ^ 4 ≤ ((2 * C₁ + 1) * n) ^ 4 :=
            pow_le_pow_left₀ (by positivity) h2 4
          have h4 : 0 ≤ (n : ℝ) ^ k * (C * Real.exp (-(c * (n : ℝ) ^ (9 / 80 : ℝ)))) :=
            by positivity
          calc (n : ℝ) ^ k * ((2 * (C₁ * n) + 1) ^ 4 * (C * Real.exp (-(c * (n : ℝ) ^ (9 / 80 :
            ℝ)))))
              ≤ (n : ℝ) ^ k * (((2 * C₁ + 1) * n) ^ 4 *
                  (C * Real.exp (-(c * (n : ℝ) ^ (9 / 80 : ℝ))))) := by
                gcongr
            _ = G n := by rw [hG]; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_ (Eventually.of_forall fun
    n => zero_le)
    ((eventually_ge_atTop (max N₀ 1)).mono hle)
  have := ENNReal.tendsto_ofReal hG0
  simpa using this

end AhlbergHoffman.Strict.Improvement.MetricLowerDeficitProbAux
