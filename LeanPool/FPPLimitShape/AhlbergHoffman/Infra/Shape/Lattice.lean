/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Infra.Shape.Local

/-!
# Borel–Cantelli on the lattice, and dense good times

* `ae_eventually_le_of_lintegral_sq`: if `X` has a finite second moment, then almost surely
  `X(θ_x ω) ≤ |x|_∞ / (m + 1)` for all but finitely many `x ∈ ℤ²`, for every `m`. This is the
  Borel–Cantelli lemma: `∑ₓ P(X > |x|_∞ / (m + 1)) ≤ E (2 (m + 1) X + 1)² < ∞`.
* `eventually_exists_near`: if the averages of a nonnegative sequence converge to `q > 0`, then for
  every large `t` some `k ∈ [(1 - δ) t, t]` has a positive term.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Shape

/-- The sup norm of a lattice point. -/
def supNorm (x : ℤ × ℤ) : ℕ := max x.1.natAbs x.2.natAbs

theorem supNorm_le_norm_toPlane (x : ℤ × ℤ) : (supNorm x : ℝ) ≤ ‖toPlane x‖ := by
  rw [supNorm, Nat.cast_max, Nat.cast_natAbs, Nat.cast_natAbs]
  exact max_le (by exact_mod_cast abs_fst_le_norm_toPlane x)
    (by exact_mod_cast abs_snd_le_norm_toPlane x)

/-- The square box of lattice points with sup norm at most `N`. -/
def box (N : ℕ) : Finset (ℤ × ℤ) := Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N

theorem mem_box {N : ℕ} {x : ℤ × ℤ} (h : supNorm x ≤ N) : x ∈ box N := by
  simp only [box, Finset.mem_product, Finset.mem_Icc, supNorm, max_le_iff] at h ⊢
  omega

theorem card_box (N : ℕ) : (box N).card = (2 * N + 1) ^ 2 := by
  rw [box, Finset.card_product, Int.card_Icc, sq]
  congr 1 <;> omega

/-- There are at most `(2 c + 1)²` lattice points of sup norm below `c`. -/
theorem tsum_supNorm_lt_le (c : ℝ≥0∞) :
    ∑' x : ℤ × ℤ, (if (supNorm x : ℝ≥0∞) < c then (1 : ℝ≥0∞) else 0) ≤ (2 * c + 1) ^ 2 := by
  classical
  rcases eq_or_ne c ∞ with rfl | hc
  · simp
  set N := ⌊c.toNNReal⌋₊ with hN
  have hle : ∀ x : ℤ × ℤ, (supNorm x : ℝ≥0∞) < c → supNorm x ≤ N := by
    intro x hx
    refine Nat.le_floor ?_
    rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hc]
    exact_mod_cast hx.le
  calc ∑' x : ℤ × ℤ, (if (supNorm x : ℝ≥0∞) < c then (1 : ℝ≥0∞) else 0)
      ≤ ∑' x : ℤ × ℤ, (if x ∈ box N then (1 : ℝ≥0∞) else 0) := by
        refine tsum_le_tsum fun x ↦ ?_
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (mem_box (hle x h1)) h2
        · exact zero_le
        · exact le_rfl
    _ = ∑ x ∈ box N, (if x ∈ box N then (1 : ℝ≥0∞) else 0) :=
        tsum_eq_sum fun x hx ↦ by simp [hx]
    _ = (2 * N + 1 : ℝ≥0∞) ^ 2 := by
        rw [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, card_box, nsmul_eq_mul,
          mul_one]
        push_cast
        ring
    _ ≤ (2 * c + 1) ^ 2 := by
        gcongr
        rw [← ENNReal.coe_toNNReal hc]
        exact_mod_cast Nat.floor_le zero_le

variable {P : Measure Config} {F : Measure ℝ≥0}

/-- **Borel–Cantelli on the lattice.** For `X` with a finite second moment, almost surely, for
every `m`, `(m + 1) X(θ_x ω) ≤ |x|_∞` for all but finitely many `x`. -/
theorem ae_eventually_le_of_lintegral_sq [IsProbabilityMeasure P] [IsProbabilityMeasure F]
    (hP : IsIIDWeights P F) {X : Config → ℝ≥0∞} (hX : Measurable X)
    (h2 : ∫⁻ ω, X ω ^ 2 ∂P < ∞) :
    ∀ᵐ ω ∂P, ∀ m : ℕ, ∀ᶠ x in cofinite, ((m : ℝ≥0∞) + 1) * X (shift x ω) ≤ supNorm x := by
  rw [ae_all_iff]
  intro m
  set s : ℤ × ℤ → Set Config := fun x ↦ {ω | (supNorm x : ℝ≥0∞) < ((m : ℝ≥0∞) + 1) * X (shift x ω)}
  have hs : ∀ x, P (s x) = P {ω | (supNorm x : ℝ≥0∞) < ((m : ℝ≥0∞) + 1) * X ω} := fun x ↦
    (measurePreserving_shift hP x).measure_preimage
      (measurableSet_lt measurable_const (hX.const_mul _)).nullMeasurableSet
  have hsum : ∑' x, P (s x) ≠ ∞ := by
    simp_rw [hs]
    have hmeas : ∀ x : ℤ × ℤ,
        MeasurableSet {ω | (supNorm x : ℝ≥0∞) < ((m : ℝ≥0∞) + 1) * X ω} := fun x ↦
      measurableSet_lt measurable_const (hX.const_mul _)
    have hfin : 4 * ((2 * ((m : ℝ≥0∞) + 1)) ^ 2 * ∫⁻ ω, X ω ^ 2 ∂P + 1) ≠ ∞ := by
      refine ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.2 ⟨?_, by norm_num⟩)
      refine ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.mul_ne_top (by norm_num)
        (ENNReal.add_ne_top.2 ⟨by simp, by norm_num⟩))) h2.ne
    refine ne_top_of_le_ne_top hfin ?_
    calc ∑' x, P {ω | (supNorm x : ℝ≥0∞) < ((m : ℝ≥0∞) + 1) * X ω}
        = ∑' x, ∫⁻ ω, {ω | (supNorm x : ℝ≥0∞) < ((m : ℝ≥0∞) + 1) * X ω}.indicator 1 ω ∂P := by
          refine tsum_congr fun x ↦ ?_
          rw [lintegral_indicator_one (hmeas x)]
      _ = ∫⁻ ω, ∑' x, {ω | (supNorm x : ℝ≥0∞) < ((m : ℝ≥0∞) + 1) * X ω}.indicator 1 ω ∂P :=
          (lintegral_tsum fun x ↦ (measurable_const.indicator (hmeas x)).aemeasurable).symm
      _ ≤ ∫⁻ ω, (2 * (((m : ℝ≥0∞) + 1) * X ω) + 1) ^ 2 ∂P := by
          refine lintegral_mono fun ω ↦ ?_
          refine le_trans (le_of_eq ?_) (tsum_supNorm_lt_le (((m : ℝ≥0∞) + 1) * X ω))
          refine tsum_congr fun x ↦ ?_
          simp [Set.indicator]
      _ ≤ ∫⁻ ω, 4 * ((2 * ((m : ℝ≥0∞) + 1)) ^ 2 * X ω ^ 2 + 1) ∂P := by
          refine lintegral_mono fun ω ↦ ?_
          refine (add_sq_le_four_mul _ _).trans_eq ?_
          ring
      _ = 4 * ((2 * ((m : ℝ≥0∞) + 1)) ^ 2 * ∫⁻ ω, X ω ^ 2 ∂P + 1) := by
          rw [lintegral_const_mul _ (((hX.pow_const 2).const_mul _).add_const _),
            lintegral_add_right _ measurable_const, lintegral_const_mul _ (hX.pow_const 2),
            lintegral_const, measure_univ, mul_one]
  have h0 := measure_limsup_cofinite_eq_zero hsum
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with ω hω
  rw [mem_limsup_iff_frequently_mem, Filter.not_frequently] at hω
  filter_upwards [hω] with x hx
  simp only [s, Set.mem_ofPred_eq, not_lt] at hx
  exact hx

/-- **Dense good times.** If the averages of a nonnegative sequence converge to `q > 0`, then for
every large `t` some `k ∈ [(1 - δ) t, t]` has a positive term. -/
theorem eventually_exists_near {f : ℕ → ℝ} (hf0 : ∀ k, 0 ≤ f k) {q : ℝ} (hq : 0 < q)
    (hlim : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f k) atTop (𝓝 q))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∀ᶠ t : ℝ in atTop, ∃ k : ℕ, 0 < f k ∧ (1 - δ) * t ≤ k ∧ (k : ℝ) ≤ t := by
  set ε := q * δ / 4 with hε
  have hεpos : 0 < ε := by positivity
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hlim) ε hεpos
  have hbound : ∀ n ≥ N, 1 ≤ n →
      (q - ε) * n < ∑ k ∈ Finset.range n, f k ∧ ∑ k ∈ Finset.range n, f k < (q + ε) * n := by
    intro n hn hn1
    have h := hN n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
    rw [Real.dist_eq, abs_lt] at h
    obtain ⟨h1, h2⟩ := h
    constructor
    · have := mul_lt_mul_of_pos_right (show q - ε < (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f k by
        linarith) hnpos
      rwa [mul_comm (n : ℝ)⁻¹, mul_assoc, inv_mul_cancel₀ hnpos.ne', mul_one] at this
    · have := mul_lt_mul_of_pos_right (show (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f k < q + ε by
        linarith) hnpos
      rwa [mul_comm (n : ℝ)⁻¹, mul_assoc, inv_mul_cancel₀ hnpos.ne', mul_one] at this
  filter_upwards [eventually_ge_atTop (2 * (N + 1 : ℝ)), eventually_ge_atTop (4 / δ)] with t ht1 ht2
  have htpos : 0 < t := lt_of_lt_of_le (by positivity) ht1
  by_contra hne
  push Not at hne
  set n := ⌊t⌋₊ + 1 with hn
  set m := ⌈(1 - δ) * t⌉₊ with hm
  have hmt : (1 - δ) * t ≤ m := Nat.le_ceil _
  have hmt' : (m : ℝ) < (1 - δ) * t + 1 := Nat.ceil_lt_add_one (by nlinarith)
  have hnt : t < n := by rw [hn]; push_cast; exact Nat.lt_floor_add_one t
  have hmn : m ≤ n := by
    have : (m : ℝ) ≤ n := by
      have : (1 - δ) * t ≤ t := by nlinarith
      have h1 : (m : ℝ) ≤ ⌈t⌉₊ := by exact_mod_cast Nat.ceil_mono this
      have h2 : (⌈t⌉₊ : ℝ) ≤ n := by
        rw [hn]
        exact_mod_cast Nat.ceil_le_floor_add_one t
      linarith
    exact_mod_cast this
  have hzero : ∀ k ∈ Finset.Ico m n, f k = 0 := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    refine le_antisymm ?_ (hf0 k)
    by_contra hpos
    push Not at hpos
    have hk1 : (1 - δ) * t ≤ k := hmt.trans (by exact_mod_cast hk.1)
    have hk2 : (k : ℝ) ≤ t := by
      have : k ≤ ⌊t⌋₊ := by omega
      exact (Nat.cast_le.2 this).trans (Nat.floor_le htpos.le)
    exact absurd hk2 (not_le.2 (hne k hpos hk1))
  have hSeq : ∑ k ∈ Finset.range n, f k = ∑ k ∈ Finset.range m, f k := by
    rw [← Finset.sum_range_add_sum_Ico f hmn, Finset.sum_eq_zero hzero, add_zero]
  have hmN : N ≤ m := by
    have : (N : ℝ) ≤ m := by nlinarith
    exact_mod_cast this
  have hnN : N ≤ n := by
    have : (N : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) ≤ m := by nlinarith
    exact_mod_cast this
  have hn1 : 1 ≤ n := by omega
  have hA := (hbound n hnN hn1).1
  have hB := (hbound m hmN hm1).2
  rw [hSeq] at hA
  have hεq : ε ≤ q / 8 := by rw [hε]; nlinarith
  have key : (q - ε) * t < (q + ε) * ((1 - δ) * t + 1) := by
    calc (q - ε) * t ≤ (q - ε) * n := by
          refine mul_le_mul_of_nonneg_left hnt.le ?_
          linarith
      _ < (q + ε) * m := hA.trans hB
      _ ≤ (q + ε) * ((1 - δ) * t + 1) := by
          refine mul_le_mul_of_nonneg_left hmt'.le ?_
          linarith
  have h4 : 4 ≤ δ * t := by
    rw [div_le_iff₀ hδ] at ht2
    linarith
  nlinarith

end AhlbergHoffman.Shape
