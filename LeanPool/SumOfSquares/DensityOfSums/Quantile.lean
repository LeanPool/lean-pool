/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import Mathlib.Probability.CDF
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Quantile coupling and discretization of the uniform distribution

Let `unif` be the uniform distribution on `(0, 1)` and `ρ` a probability measure on `ℝ` with
distribution function `F`.

* `ProbabilityTheory.DensityOfSums.quantile_le_iff`: `Q u ≤ x ↔ u ≤ F x` for `0 < u < 1`.
* `ProbabilityTheory.DensityOfSums.map_quantile`: the quantile function
  `Q(u) = inf {x | u ≤ F x}` pushes `unif` forward to `ρ`.
* `ProbabilityTheory.DensityOfSums.mul_sub_le_quantile_sub`: if `κ ρ ≤ volume`, then
  `κ (v - u) ≤ Q v - Q u` for `0 < u ≤ v < 1`.
* `ProbabilityTheory.DensityOfSums.map_unifNat_prod_unif`: if `J` is uniform on
  `{0, …, M - 1}` and `V` is uniform on `(0, 1)`, independent, then `(J + V) / M` is uniform on
  `(0, 1)`.

## Proof sketch

For `0 < u < 1` the set `{x | u ≤ F x}` is nonempty and bounded below, and closed by right
continuity, so `Q u ≤ x ↔ u ≤ F x`; hence `unif {Q ≤ x} = F x`. For `x < Q u ≤ Q v` we have
`F x < u` and `v ≤ F (Q v)`, so `κ (v - u) ≤ κ ρ (x, Q v] ≤ Q v - x`. For the discretization,
`P((J + V)/M ≤ x) = M⁻¹ ∑_{j < M} clamp(M x - j) = clamp x` with `clamp y = max 0 (min y 1)`.
-/

@[expose] public section

open MeasureTheory Set

namespace ProbabilityTheory.DensityOfSums

/-- The uniform distribution on `(0, 1)`. -/
noncomputable abbrev unif : Measure ℝ := volume.restrict (Ioo 0 1)

/-- `unif` is a probability measure. -/
instance : IsProbabilityMeasure unif := ⟨by simp⟩

/-- The quantile function of a measure `ρ` on `ℝ`: `inf {x | u ≤ F x}` for the distribution
function `F` of `ρ` and `u ∈ (0, 1)`, and `0` otherwise. -/
noncomputable def quantile (ρ : Measure ℝ) (u : ℝ) : ℝ :=
  if u ∈ Ioo 0 1 then sInf {x | u ≤ cdf ρ x} else 0

section Quantile

variable {ρ : Measure ℝ}

private lemma exists_le_cdf {u : ℝ} (hu : u < 1) : ∃ x, u ≤ cdf ρ x :=
  ((tendsto_cdf_atTop ρ).eventually (eventually_gt_nhds hu)).exists.imp fun _ h ↦ h.le

private lemma bddBelow_le_cdf {u : ℝ} (hu : 0 < u) : BddBelow {x | u ≤ cdf ρ x} := by
  obtain ⟨x₀, hx₀⟩ :=
    Filter.eventually_atBot.1 ((tendsto_cdf_atBot ρ).eventually (eventually_lt_nhds hu))
  refine ⟨x₀, fun x hx ↦ ?_⟩
  by_contra h
  exact (not_lt.2 (show u ≤ cdf ρ x from hx)) (hx₀ x (not_le.1 h).le)

private lemma le_cdf_sInf {u : ℝ} (hu : u ∈ Ioo 0 1) : u ≤ cdf ρ (sInf {x | u ≤ cdf ρ x}) := by
  set q := sInf {x | u ≤ cdf ρ x}
  have h : ∀ y, q < y → u ≤ cdf ρ y := fun y hy ↦ by
    obtain ⟨x₀, hx₀⟩ := exists_le_cdf (ρ := ρ) hu.2
    obtain ⟨x, hx, hxy⟩ := exists_lt_of_csInf_lt ⟨x₀, hx₀⟩ hy
    exact (show u ≤ cdf ρ x from hx).trans ((cdf ρ).mono hxy.le)
  have hc : ContinuousWithinAt (cdf ρ) (Ioi q) q :=
    ((cdf ρ).right_continuous q).mono Ioi_subset_Ici_self
  exact ge_of_tendsto hc (eventually_nhdsWithin_of_forall fun y hy ↦ h y hy)

/-- The quantile function is the lower inverse of the distribution function on `(0, 1)`. -/
theorem quantile_le_iff {u : ℝ} (hu : u ∈ Ioo 0 1) {x : ℝ} :
    quantile ρ u ≤ x ↔ u ≤ cdf ρ x := by
  simp only [quantile, hu, ↓reduceIte]
  exact ⟨fun h ↦ (le_cdf_sInf hu).trans ((cdf ρ).mono h),
    fun h ↦ csInf_le (bddBelow_le_cdf hu.1) h⟩

end Quantile

/-- The quantile function is measurable. -/
theorem measurable_quantile (ρ : Measure ℝ) :
    Measurable (quantile ρ) := by
  refine measurable_of_Iic fun x ↦ ?_
  have : quantile ρ ⁻¹' Iic x = (Ioo 0 1 ∩ Iic (cdf ρ x)) ∪ ({_u | 0 ≤ x} ∩ (Ioo 0 1)ᶜ) := by
    ext u
    by_cases hu : u ∈ Ioo 0 1
    · simp only [mem_preimage, mem_Iic, quantile_le_iff hu, mem_union, mem_inter_iff, hu,
        true_and, mem_compl_iff, not_true_eq_false, and_false, or_false]
    · simp [quantile, hu]
  rw [this]
  exact (measurableSet_Ioo.inter measurableSet_Iic).union
    ((MeasurableSet.const _).inter measurableSet_Ioo.compl)

private lemma volume_Ioo_inter_Iic (y : ℝ) :
    volume (Ioo (0 : ℝ) 1 ∩ Iic y) = ENNReal.ofReal (max 0 (min y 1)) := by
  rcases le_or_gt y 0 with hy | hy
  · rw [show Ioo (0 : ℝ) 1 ∩ Iic y = ∅ from
      eq_empty_of_forall_notMem fun u ⟨⟨h0, _⟩, h1⟩ ↦ by
        have : u ≤ y := h1
        linarith]
    simp [max_eq_left (min_le_of_left_le hy)]
  rcases lt_or_ge y 1 with hy1 | hy1
  · rw [show Ioo (0 : ℝ) 1 ∩ Iic y = Ioc 0 y from by
      ext u; simp only [mem_inter_iff, mem_Ioo, mem_Iic, mem_Ioc]
      constructor
      · exact fun h ↦ ⟨h.1.1, h.2⟩
      · exact fun h ↦ ⟨⟨h.1, by linarith [h.2]⟩, h.2⟩]
    rw [Real.volume_Ioc, min_eq_left hy1.le, max_eq_right hy.le, sub_zero]
  · rw [inter_eq_left.2 fun u hu ↦ (show u ≤ y by linarith [hu.2]), Real.volume_Ioo,
      min_eq_right hy1, max_eq_right zero_le_one, sub_zero]

/-- The quantile function pushes the uniform distribution on `(0, 1)` forward to `ρ`. -/
theorem map_quantile (ρ : Measure ℝ) [IsProbabilityMeasure ρ] : unif.map (quantile ρ) = ρ := by
  refine Measure.ext_of_Iic _ _ fun x ↦ ?_
  rw [Measure.map_apply (measurable_quantile ρ) measurableSet_Iic,
    Measure.restrict_apply' measurableSet_Ioo, ← ofReal_cdf ρ x]
  have : quantile ρ ⁻¹' Iic x ∩ Ioo 0 1 = Ioo 0 1 ∩ Iic (cdf ρ x) := by
    ext u
    by_cases hu : u ∈ Ioo 0 1
    · simp [hu, quantile_le_iff hu]
    · simp [hu]
  rw [this, volume_Ioo_inter_Iic, min_eq_left (cdf_le_one ρ x), max_eq_right (cdf_nonneg ρ x)]

/-- If `κ ρ ≤ volume` (densities at most `1 / κ`), the quantile function grows at rate at least
`κ`. -/
theorem mul_sub_le_quantile_sub {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {κ : ℝ}
    (hρ : ENNReal.ofReal κ • ρ ≤ volume) {u v : ℝ} (hu : u ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1)
    (huv : u ≤ v) : κ * (v - u) ≤ quantile ρ v - quantile ρ u := by
  have hv' : v ≤ cdf ρ (quantile ρ v) := (quantile_le_iff hv).1 le_rfl
  have hmono : quantile ρ u ≤ quantile ρ v := (quantile_le_iff hu).2 (huv.trans hv')
  rcases le_or_gt κ 0 with hκ | hκ
  · nlinarith
  have key : ∀ x < quantile ρ u, κ * (v - u) ≤ quantile ρ v - x := by
    intro x hx
    have hxu : cdf ρ x < u := lt_of_not_ge fun h ↦ hx.not_ge ((quantile_le_iff hu).2 h)
    have hxv : x ≤ quantile ρ v := (hx.trans_le hmono).le
    have hI := (cdf ρ).measure_Ioc x (quantile ρ v)
    rw [measure_cdf] at hI
    have h := Measure.le_iff'.1 hρ (Ioc x (quantile ρ v))
    rw [smul_apply, smul_eq_mul, hI, Real.volume_Ioc, ← ENNReal.ofReal_mul hκ.le,
      ENNReal.ofReal_le_ofReal_iff (by linarith)] at h
    have := mul_le_mul_of_nonneg_left
      (show v - u ≤ cdf ρ (quantile ρ v) - cdf ρ x by linarith) hκ.le
    linarith
  by_contra h
  have := key (quantile ρ u - (κ * (v - u) - (quantile ρ v - quantile ρ u)) / 2) (by linarith)
  linarith

/-- The uniform distribution on `{0, …, M - 1}`. -/
noncomputable def unifNat (M : ℕ) : Measure ℕ :=
  (M : ENNReal)⁻¹ • ∑ j ∈ Finset.range M, Measure.dirac j

private lemma unifNat_univ (M : ℕ) : unifNat M univ = (M : ENNReal)⁻¹ * M := by
  simp [unifNat]

/-- `unifNat M` is a finite measure (zero for `M = 0`). -/
instance (M : ℕ) : IsFiniteMeasure (unifNat M) := by
  refine ⟨?_⟩
  rw [unifNat_univ]
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (by exact_mod_cast hM)) (by simp)

/-- `unifNat M` is a probability measure for `M ≥ 1`. -/
theorem isProbabilityMeasure_unifNat {M : ℕ} (hM : 0 < M) : IsProbabilityMeasure (unifNat M) := by
  refine ⟨?_⟩
  rw [unifNat_univ, ENNReal.inv_mul_cancel (by exact_mod_cast hM.ne') (by simp)]

/-- `unifNat M` gives mass `1 / M` to each `j < M`. -/
theorem unifNat_singleton (M j : ℕ) :
    unifNat M {j} = if j < M then (M : ENNReal)⁻¹ else 0 := by
  simp [unifNat, Measure.dirac_apply', Set.indicator_apply]

private lemma sum_clamp (y : ℝ) (M : ℕ) :
    ∑ j ∈ Finset.range M, max 0 (min (y - j) 1) = max 0 (min y M) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    simp only [min_def, max_def]
    split_ifs <;> linarith

/-- If `J` is uniform on `{0, …, M - 1}` and `V` uniform on `(0, 1)`, independent, then
`(J + V) / M` is uniform on `(0, 1)`. -/
theorem map_unifNat_prod_unif {M : ℕ} (hM : 0 < M) :
    ((unifNat M).prod unif).map (fun p : ℕ × ℝ ↦ (p.1 + p.2) / M) = unif := by
  have hφ : Measurable (fun p : ℕ × ℝ ↦ ((p.1 : ℝ) + p.2) / M) := by fun_prop
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  refine Measure.ext_of_Iic _ _ fun x ↦ ?_
  rw [Measure.map_apply hφ measurableSet_Iic, Measure.prod_apply (hφ measurableSet_Iic)]
  simp only [unifNat, lintegral_smul_measure, lintegral_finsetSum_measure, lintegral_dirac,
    smul_eq_mul]
  have hj : ∀ j : ℕ, unif (Prod.mk j ⁻¹' ((fun p : ℕ × ℝ ↦ ((p.1 : ℝ) + p.2) / M) ⁻¹' Iic x)) =
      ENNReal.ofReal (max 0 (min (M * x - j) 1)) := by
    intro j
    have : Prod.mk j ⁻¹' ((fun p : ℕ × ℝ ↦ ((p.1 : ℝ) + p.2) / M) ⁻¹' Iic x) =
        Iic (M * x - j) := by
      ext v
      simp only [mem_preimage, mem_Iic, div_le_iff₀ hM']
      constructor <;> intro h <;> linarith
    rw [this, Measure.restrict_apply' measurableSet_Ioo, inter_comm, volume_Ioo_inter_Iic]
  rw [Finset.sum_congr rfl fun j _ ↦ hj j,
    ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ le_max_left _ _), sum_clamp,
    Measure.restrict_apply' measurableSet_Ioo, inter_comm, volume_Ioo_inter_Iic,
    show min ((M : ℝ) * x) M = M * min x 1 by rw [mul_min_of_nonneg _ _ hM'.le, mul_one],
    show max 0 ((M : ℝ) * min x 1) = M * max 0 (min x 1) by
      rw [mul_max_of_nonneg _ _ hM'.le, mul_zero],
    ENNReal.ofReal_mul hM'.le, ENNReal.ofReal_natCast, ← mul_assoc,
    ENNReal.inv_mul_cancel (by exact_mod_cast hM.ne') (by simp), one_mul]

end ProbabilityTheory.DensityOfSums
