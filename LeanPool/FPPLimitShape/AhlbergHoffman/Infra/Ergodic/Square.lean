/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Infra.Ergodic.TwoSided
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Square averages for two measurable equivalences

Let `T₁, T₂` be measure-preserving measurable equivalences of a probability space, with `T₁`
ergodic, and let `f` be bounded and measurable. Then the square averages
`(2r+1)⁻² ∑_{|i|, |j| ≤ r} f (T₁^i (T₂^j x))` converge almost everywhere to `∫ f`. Neither the
ergodicity of `T₂` nor the commutation of `T₁` and `T₂` is needed.

## Proof

Write `H r y = (2r+1)⁻¹ ∑_{|i| ≤ r} f (T₁^i y) - ∫ f`, so that the square average minus `∫ f` is the
average over `|j| ≤ r` of `H r (T₂^j x)`. By the two-sided ergodic theorem for `T₁`, `H r → 0`
almost everywhere, and `|H r| ≤ 2C`. Put `E R = sup_{r ≥ R} |H r|`, so that `E R ↓ 0` almost
everywhere and `∫ E R → 0`. For `r ≥ R` the square error is at most the two-sided average of
`E R` along `T₂`, which tends to `c R = μ[E R | invariants T₂]`; by Markov's inequality
`inf_R c R = 0` almost everywhere.
-/

public section

namespace AhlbergHoffman

open MeasureTheory Filter Topology Set

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **Square ergodic theorem.** For measure-preserving measurable equivalences `T₁` (ergodic) and
`T₂` of a probability space and a bounded measurable `f`, the square averages
`(2r+1)⁻² ∑_{|i| ≤ r, |j| ≤ r} f (T₁^i (T₂^j x))` converge almost everywhere to `∫ f`. -/
theorem ae_tendsto_squareAverage [IsProbabilityMeasure μ] {T₁ T₂ : α ≃ᵐ α}
    (h₁ : Ergodic T₁ μ) (h₂ : MeasurePreserving T₂ μ μ) {f : α → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    ∀ᵐ x ∂μ, Tendsto (fun r : ℕ ↦ (∑ i ∈ Finset.Icc (-(r : ℤ)) r, ∑ j ∈ Finset.Icc (-(r : ℤ)) r,
      f ((T₁.toEquiv ^ i) ((T₂.toEquiv ^ j) x))) / (2 * r + 1) ^ 2) atTop
      (𝓝 (∫ y, f y ∂μ)) := by
  set L := ∫ y, f y ∂μ with hL
  have hfi : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hC x)
  have hLC : |L| ≤ C := by
    have h := norm_integral_le_of_norm_le_const (μ := μ) (C := C)
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hC x)
    rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h
  /- The row errors `H r`. -/
  obtain ⟨H, hH⟩ : ∃ H : ℕ → α → ℝ, ∀ r y, H r y =
      (∑ i ∈ Finset.Icc (-(r : ℤ)) r, f ((T₁.toEquiv ^ i) y)) / (2 * r + 1) - L :=
    ⟨_, fun _ _ ↦ rfl⟩
  have hHm : ∀ r, Measurable (H r) := fun r ↦ by
    rw [show H r = fun y ↦ (∑ i ∈ Finset.Icc (-(r : ℤ)) r, f ((T₁.toEquiv ^ i) y)) /
      (2 * r + 1) - L from funext (hH r)]
    exact ((Finset.measurable_sum _ fun i _ ↦ hf.comp (measurable_zpow T₁ i)).div_const _).sub
      measurable_const
  have hHb : ∀ r y, |H r y| ≤ 2 * C := fun r y ↦ by
    have hpos : (0 : ℝ) < 2 * r + 1 := by positivity
    have hsum : |∑ i ∈ Finset.Icc (-(r : ℤ)) r, f ((T₁.toEquiv ^ i) y)| ≤ (2 * r + 1) * C := by
      calc |∑ i ∈ Finset.Icc (-(r : ℤ)) r, f ((T₁.toEquiv ^ i) y)|
          ≤ ∑ i ∈ Finset.Icc (-(r : ℤ)) r, |f ((T₁.toEquiv ^ i) y)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ Finset.Icc (-(r : ℤ)) r, C := Finset.sum_le_sum fun i _ ↦ hC _
        _ = (2 * r + 1) * C := by rw [Finset.sum_const, nsmul_eq_mul, card_Icc_neg]
    have havg : |(∑ i ∈ Finset.Icc (-(r : ℤ)) r, f ((T₁.toEquiv ^ i) y)) / (2 * r + 1)| ≤ C := by
      rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
      linarith
    rw [hH]
    calc _ ≤ |(∑ i ∈ Finset.Icc (-(r : ℤ)) r, f ((T₁.toEquiv ^ i) y)) / (2 * r + 1)| + |L| :=
          abs_sub _ _
      _ ≤ 2 * C := by linarith
  have hHlim : ∀ᵐ y ∂μ, Tendsto (fun r ↦ H r y) atTop (𝓝 0) := by
    filter_upwards [ae_tendsto_sum_zpow_div_integral h₁ hfi] with y hy
    have := hy.sub_const L
    rw [sub_self] at this
    exact this.congr fun r ↦ (hH r y).symm
  /- The tail suprema `E R`. -/
  obtain ⟨E, hE⟩ : ∃ E : ℕ → α → ℝ, ∀ R y, E R y = ⨆ r : ℕ, |H (R + r) y| := ⟨_, fun _ _ ↦ rfl⟩
  have hEbdd : ∀ R y, BddAbove (range fun r : ℕ ↦ |H (R + r) y|) := fun R y ↦
    ⟨2 * C, by rintro _ ⟨r, rfl⟩; exact hHb _ _⟩
  have hE_ge : ∀ R r y, R ≤ r → |H r y| ≤ E R y := fun R r y hRr ↦ by
    rw [hE]
    have := le_ciSup (hEbdd R y) (r - R)
    rwa [Nat.add_sub_cancel' hRr] at this
  have hE_nonneg : ∀ R y, 0 ≤ E R y := fun R y ↦ (abs_nonneg _).trans (hE_ge R R y le_rfl)
  have hE_le : ∀ R y, E R y ≤ 2 * C := fun R y ↦ by
    rw [hE]
    exact ciSup_le fun r ↦ hHb _ _
  have hEm : ∀ R, Measurable (E R) := fun R ↦ by
    rw [show E R = fun y ↦ ⨆ r : ℕ, |H (R + r) y| from funext (hE R)]
    exact Measurable.iSup fun r ↦ continuous_abs.measurable.comp (hHm (R + r))
  have hEi : ∀ R, Integrable (E R) μ := fun R ↦ Integrable.of_bound (hEm R).aestronglyMeasurable
    (2 * C) (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hE_nonneg R y)]
      exact hE_le R y)
  have hElim : ∀ᵐ y ∂μ, Tendsto (fun R ↦ E R y) atTop (𝓝 0) := by
    filter_upwards [hHlim] with y hy
    rw [Metric.tendsto_atTop] at hy ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hy (ε / 2) (half_pos hε)
    refine ⟨N, fun R hR ↦ ?_⟩
    have hle : E R y ≤ ε / 2 := by
      rw [hE]
      refine ciSup_le fun r ↦ ?_
      have := hN (R + r) (by omega)
      rw [Real.dist_eq, sub_zero] at this
      exact this.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hE_nonneg R y)]
    linarith
  have hEint : Tendsto (fun R ↦ ∫ y, E R y ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := μ) (F := E) (f := fun _ ↦ 0)
      (fun _ ↦ 2 * C) (fun R ↦ (hEm R).aestronglyMeasurable) (integrable_const _)
      (fun R ↦ ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hE_nonneg R y)]
        exact hE_le R y) hElim
    rwa [integral_zero] at h
  /- The averages of `E R` along `T₂`. -/
  have hclim : ∀ R, ∀ᵐ x ∂μ, Tendsto (fun r : ℕ ↦
      (∑ j ∈ Finset.Icc (-(r : ℤ)) r, E R ((T₂.toEquiv ^ j) x)) / (2 * r + 1)) atTop
      (𝓝 (μ[E R | MeasurableSpace.invariants T₂] x)) := fun R ↦
    ae_tendsto_sum_zpow_div_condExp h₂ (hEi R)
  have hsmall : ∀ k : ℕ, ∀ᵐ x ∂μ, ∃ R, μ[E R | MeasurableSpace.invariants T₂] x < 1 / (k + 1) := by
    intro k
    have hε : (0 : ℝ) < 1 / (k + 1) := by positivity
    have hle : ∀ R, μ {x | ∀ R', 1 / (k + 1) ≤ μ[E R' | MeasurableSpace.invariants T₂] x} ≤
        ENNReal.ofReal ((∫ y, E R y ∂μ) / (1 / (k + 1))) := by
      intro R
      have hcm := measurable_condExp_invariants (μ := μ) (T := T₂) (E R)
      have hnn : 0 ≤ᵐ[μ] μ[E R | MeasurableSpace.invariants T₂] :=
        condExp_nonneg (ae_of_all _ fun y ↦ hE_nonneg R y)
      have hmk := mul_meas_ge_le_integral_of_nonneg hnn integrable_condExp (1 / (k + 1))
      rw [integral_condExp (MeasurableSpace.invariants_le _)] at hmk
      calc μ {x | ∀ R', 1 / (k + 1) ≤ μ[E R' | MeasurableSpace.invariants T₂] x}
          ≤ μ {x | 1 / (k + 1) ≤ μ[E R | MeasurableSpace.invariants T₂] x} :=
            measure_mono fun x hx ↦ hx R
        _ = ENNReal.ofReal (μ.real {x | 1 / (k + 1) ≤ μ[E R | MeasurableSpace.invariants T₂] x}) :=
            (ofReal_measureReal (measure_ne_top μ _)).symm
        _ ≤ _ := ENNReal.ofReal_le_ofReal ((le_div_iff₀ hε).2 (by linarith))
    have hlim : Tendsto (fun R ↦ ENNReal.ofReal ((∫ y, E R y ∂μ) / (1 / (k + 1)))) atTop
        (𝓝 0) := by
      have h := ENNReal.tendsto_ofReal (hEint.div_const (1 / ((k : ℝ) + 1)))
      rwa [zero_div, ENNReal.ofReal_zero] at h
    have h0 := nonpos_iff_eq_zero.1 (ge_of_tendsto' hlim hle)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx
    simp only [not_forall, not_le] at hx
    exact hx
  /- Conclusion. -/
  filter_upwards [ae_all_iff.2 hclim, ae_all_iff.2 hsmall] with x hcx hsx
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hδ)
  obtain ⟨R, hR⟩ := hsx k
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 (hcx R)).2 (δ / 2) (hR.trans hk))
  refine ⟨max N R, fun r hr ↦ ?_⟩
  have hpos : (0 : ℝ) < 2 * r + 1 := by positivity
  have hid : (∑ i ∈ Finset.Icc (-(r : ℤ)) r, ∑ j ∈ Finset.Icc (-(r : ℤ)) r,
      f ((T₁.toEquiv ^ i) ((T₂.toEquiv ^ j) x))) / (2 * r + 1) ^ 2 - L =
      (∑ j ∈ Finset.Icc (-(r : ℤ)) r, H r ((T₂.toEquiv ^ j) x)) / (2 * r + 1) := by
    simp only [hH]
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul, card_Icc_neg,
      Finset.sum_comm]
    field_simp
  have hbound : |∑ j ∈ Finset.Icc (-(r : ℤ)) r, H r ((T₂.toEquiv ^ j) x)| ≤
      ∑ j ∈ Finset.Icc (-(r : ℤ)) r, E R ((T₂.toEquiv ^ j) x) :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ ↦ hE_ge R r _ (le_of_max_le_right hr))
  have hev := hN r (le_of_max_le_left hr)
  rw [Real.dist_eq, hid, abs_div, abs_of_pos hpos]
  calc _ ≤ (∑ j ∈ Finset.Icc (-(r : ℤ)) r, E R ((T₂.toEquiv ^ j) x)) / (2 * r + 1) :=
        div_le_div_of_nonneg_right hbound hpos.le
    _ < δ / 2 := hev
    _ < δ := half_lt_self hδ

/-- **Square ergodic theorem for sets.** The fraction of the points `T₁^i (T₂^j x)`,
`|i|, |j| ≤ r`, lying in a measurable set `E` tends almost everywhere to `μ E`. -/
theorem ae_tendsto_squareAverage_indicator [IsProbabilityMeasure μ] {T₁ T₂ : α ≃ᵐ α}
    (h₁ : Ergodic T₁ μ) (h₂ : MeasurePreserving T₂ μ μ) {E : Set α} (hE : MeasurableSet E) :
    ∀ᵐ x ∂μ, Tendsto (fun r : ℕ ↦ (∑ i ∈ Finset.Icc (-(r : ℤ)) r, ∑ j ∈ Finset.Icc (-(r : ℤ)) r,
      E.indicator (1 : α → ℝ) ((T₁.toEquiv ^ i) ((T₂.toEquiv ^ j) x))) / (2 * r + 1) ^ 2) atTop
      (𝓝 (μ.real E)) := by
  have hm : Measurable (E.indicator (1 : α → ℝ)) := measurable_one.indicator hE
  have hb : ∀ x, |E.indicator (1 : α → ℝ) x| ≤ 1 := fun x ↦ by
    by_cases hx : x ∈ E <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx]
  have h := ae_tendsto_squareAverage h₁ h₂ hm hb
  rwa [integral_indicator_one hE] at h

end AhlbergHoffman
