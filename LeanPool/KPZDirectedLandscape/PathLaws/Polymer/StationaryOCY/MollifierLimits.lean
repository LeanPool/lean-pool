/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.MollifierLimitsAux

/-! # Mollifier limits -/

@[expose] public section

/-!
# Compact-uniform mollifier limits

R: `int_uc`, `conv_Z`, `Z_low`, `Q_uc`, `TV_unif`, `poly_unif`.
These all-level results use the common polynomial envelope and retain the
printed partition normalization. No annealed partition moments are required.
-/

open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal Topology

namespace PathLaws.StationaryOCY

/-- Compact-uniform convergence of environments under one polynomial envelope
implies compact-uniform convergence of partitions; R, `conv_Z`, `Z_unif`. -/
theorem compact_uniform_Z_convergence {β : PositiveReal} {n : ℕ}
    (M : ℕ → Model β n) (M₀ : Model β n)
    (hconv : Tendsto (fun r => (M r).val) atTop (𝓝 M₀.val))
    (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ r i t, |(M r).val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ)))
    (hb₀ : ∀ i t, |M₀.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ)))
    (K : Compacts ℝ) (k : Fin (n + 1)) :
    Tendsto (fun r => ZOn (M r) A hA (hb r) K k) atTop (𝓝 (ZOn M₀ A hA hb₀ K k)) := by
  have hi r := (ZOn_integral (M r) A hA (hb r) K k).1
  have hi₀ := (ZOn_integral M₀ A hA hb₀ K k).1
  have ht := (compact_uniform_weight_convergence β _ M₀.val hconv A hA hb hb₀ K k β.val
    β.property.le).2
  have hN : 0 ≤ normalization β (n - k.val) := inv_nonneg.mpr (pow_nonneg β.property.le _)
  -- The partition error is bounded by the compact-uniform L1 weight error.
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) (fun r => ?_)
    (by simpa only [mul_zero] using ht.const_mul (normalization β (n - k.val)))
  rw [(ZOn_integral (M r) A hA (hb r) K k).2,
    (ZOn_integral M₀ A hA hb₀ K k).2, ← smul_sub, ← integral_sub (hi r) hi₀, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg hN]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hN

/-- Compact-uniform partition convergence passes through reciprocal and log
on their positive domain; R, `Z_low`, `LPcvg_eps`. -/
theorem compact_uniform_invZ_F_convergence {β : PositiveReal} {n : ℕ}
    (M : ℕ → Model β n) (M₀ : Model β n)
    (hconv : Tendsto (fun r => (M r).val) atTop (𝓝 M₀.val))
    (A : ℝ) (hA : 1 ≤ A)
    (hb : ∀ r i t, |(M r).val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ)))
    (hb₀ : ∀ i t, |M₀.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ)))
    (K : Compacts ℝ) (k : Fin (n + 1)) :
    Tendsto (fun r => invZOn (M r) A (zero_le_one.trans hA) (hb r) K k) atTop
      (𝓝 (invZOn M₀ A (zero_le_one.trans hA) hb₀ K k)) ∧
    Tendsto (fun r => FOn (M r) A (zero_le_one.trans hA) (hb r) K k) atTop
      (𝓝 (FOn M₀ A (zero_le_one.trans hA) hb₀ K k)) := by
  let hAn := zero_le_one.trans hA
  have ht := (tendsto_iff_norm_sub_tendsto_zero.mp
    (compact_uniform_Z_convergence M M₀ hconv A hAn hb hb₀ K k))
  obtain ⟨R, hR, hKR⟩ := K.isCompact.isBounded.subset_closedBall_lt 0 (0 : ℝ)
  obtain ⟨c, hc, hlow⟩ := uniform_Z_lower_bound β k A R hA hR.le
  have hx (x : K) : |x.val| ≤ R := by
    simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hKR x.property
  have hl r x := hlow (M r) (hb r) x.val (hx x)
  have hl₀ x := hlow M₀ hb₀ x.val (hx x)
  have hβ : 0 < β.val := β.property
  constructor
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) (fun r => ?_)
      (by simpa only [mul_zero] using ht.const_mul (c⁻¹ * c⁻¹))
    apply (ContinuousMap.norm_le _ (by positivity)).2
    intro x
    have hz : 0 < Z (M r) x.val k := (M r).property x.val k |>.2
    have hz₀ : 0 < Z M₀ x.val k := (M₀.property x.val k).2
    change |(Z (M r) x.val k)⁻¹ - (Z M₀ x.val k)⁻¹| ≤ _
    rw [inv_sub_inv' hz.ne' hz₀.ne', abs_mul, abs_mul,
      abs_of_pos (inv_pos.mpr hz), abs_of_pos (inv_pos.mpr hz₀), abs_sub_comm]
    have he := (ContinuousMap.norm_coe_le_norm
      (ZOn (M r) A hAn (hb r) K k - ZOn M₀ A hAn hb₀ K k) x)
    change |Z (M r) x.val k - Z M₀ x.val k| ≤ _ at he
    calc
      _ ≤ c⁻¹ * ‖ZOn (M r) A hAn (hb r) K k - ZOn M₀ A hAn hb₀ K k‖ * c⁻¹ :=
        mul_le_mul (mul_le_mul (inv_anti₀ hc (hl r x)) he (abs_nonneg _) (by positivity))
          (inv_anti₀ hc (hl₀ x)) (by positivity) (by positivity)
      _ = _ := by ring
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) (fun r => ?_)
      (by simpa only [mul_zero] using ht.const_mul (β.val⁻¹ * c⁻¹))
    apply (ContinuousMap.norm_le _ (by positivity)).2
    intro x
    change |β.val⁻¹ * Real.log (Z (M r) x.val k) - β.val⁻¹ * Real.log (Z M₀ x.val k)| ≤ _
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr β.property)]
    have hh := abs_log_sub_le hc (hl r x) (hl₀ x)
    have he := ContinuousMap.norm_coe_le_norm
      (ZOn (M r) A hAn (hb r) K k - ZOn M₀ A hAn hb₀ K k) x
    change |Z (M r) x.val k - Z M₀ x.val k| ≤ _ at he
    calc
      _ ≤ β.val⁻¹ * (c⁻¹ * ‖ZOn (M r) A hAn (hb r) K k - ZOn M₀ A hAn hb₀ K k‖) :=
        mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left he (by positivity))) (by
          positivity)
      _ = _ := by ring

/-- The quenched reference densities converge in compact-uniform L1;
R, `Q_uc`, `TV_unif`. The norm is stronger than the supremum of L1 distances. -/
theorem compact_uniform_density_convergence {β : PositiveReal} {n : ℕ}
    (M : ℕ → Model β n) (M₀ : Model β n)
    (hconv : Tendsto (fun r => (M r).val) atTop (𝓝 M₀.val))
    (A : ℝ) (hA : 1 ≤ A)
    (hb : ∀ r i t, |(M r).val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ)))
    (hb₀ : ∀ i t, |M₀.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ)))
    (K : Compacts ℝ) (k : Fin (n + 1)) :
    (∀ r, Integrable (fun γ => ‖densityOn (M r) A (zero_le_one.trans hA) (hb r) K k γ -
      densityOn M₀ A (zero_le_one.trans hA) hb₀ K k γ‖) (reference β (n - k.val))) ∧
    Tendsto (fun r => ∫ γ, ‖densityOn (M r) A (zero_le_one.trans hA) (hb r) K k γ -
      densityOn M₀ A (zero_le_one.trans hA) hb₀ K k γ‖ ∂reference β (n - k.val)) atTop (𝓝 0) := by
  let hAn := zero_le_one.trans hA
  let u r := invZOn (M r) A hAn (hb r) K k
  let u₀ := invZOn M₀ A hAn hb₀ K k
  let w r := expHOn K β.val (M r).val k
  let w₀ := expHOn K β.val M₀.val k
  let N := normalization β (n - k.val)
  let μ := reference β (n - k.val)
  have hN : 0 ≤ N := inv_nonneg.mpr (pow_nonneg β.property.le _)
  have hu : Tendsto u atTop (𝓝 u₀) :=
    (compact_uniform_invZ_F_convergence M M₀ hconv A hA hb hb₀ K k).1
  have hw := compact_uniform_weight_convergence β _ M₀.val hconv A hAn hb hb₀ K k β.val
    β.property.le
  have hi₀ := integrable_expHOn β M₀.val A hAn hb₀ K k β.val β.property.le
  have hid r := ((integrable_densityOn (M r) A hAn (hb r) K k).sub
    (integrable_densityOn M₀ A hAn hb₀ K k)).norm
  have ht : Tendsto (fun r => N * ((∫ γ, ‖w r γ - w₀ γ‖ ∂μ) * ‖u r‖ +
      (∫ γ, ‖w₀ γ‖ ∂μ) * ‖u r - u₀‖)) atTop (𝓝 0) := by
    have hh := (hw.2.mul hu.norm).add
      ((tendsto_iff_norm_sub_tendsto_zero.mp hu).const_mul (∫ γ, ‖w₀ γ‖ ∂μ))
    simpa only [zero_mul, mul_zero, zero_add] using hh.const_mul N
  refine ⟨hid, squeeze_zero (fun r => integral_nonneg fun _ => norm_nonneg _) (fun r => ?_) ht⟩
  -- Split the density error into a weight error and a normalization error.
  calc
    _ ≤ ∫ γ, N * (‖w r γ - w₀ γ‖ * ‖u r‖ + ‖w₀ γ‖ * ‖u r - u₀‖) ∂μ := by
      apply integral_mono (hid r) (((hw.1 r).mul_const ‖u r‖).add (hi₀.norm.mul_const ‖u r - u₀‖)
        |>.const_mul N)
      intro γ
      change ‖N • (w r γ * u r) - N • (w₀ γ * u₀)‖ ≤ _
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hN]
      apply mul_le_mul_of_nonneg_left _ hN
      calc
        _ = ‖(w r γ - w₀ γ) * u r + w₀ γ * (u r - u₀)‖ := by congr 1; noncomm_ring
        _ ≤ ‖(w r γ - w₀ γ) * u r‖ + ‖w₀ γ * (u r - u₀)‖ := norm_add_le _ _
        _ ≤ _ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = _ := by
      rw [integral_const_mul, integral_add ((hw.1 r).mul_const _) (hi₀.norm.mul_const _),
        integral_mul_const, integral_mul_const]

/-- Integrating a bounded test against the quenched law is integrating it
against its reference density; Z, `eq:Q`, R, `Q_uc`. -/
theorem bounded_test_integral_Q {β : PositiveReal} {n : ℕ} (M : Model β n)
    (x : ℝ) (k : Fin (n + 1)) (g : JumpTimes (n - k.val) → ℝ)
    (hg : Measurable g) (C : ℝ) (hC : ∀ γ, |g γ| ≤ C) :
    Integrable g (Q M x k) ∧
      Integrable (fun γ => g γ * (normalization β (n - k.val) * weight β M.val x k γ / Z M x k))
        (reference β (n - k.val)) ∧
      (∫ γ, g γ ∂Q M x k) = ∫ γ,
        g γ * (normalization β (n - k.val) * weight β M.val x k γ / Z M x k)
          ∂reference β (n - k.val) := by
  have : IsProbabilityMeasure (Q M x k) := (Q_probability M x k).2
  have hi : Integrable g (Q M x k) :=
    (integrable_const C).mono' hg.aestronglyMeasurable (Eventually.of_forall hC)
  have hd := (Q_is_probability_density M x k).2.1.bdd_mul hg.aestronglyMeasurable
    (Eventually.of_forall hC)
  refine ⟨hi, hd, ?_⟩
  rw [(integral_Q M x k g hi).2]
  have he γ : g γ * (normalization β (n - k.val) * weight β M.val x k γ / Z M x k) =
      normalization β (n - k.val) * (weight β M.val x k γ * g γ) / Z M x k := by ring
  simp_rw [he, integral_div, integral_const_mul]

/-- A bounded quenched observable is controlled by the reference-density
L1 distance; R, `Q_uc`. -/
theorem bounded_test_Q_difference_le {β : PositiveReal} {n : ℕ} (M N : Model β n)
    (x : ℝ) (k : Fin (n + 1)) (g : JumpTimes (n - k.val) → ℝ)
    (hg : Measurable g) (C : ℝ) (hC : ∀ γ, |g γ| ≤ C) :
    Integrable g (Q M x k) ∧ Integrable g (Q N x k) ∧
      Integrable (fun γ => |normalization β (n - k.val) * weight β M.val x k γ / Z M x k -
        normalization β (n - k.val) * weight β N.val x k γ / Z N x k|) (reference β (n - k.val)) ∧
      |(∫ γ, g γ ∂Q M x k) - ∫ γ, g γ ∂Q N x k| ≤ C * ∫ γ,
        |normalization β (n - k.val) * weight β M.val x k γ / Z M x k -
          normalization β (n - k.val) * weight β N.val x k γ / Z N x k|
        ∂reference β (n - k.val) := by
  have hi := bounded_test_integral_Q M x k g hg C hC
  have hj := bounded_test_integral_Q N x k g hg C hC
  refine ⟨hi.1, hj.1, ((Q_probability M x k).1.sub (Q_probability N x k).1).abs, ?_⟩
  rw [hi.2.2, hj.2.2]
  exact (bounded_density_test_difference _ _ _ _ (Q_is_probability_density M x k)
    (Q_is_probability_density N x k) hg C hC).2.2.2

/-- Every bounded measurable family of quenched tests converges uniformly
over compact starts, with a common vanishing error bound; R, `Q_uc`.
No continuity of the test in the starting point is needed. -/
theorem compact_uniform_Q_bounded_test_convergence {β : PositiveReal} {n : ℕ}
    (M : ℕ → Model β n) (M₀ : Model β n)
    (hconv : Tendsto (fun r => (M r).val) atTop (𝓝 M₀.val))
    (A : ℝ) (hA : 1 ≤ A)
    (hb : ∀ r i t, |(M r).val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ)))
    (hb₀ : ∀ i t, |M₀.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ)))
    (K : Compacts ℝ) (k : Fin (n + 1)) (g : ℝ → JumpTimes (n - k.val) → ℝ)
    (hg : ∀ x ∈ K, Measurable (g x)) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ x ∈ K, ∀ γ, |g x γ| ≤ C) :
    (∀ r x, x ∈ K → Integrable (g x) (Q (M r) x k) ∧ Integrable (g x) (Q M₀ x k)) ∧
      ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ r x, x ∈ K →
        |(∫ γ, g x γ ∂Q (M r) x k) - ∫ γ, g x γ ∂Q M₀ x k| ≤ e r := by
  let hAn := zero_le_one.trans hA
  let d r γ := densityOn (M r) A hAn (hb r) K k γ - densityOn M₀ A hAn hb₀ K k γ
  have hd := compact_uniform_density_convergence M M₀ hconv A hA hb hb₀ K k
  refine ⟨fun r x hx => (bounded_test_Q_difference_le (M r) M₀ x k (g x)
    (hg x hx) C (hbound x hx)).imp_right fun hh => hh.1,
    ⟨fun r => C * ∫ γ, ‖d r γ‖ ∂reference β (n - k.val), ?_, ?_⟩⟩
  · simpa only [mul_zero] using hd.2.const_mul C
  · intro r x hx
    apply (bounded_test_Q_difference_le (M r) M₀ x k (g x) (hg x hx) C (hbound x hx)).2.2.2.trans
    apply mul_le_mul_of_nonneg_left _ hC
    apply integral_mono ((Q_is_probability_density (M r) x k).2.1.sub
      (Q_is_probability_density M₀ x k).2.1 |>.abs) (hd.1 r)
    intro γ
    change |normalization β (n - k.val) * weight β (M r).val x k γ / Z (M r) x k -
      normalization β (n - k.val) * weight β M₀.val x k γ / Z M₀ x k| ≤ ‖d r γ‖
    have he := ContinuousMap.norm_coe_le_norm (d r γ) ⟨x, hx⟩
    change ‖normalization β (n - k.val) * (weight β (M r).val x k γ * (Z (M r) x k)⁻¹) -
      normalization β (n - k.val) * (weight β M₀.val x k γ * (Z M₀ x k)⁻¹)‖ ≤ ‖d r γ‖ at he
    simpa only [Real.norm_eq_abs, div_eq_mul_inv, mul_assoc] using he

/-- Actual mollification supplies models on the existing integral domain
and one common polynomial envelope, including scale zero; R, `Beps_path`. -/
theorem mollified_models_polynomial_bound {β : PositiveReal} {n : ℕ}
    (B : Environment n) (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ i t, |B i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ)))
    (φ : ℝ → ℝ) (hφ : StationaryOneLevel.is_mollifier φ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ ε : ℝ≥0, ε ≤ 1 →
      (∀ i t, |mollifiedEnvironment B φ hφ ε i t| ≤ D * (1 + |t| ^ (3 / 4 : ℝ))) ∧
      integral_domain β (mollifiedEnvironment B φ hφ ε) := by
  obtain ⟨C, hC, hc⟩ := mollification_polynomial_bound (n := n) φ hφ
  let D := 1 + C * A
  have hD : 1 ≤ D := le_add_of_nonneg_right (mul_nonneg hC.le hA)
  refine ⟨D, hD, fun ε hε => ?_⟩
  have hbd i t : |mollifiedEnvironment B φ hφ ε i t| ≤ D * (1 + |t| ^ (3 / 4 : ℝ)) :=
    (hc B A hA hb ε hε i t).2.trans (by
      dsimp only [D]
      nlinarith only [show 0 ≤ 1 + |t| ^ (3 / 4 : ℝ) by positivity])
  exact ⟨hbd, integral_domain_of_polynomial β _ D (zero_le_one.trans hD) hbd⟩

/-- Removing terminal cutoffs gives compact-uniform logarithmic and
normalized-density limits. A common positive lower bound, integrability
and the normalization domain are conclusions; R, `int_uc`, `LPcvg_ZR`, `Q_uc`. -/
theorem compact_uniform_cutoff_log_density_convergence {β : PositiveReal} {n : ℕ}
    (M : Model β n) (A : ℝ) (hA : 1 ≤ A)
    (hb : ∀ i t, |M.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ)))
    (K : Compacts ℝ) (k : Fin (n + 1)) :
    let hi := integrable_expHOn β M.val A (zero_le_one.trans hA) hb K k β.val β.property.le
    ∃ (c : ℝ) (hc : 0 < c) (_ : ∀ x : K, c ≤ Z M x.val k)
      (hcut : ∀ (R : ℕ) (x : K), c ≤ ZCutoffOn M.val K k (R + 1) hi x),
      Tendsto (fun R => β.val⁻¹ • logPositiveOn (ZCutoffOn M.val K k (R + 1) hi)
        (fun x => hc.trans_le (hcut R x))) atTop (𝓝 (FOn M A (zero_le_one.trans hA) hb K k)) ∧
      (let d := fun R γ => normalization β (n - k.val) •
        ({γ | jump γ (Fin.last (n - k.val)) ≤ ((R + 1 : ℕ) : ℝ)}.indicator
          (expHOn K β.val M.val k) γ * invPositiveOn (ZCutoffOn M.val K k (R + 1) hi)
            (fun x => hc.trans_le (hcut R x)))
       (∀ R, Integrable (fun γ => ‖d R γ - densityOn M A (zero_le_one.trans hA) hb K k γ‖)
         (reference β (n - k.val))) ∧
       Tendsto (fun R => ∫ γ, ‖d R γ - densityOn M A (zero_le_one.trans hA) hb K k γ‖
         ∂reference β (n - k.val)) atTop (𝓝 0)) := by
  intro hi
  let μ := reference β (n - k.val)
  let w := expHOn K β.val M.val k
  have hiw : Integrable w μ := hi
  let S := fun R : ℕ => {γ : JumpTimes (n - k.val) | jump γ (Fin.last (n - k.val)) ≤ ((R + 1 : ℕ) :
    ℝ)}
  have hS (R : ℕ) : MeasurableSet (S R) := by
    unfold S jump
    split <;> exact measurableSet_le (by fun_prop) measurable_const
  obtain ⟨c, hc, hfull, hcut⟩ := uniform_Z_and_cutoff_lower_bound M A hA hb K k
  have hshift : Tendsto (fun R : ℕ => R + 1) atTop atTop := tendsto_add_atTop_nat 1
  have hz := (compact_uniform_Z_cutoff_convergence M A (zero_le_one.trans hA) hb K k).2.comp hshift
  have hu := positive_profile_transforms_tendsto _ _ hz c hc hcut hfull
  refine ⟨c, hc, hfull, hcut, ?_, ?_⟩
  · have he : β.val⁻¹ • logPositiveOn (ZOn M A (zero_le_one.trans hA) hb K k)
        (fun x => hc.trans_le (hfull x)) = FOn M A (zero_le_one.trans hA) hb K k := by ext x; rfl
    simpa only [he, Function.comp_def] using hu.1.const_smul β.val⁻¹
  · have hw (R : ℕ) : Integrable (fun γ => ‖(S R).indicator w γ - w γ‖) μ :=
      ((hiw.indicator (hS R)).sub hiw).norm
    have hnorm : Tendsto (fun R => ∫ γ, ‖(S R).indicator w γ - w γ‖ ∂μ) atTop (𝓝 0) := by
      have ht : Tendsto (fun R => ∫ γ, ‖(S R).indicator w γ - w γ‖ ∂μ) atTop
          (𝓝 (∫ _γ : JumpTimes (n - k.val), (0 : ℝ) ∂μ)) := by
        apply tendsto_integral_of_dominated_convergence (fun γ => ‖w γ‖)
          (fun R => (hw R).aestronglyMeasurable) hiw.norm
        · intro R
          exact Eventually.of_forall fun γ => by
            by_cases hγ : γ ∈ S R
            · simp only [indicator_of_mem hγ, sub_self, norm_zero, norm_nonneg]
            · simp only [indicator_of_notMem hγ, zero_sub, norm_neg, norm_norm, le_refl]
        · exact Eventually.of_forall fun γ => by
            obtain ⟨L, hL⟩ := exists_nat_ge (jump γ (Fin.last (n - k.val)))
            have he : ∀ᶠ R : ℕ in atTop, ‖(S R).indicator w γ - w γ‖ = 0 := by
              filter_upwards [eventually_ge_atTop L] with R hR
              have hγ : γ ∈ S R := by
                change jump γ (Fin.last (n - k.val)) ≤ ((R + 1 : ℕ) : ℝ)
                exact hL.trans (Nat.cast_le.mpr (hR.trans (Nat.le_succ R)))
              simp only [indicator_of_mem hγ, sub_self, norm_zero]
            exact tendsto_const_nhds.congr' (he.mono fun R hR => hR.symm)
      simpa only [integral_zero] using ht
    have he : invPositiveOn (ZOn M A (zero_le_one.trans hA) hb K k)
        (fun x => hc.trans_le (hfull x)) = invZOn M A (zero_le_one.trans hA) hb K k := by ext x; rfl
    rw [he] at hu
    have hwi (R : ℕ) : Integrable ((S R).indicator w) μ :=
      Integrable.indicator (ε' := C(K, ℝ)) hiw (hS R)
    have hd := integral_norm_mul_profiles_tendsto (K := K) μ (fun R => (S R).indicator w) w
      hwi hiw hnorm _ _ hu.2
    have hN : 0 ≤ normalization β (n - k.val) := inv_nonneg.mpr (pow_nonneg β.property.le _)
    constructor
    · intro R
      simpa only [densityOn, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hN,
        Function.comp_def, S, w, μ]
        using (hd.2.1 R).const_mul (normalization β (n - k.val))
    · have ht := hd.2.2.const_mul (normalization β (n - k.val))
      simpa only [densityOn, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hN,
        integral_const_mul, mul_zero, Function.comp_def, S, w, μ] using ht

/-- The actual pinned mollifier gives compact-uniform limits of partitions,
free energies and normalized densities at every level; R, `Beps_path`,
`conv_Z`, `LPcvg_eps`, `TV_unif`. The models and all integral guards are constructed. -/
theorem compact_uniform_mollifier_limits {β : PositiveReal} {n : ℕ} (M : Model β n)
    (hpin : ∀ i, M.val i 0 = 0) (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ i t, |M.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ)))
    (φ : ℝ → ℝ) (hφ : StationaryOneLevel.is_mollifier φ)
    (ε : ℕ → ℝ≥0) (hε : Tendsto ε atTop (𝓝 0)) (hsmall : ∀ r, ε r ≤ 1)
    (K : Compacts ℝ) (k : Fin (n + 1)) :
    let Mε := fun r => mollifiedModel (β := β) M.val A hA hb φ hφ (ε r) (hsmall r)
    ∃ (D : ℝ) (hD : 1 ≤ D)
      (hbε : ∀ r i t, |(Mε r).val i t| ≤ D * (1 + |t| ^ (3 / 4 : ℝ)))
      (hb₀ : ∀ i t, |M.val i t| ≤ D * (1 + |t| ^ (3 / 4 : ℝ))),
      Tendsto (fun r => ZOn (Mε r) D (zero_le_one.trans hD) (hbε r) K k) atTop
        (𝓝 (ZOn M D (zero_le_one.trans hD) hb₀ K k)) ∧
      Tendsto (fun r => FOn (Mε r) D (zero_le_one.trans hD) (hbε r) K k) atTop
        (𝓝 (FOn M D (zero_le_one.trans hD) hb₀ K k)) ∧
      (∀ r, Integrable (fun γ => ‖densityOn (Mε r) D (zero_le_one.trans hD) (hbε r) K k γ -
        densityOn M D (zero_le_one.trans hD) hb₀ K k γ‖) (reference β (n - k.val))) ∧
      Tendsto (fun r => ∫ γ, ‖densityOn (Mε r) D (zero_le_one.trans hD) (hbε r) K k γ -
        densityOn M D (zero_le_one.trans hD) hb₀ K k γ‖ ∂reference β (n - k.val)) atTop (𝓝 0) := by
  intro Mε
  obtain ⟨C, hC, hc⟩ := mollified_models_polynomial_bound (β := β) M.val A hA hb φ hφ
  let D := C + A
  have hD : 1 ≤ D := hC.trans (le_add_of_nonneg_right hA)
  have hbd r i t : |(Mε r).val i t| ≤ D * (1 + |t| ^ (3 / 4 : ℝ)) :=
    ((hc (ε r) (hsmall r)).1 i t).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hA) (by positivity))
  have hb₀ i t : |M.val i t| ≤ D * (1 + |t| ^ (3 / 4 : ℝ)) :=
    (hb i t).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (zero_le_one.trans hC)) (by
      positivity))
  have ht : Tendsto (fun r => (Mε r).val) atTop (𝓝 M.val) :=
    (tendsto_mollifiedEnvironment M.val hpin φ hφ).comp hε
  refine ⟨D, hD, hbd, hb₀, compact_uniform_Z_convergence Mε M ht D (zero_le_one.trans hD) hbd hb₀ K
    k,
    (compact_uniform_invZ_F_convergence Mε M ht D hD hbd hb₀ K k).2, ?_⟩
  exact compact_uniform_density_convergence Mε M ht D hD hbd hb₀ K k

/-- Bounded measurable two-replica tests converge uniformly over two compact
sets of starts, even at different levels; R, `prod_unif`. Probability
normalization reduces the product error to the two one-replica errors. -/
theorem compact_uniform_Q_product_bounded_test_convergence {β : PositiveReal} {n : ℕ}
    (M : ℕ → Model β n) (M₀ : Model β n)
    (hconv : Tendsto (fun r => (M r).val) atTop (𝓝 M₀.val))
    (A : ℝ) (hA : 1 ≤ A)
    (hb : ∀ r i t, |(M r).val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ)))
    (hb₀ : ∀ i t, |M₀.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ)))
    (K L : Compacts ℝ) (k l : Fin (n + 1))
    (g : ℝ → ℝ → JumpTimes (n - k.val) × JumpTimes (n - l.val) → ℝ)
    (hg : ∀ x ∈ K, ∀ y ∈ L, Measurable (g x y)) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ x ∈ K, ∀ y ∈ L, ∀ z, |g x y z| ≤ C) :
    (∀ r x, x ∈ K → ∀ y, y ∈ L →
      Integrable (g x y) ((Q (M r) x k).prod (Q (M r) y l)) ∧
      Integrable (g x y) ((Q M₀ x k).prod (Q M₀ y l))) ∧
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ r x, x ∈ K → ∀ y, y ∈ L →
      |(∫ z, g x y z ∂(Q (M r) x k).prod (Q (M r) y l)) -
        ∫ z, g x y z ∂(Q M₀ x k).prod (Q M₀ y l)| ≤ e r := by
  let hAn := zero_le_one.trans hA
  let d r γ := densityOn (M r) A hAn (hb r) K k γ - densityOn M₀ A hAn hb₀ K k γ
  let d' r γ := densityOn (M r) A hAn (hb r) L l γ - densityOn M₀ A hAn hb₀ L l γ
  let p := fun (W : Model β n) (x : ℝ) (i : Fin (n + 1)) (γ : JumpTimes (n - i.val)) =>
    normalization β (n - i.val) * weight β W.val x i γ / Z W x i
  have hd := compact_uniform_density_convergence M M₀ hconv A hA hb hb₀ K k
  have hd' := compact_uniform_density_convergence M M₀ hconv A hA hb hb₀ L l
  have hi (W : Model β n) (x : ℝ) (hx : x ∈ K) (y : ℝ) (hy : y ∈ L) :
      Integrable (g x y) ((Q W x k).prod (Q W y l)) := by
    have : IsProbabilityMeasure (Q W x k) := (Q_probability W x k).2
    have : IsProbabilityMeasure (Q W y l) := (Q_probability W y l).2
    exact (integrable_const C).mono' (hg x hx y hy).aestronglyMeasurable
      (Eventually.of_forall (hbound x hx y hy))
  refine ⟨fun r x hx y hy => ⟨hi (M r) x hx y hy, hi M₀ x hx y hy⟩,
    ⟨fun r => C * ((∫ γ, ‖d r γ‖ ∂reference β (n - k.val)) +
      ∫ γ, ‖d' r γ‖ ∂reference β (n - l.val)), ?_, ?_⟩⟩
  · simpa only [zero_add, mul_zero] using (hd.2.add hd'.2).const_mul C
  · intro r x hx y hy
    rw [(integral_Q_prod (M r) (M r) x y k l (g x y) (hi (M r) x hx y hy)).2,
      (integral_Q_prod M₀ M₀ x y k l (g x y) (hi M₀ x hx y hy)).2]
    have ht := StationaryOneLevel.bounded_pairing_tv_provider
      (reference β (n - k.val)) (reference β (n - l.val))
      (p M₀ x k) (p (M r) x k) (p M₀ y l) (p (M r) y l)
      (Q_is_probability_density M₀ x k) (Q_is_probability_density (M r) x k)
      (Q_is_probability_density M₀ y l) (Q_is_probability_density (M r) y l)
      (g x y) (hg x hx y hy) C (hbound x hx y hy)
    apply ht.2.2.2.2.trans
    apply mul_le_mul_of_nonneg_left _ hC
    exact add_le_add
      (integral_density_error_le_profile_error (M r) M₀ A hAn (hb r) hb₀ K k ⟨x, hx⟩).2.2
      (integral_density_error_le_profile_error (M r) M₀ A hAn (hb r) hb₀ L l ⟨y, hy⟩).2.2


/-- Removing mollification converges in every finite positive log-partition moment. The mollified
integral domains and moment integrability are conclusions; R, `LPcvg_eps`, `LP_logZRL`. The proof
uses compact-uniform pathwise convergence and polynomial Brownian envelope moments. -/
theorem annealed_mollifier_log_moments {β : PositiveReal} {n : ℕ}
    (P : Measure (Model β n)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (φ : ℝ → ℝ) (hφ : StationaryOneLevel.is_mollifier φ)
    (ε : ℕ → ℝ≥0) (hε : Tendsto ε atTop (𝓝 0)) (hsmall : ∀ r, ε r ≤ 1)
    (x : ℝ) (k : Fin (n + 1)) (p : ℝ) (hp : 0 < p) :
    (∀ r, ∀ᵐ M ∂P, integral_domain β (mollifiedEnvironment M.val φ hφ (ε r))) ∧
    (∀ r, Integrable (fun M => |Real.log (normalization β (n-k.val) *
      ∫ γ, weight β (mollifiedEnvironment M.val φ hφ (ε r)) x k γ ∂reference β (n-k.val)) -
        Real.log (Z M x k)| ^ p) P) ∧
    Tendsto (fun r => ∫ M, |Real.log (normalization β (n-k.val) *
      ∫ γ, weight β (mollifiedEnvironment M.val φ hφ (ε r)) x k γ ∂reference β (n-k.val)) -
        Real.log (Z M x k)| ^ p ∂P) atTop (𝓝 0) := by
  let θ : PathLaws.BrownianGrowthExponent := ⟨3/4,by norm_num,by norm_num⟩
  let E := fun M : Model β n => (PathLaws.polynomialBrownianEnvelope θ M.val).toReal
  obtain ⟨hfin,hmom⟩ := PathLaws.polynomial_brownian_envelope_moments_provider θ P (fun i M => M.val
    i) hB
  obtain ⟨C,hC,hbound⟩ := mollification_polynomial_bound (n := n) φ hφ
  obtain ⟨D,hD,hlog⟩ := uniform_log_Z_bound β k |x| (abs_nonneg x)
  let g := fun M => 2*D*(1+((1+C)*E M)^4)
  let f := fun r (M : Model β n) => Real.log (normalization β (n-k.val) *
    ∫ γ, weight β (mollifiedEnvironment M.val φ hφ (ε r)) x k γ ∂reference β (n-k.val)) - Real.log
      (Z M x k)
  have hmeas (r : ℕ) : Measurable (f r) := by
    have hc := (continuous_H_joint k).comp
      (show Continuous (fun z : Model β n × JumpTimes (n-k.val) =>
        ((mollifiedEnvironment z.1.val φ hφ (ε r),x),z.2)) from
        (((continuous_mollifiedEnvironment_input φ hφ (ε r)).comp continuous_subtype_val).comp
          continuous_fst |>.prodMk continuous_const).prodMk continuous_snd)
    have hw := (Real.continuous_exp.comp (hc.const_mul β.val)).stronglyMeasurable
    exact ((hw.integral_prod_right').measurable.const_mul _).log.sub
      (((measurable_Z_F k).1.comp (measurable_id.prodMk measurable_const)).log)
  have hdomain : ∀ᵐ M ∂P, ∀ r, integral_domain β (mollifiedEnvironment M.val φ hφ (ε r)) := by
    filter_upwards [hfin] with M hM
    obtain ⟨hE,hb⟩ := PathLaws.polynomialBrownianEnvelope_bound_provider θ M.val hM
    exact fun r => (mollifiedModel M.val (E M) (zero_le_one.trans hE) hb φ hφ (ε r) (hsmall
      r)).property
  -- The common pathwise envelope bounds both log partitions.
  have hdom : ∀ᵐ M ∂P, ∀ r, |f r M| ≤ g M := by
    filter_upwards [hfin] with M hM
    obtain ⟨hE,hb⟩ := PathLaws.polynomialBrownianEnvelope_bound_provider θ M.val hM
    let A := (1+C)*E M
    have hA : 1 ≤ A := hE.trans (le_mul_of_one_le_left (zero_le_one.trans hE) (by linarith only
      [hC]))
    have hb₀ i t : |M.val i t| ≤ A*(1+|t|^(3/4:ℝ)) :=
      (hb i t).trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (zero_le_one.trans hE) (by linarith only [hC])) (by positivity))
    intro r
    let Mr := mollifiedModel (β := β) M.val (E M) (zero_le_one.trans hE) hb φ hφ (ε r) (hsmall r)
    have hbr i t : |Mr.val i t| ≤ A*(1+|t|^(3/4:ℝ)) :=
      ((hbound M.val (E M) (zero_le_one.trans hE) hb (ε r) (hsmall r) i t).2).trans
        (by dsimp only [A]; nlinarith only [mul_nonneg (zero_le_one.trans hE) (show 0
          ≤ 1+|t|^(3/4:ℝ) by positivity)])
    have hh := abs_sub (Real.log (Z Mr x k)) (Real.log (Z M x k))
    exact hh.trans (add_le_add (hlog Mr A hA hbr x le_rfl) (hlog M A hA hb₀ x le_rfl) |>.trans
      (le_of_eq (by dsimp only [g,A]; ring)))
  -- Interpolate the requested exponent below an integer envelope moment.
  let N := Nat.ceil p
  have hpN : p ≤ (N : ℝ) := Nat.le_ceil p
  have hiE : Integrable (fun M => E M ^ (4*N)) P := by
    simpa only [Real.rpow_natCast] using hmom (4*N : ℕ) (Nat.cast_nonneg _)
  have hg0 (M : Model β n) : 0 ≤ g M := by dsimp only [g]; positivity
  let G := fun M => (2*D)^N * 2^(N-1) * (1+(1+C)^(4*N)*E M^(4*N))
  have hG : Integrable G P := ((integrable_const 1).add (hiE.const_mul _)).const_mul _
  have hgpow : Integrable (fun M => |g M|^N) P := by
    apply hG.mono' ?_ (Eventually.of_forall fun M => ?_)
    · have hEmeas := (hmom 1 (by norm_num)).aestronglyMeasurable
      have he : AEStronglyMeasurable E P := by simpa only [Real.rpow_one] using hEmeas
      exact (((he.const_mul (1+C)).pow 4).const_add 1 |>.const_mul (2*D)).norm.pow N
    · rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (abs_nonneg _) N),abs_of_nonneg (hg0 M)]
      have hh := add_pow_le (show (0:ℝ) ≤ 1 by norm_num) (pow_nonneg (show 0 ≤ (1+C)*E M by
        positivity) 4) N
      dsimp only [g,G]
      rw [mul_pow]
      calc
        _ ≤ (2*D)^N * (2^(N-1)*(1+(((1+C)*E M)^4)^N)) := mul_le_mul_of_nonneg_left (by simpa only
          [one_pow] using hh) (by positivity)
        _ = _ := by rw [← pow_mul]; simp only [mul_pow]; ring
  have hgm : AEStronglyMeasurable g P := by
    have he : AEStronglyMeasurable E P := by simpa only [Real.rpow_one] using (hmom 1 (by
      norm_num)).aestronglyMeasurable
    exact (((he.const_mul (1+C)).pow 4).const_add 1).const_mul (2*D)
  have hgp := (integrable_rpow_of_integrable_pow P g hgm N p hp.le hpN hgpow).1
  have hfp r : AEStronglyMeasurable (fun M => |f r M|^p) P := ((hmeas r).norm.pow_const
    p).aestronglyMeasurable
  have hbpow r : ∀ᵐ M ∂P, ‖|f r M|^p‖ ≤ |g M|^p := hdom.mono fun M hM => by
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact Real.rpow_le_rpow (abs_nonneg _) ((hM r).trans (le_abs_self _)) hp.le
  have hzero : ∀ᵐ M ∂P, ∀ i, M.val i 0 = 0 := ae_all_iff.mpr fun i => (hB
    i).aemeasurable_and_zero_provider.2
  -- The compact pathwise limit and domination give the annealed limit.
  have ht : ∀ᵐ M ∂P, Tendsto (fun r => |f r M|^p) atTop (𝓝 0) := by
    filter_upwards [hfin,hzero] with M hM hz
    obtain ⟨hE,hb⟩ := PathLaws.polynomialBrownianEnvelope_bound_provider θ M.val hM
    let K : Compacts ℝ := ⟨{x},isCompact_singleton⟩
    obtain ⟨L,hL,hbe,hb₀,hZ,_⟩ := compact_uniform_mollifier_limits M hz (E M) (zero_le_one.trans hE)
      hb φ hφ ε hε hsmall K k
    have hev : Continuous (fun z : C(K,ℝ) => z ⟨x,mem_singleton x⟩) := by fun_prop
    have hZx := (hev.tendsto _).comp hZ
    change Tendsto (fun r => normalization β (n-k.val) * ∫ γ,
      weight β (mollifiedEnvironment M.val φ hφ (ε r)) x k γ ∂reference β (n-k.val)) atTop (𝓝 (Z M x
        k)) at hZx
    have hlogx := (Real.continuousAt_log (show Z M x k ≠ 0 from (M.property x
      k).2.ne')).tendsto.comp hZx
    have hf0 : Tendsto (fun r => f r M) atTop (𝓝 0) := by
      simpa only [sub_self,Function.comp_def,f] using hlogx.sub_const (Real.log (Z M x k))
    simpa only [abs_zero,Real.zero_rpow hp.ne'] using hf0.abs.rpow_const (Or.inr hp.le)
  refine ⟨fun r => hdomain.mono (fun M hM => hM r),fun r => hgp.mono' (hfp r) (hbpow r),?_⟩
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence (fun M => |g M|^p)
    hfp hgp hbpow ht

/-- The log-partition mollifier errors belong to every finite positive Lp space and their Lp
seminorms tend to zero; R, `LPcvg_eps`. Integral-domain guards are retained. -/
theorem annealed_mollifier_log_lp_convergence {β : PositiveReal} {n : ℕ}
    (P : Measure (Model β n)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (φ : ℝ → ℝ) (hφ : StationaryOneLevel.is_mollifier φ)
    (ε : ℕ → ℝ≥0) (hε : Tendsto ε atTop (𝓝 0)) (hsmall : ∀ r, ε r ≤ 1)
    (x : ℝ) (k : Fin (n + 1)) (p : ℝ) (hp : 0 < p) :
    (∀ r, ∀ᵐ M ∂P, integral_domain β (mollifiedEnvironment M.val φ hφ (ε r))) ∧
    (∀ r, MemLp (fun M => Real.log (normalization β (n-k.val) *
      ∫ γ, weight β (mollifiedEnvironment M.val φ hφ (ε r)) x k γ ∂reference β (n-k.val)) -
        Real.log (Z M x k)) (ENNReal.ofReal p) P) ∧
    Tendsto (fun r => eLpNorm (fun M => Real.log (normalization β (n-k.val) *
      ∫ γ, weight β (mollifiedEnvironment M.val φ hφ (ε r)) x k γ ∂reference β (n-k.val)) -
        Real.log (Z M x k)) (ENNReal.ofReal p) P) atTop (𝓝 0) := by
  let f := fun r (M : Model β n) => Real.log (normalization β (n-k.val) *
    ∫ γ, weight β (mollifiedEnvironment M.val φ hφ (ε r)) x k γ ∂reference β (n-k.val)) - Real.log
      (Z M x k)
  have hm := annealed_mollifier_log_moments P hB φ hφ ε hε hsmall x k p hp
  have hmeas (r : ℕ) : AEStronglyMeasurable (f r) P := by
    have hc := (continuous_H_joint k).comp
      (show Continuous (fun z : Model β n × JumpTimes (n-k.val) =>
        ((mollifiedEnvironment z.1.val φ hφ (ε r),x),z.2)) from
        (((continuous_mollifiedEnvironment_input φ hφ (ε r)).comp continuous_subtype_val).comp
          continuous_fst |>.prodMk continuous_const).prodMk continuous_snd)
    have hw := (Real.continuous_exp.comp (hc.const_mul β.val)).stronglyMeasurable
    exact (((hw.integral_prod_right').measurable.const_mul _).log.sub
      (((measurable_Z_F k).1.comp (measurable_id.prodMk
        measurable_const)).log)).aestronglyMeasurable
  have hp0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp
  have hi (r : ℕ) : MemLp (f r) (ENNReal.ofReal p) P :=
    (integrable_norm_rpow_iff (hmeas r) hp0 ENNReal.ofReal_ne_top).mp
      (by simpa only [Real.norm_eq_abs,ENNReal.toReal_ofReal hp.le] using hm.2.1 r)
  refine ⟨hm.1,hi,?_⟩
  have ht := hm.2.2.rpow_const_nhds_zero (inv_pos.mpr hp)
  have hroot := ENNReal.continuous_ofReal.tendsto 0 |>.comp ht
  have he (r : ℕ) : eLpNorm (f r) (ENNReal.ofReal p) P =
      ENNReal.ofReal ((∫ M, |f r M|^p ∂P)^p⁻¹) := by
    simpa only [Real.norm_eq_abs,ENNReal.toReal_ofReal hp.le] using
      MemLp.eLpNorm_eq_integral_rpow_norm hp0 ENNReal.ofReal_ne_top (hi r)
  change Tendsto (fun r => ENNReal.ofReal ((∫ M, |f r M| ^ p ∂P) ^ p⁻¹))
    atTop (𝓝 (ENNReal.ofReal 0)) at hroot
  simpa only [←he,ENNReal.ofReal_zero] using hroot


/-- The full bounded-scale mollification limit holds in every finite positive
Lp space, with almost-sure integral-domain guards at every scale;
R, `LPcvg_eps`. Sequential convergence yields the neighborhood limit. -/
theorem annealed_mollifier_log_lp_limit {β : PositiveReal} {n : ℕ}
    (P : Measure (Model β n)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (φ : ℝ → ℝ) (hφ : StationaryOneLevel.is_mollifier φ)
    (x : ℝ) (k : Fin (n + 1)) (p : ℝ) (hp : 0 < p) :
    (∀ ε : ℝ≥0, ε ≤ 1 →
      (∀ᵐ M ∂P, integral_domain β (mollifiedEnvironment M.val φ hφ ε)) ∧
      MemLp (fun M => Real.log (normalization β (n-k.val) *
        ∫ γ, weight β (mollifiedEnvironment M.val φ hφ ε) x k γ ∂reference β (n-k.val)) -
          Real.log (Z M x k)) (ENNReal.ofReal p) P) ∧
    Tendsto (fun ε : Set.Iic (1 : ℝ≥0) => eLpNorm (fun M => Real.log (normalization β (n-k.val) *
      ∫ γ, weight β (mollifiedEnvironment M.val φ hφ ε.val) x k γ ∂reference β (n-k.val)) -
        Real.log (Z M x k)) (ENNReal.ofReal p) P) (𝓝 ⟨0,zero_le_one⟩) (𝓝 0) := by
  constructor
  · intro ε hε
    let δ : ℕ → ℝ≥0 := fun r => if r=0 then ε else 0
    have hδ : Tendsto δ atTop (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop 0] with r hr
      dsimp only [δ]
      rw [ite_eq_right (Nat.ne_of_gt hr)]
    have hsmall r : δ r ≤ 1 := by
      dsimp only [δ]
      split
      · exact hε
      · exact zero_le_one
    have ht := annealed_mollifier_log_lp_convergence P hB φ hφ δ hδ hsmall x k p hp
    simpa only [δ,ite_eq_left rfl] using And.intro (ht.1 0) (ht.2.1 0)
  · apply tendsto_nhds_iff_seq_tendsto.mpr
    intro u hu
    have hε : Tendsto (fun r => (u r).val) atTop (𝓝 (0 : ℝ≥0)) :=
      (continuous_subtype_val.tendsto (⟨0,zero_le_one⟩ : Set.Iic (1 : ℝ≥0))).comp hu
    exact (annealed_mollifier_log_lp_convergence P hB φ hφ (fun r => (u r).val) hε
      (fun r => (u r).property) x k p hp).2.2

end PathLaws.StationaryOCY
