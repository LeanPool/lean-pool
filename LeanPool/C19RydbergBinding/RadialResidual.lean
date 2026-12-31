/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19RydbergBinding.RadialOnsite
public import LeanPool.C19RydbergBinding.RadialVariableKinetic
public import LeanPool.C19RydbergBinding.LiveFrequencyControl

/-! # Whole-packet consistency of the native matter row -/

@[expose] public section

namespace Rydberg.Quiet

open Stage1Native Stage1Native.SharedAction LeanEinstein Filter
open scoped BigOperators Topology
noncomputable section

/-- Away from the source, the exact scalar residual splits into
the bare and variable kinetic errors and two onsite errors.
The radial coefficient identity cancels the continuum terms. -/
theorem native_radial_residual_exterior_split (s k b : ℝ) (hs : 0 < s)
    (mode : Radial.Admissible 12 (38 / (4 * Real.pi)) k b) (i : CubicSite)
    (hi : 0 < latticeRadius i) :
    rawRadialResidual k b s i =
      bareRadialResidual s k b i + variableRadialCorrection s k b i +
      radialOnsiteRemainder s k b i -
      38 * s * radialGreenMismatch i * radialShape k b s i := by
  let t := s * latticeRadius i
  let f := radialShape k b s i
  have ht : 0 < t := mul_pos hs hi
  have shape : (1 + b * t) * Real.exp (-k * t) = f := rfl
  have cancel := continuum_radial_coulomb_cancellation k b (38 / (4 * Real.pi)) t ht mode
  rw [shape] at cancel
  have sc :
      24 * (s * radialSlope k b t) / latticeRadius i + 12 * (s ^ 2 * radialCurvature k b t)-
        (12 * k ^ 2 * s ^ 2 - 38 * s / (4 * Real.pi * latticeRadius i)) * f = 0 := by
    have h := congrArg (fun x : ℝ => -s ^ 2 * x) cancel
    change -s ^ 2 * (-24 / t * radialSlope k b t - 12 * radialCurvature k b t+
      (12 * k ^ 2 - 38 / (4 * Real.pi) / t) * f) = -s ^ 2 * 0 at h
    rw [mul_zero] at h
    have e₁ : -s ^ 2 * (-24 / t * radialSlope k b t) =
        24 * (s * radialSlope k b t) / latticeRadius i := by
      dsimp only [t]
      field_simp [hs.ne', hi.ne']
    have e₂ : -s ^ 2 * (12 * k ^ 2 - 38 / (4 * Real.pi) / t) =
        -(12 * k ^ 2 * s ^ 2 - 38 * s / (4 * Real.pi * latticeRadius i)) := by
      dsimp only [t]
      field_simp [hs.ne', hi.ne', Real.pi_ne_zero]
    calc
      _ = -s ^ 2 * (-24 / t * radialSlope k b t - 12 * radialCurvature k b t+
        (12 * k ^ 2 - 38 / (4 * Real.pi) / t) * f) := by
          rw [mul_add, mul_sub, e₁, ← mul_assoc (-s ^ 2) (12 * k ^ 2 - 38 / (4 * Real.pi) / t) f,
            e₂]
          ring
      _ = _ := h
  change rawRadialResidual k b s i =
    bareRadialResidual s k b i + variableRadialCorrection s k b i+
      radialOnsiteRemainder s k b i - 38 * s * radialGreenMismatch i * f
  have matter : matterRate s i - trialRate k s =
      12 * k ^ 2 * s ^ 2 - 38 * s * c19SliceKernel i + (s ^ 2 * c19SliceKernel i ^ 2 +
        pointPopulation s i) := by
    unfold matterRate trialRate dentRadius
    ring
  simp only [rawRadialResidual, bareRadialResidual, variableRadialCorrection,
    radialOnsiteRemainder, matter,
    radialGreenMismatch, radialKineticDifference]
  change _ = _
  dsimp only [f, t] at sc
  linear_combination -sc

/-- The scalar residual of either action-matched radial trial vanishes
in the whole-lattice square sum at the binding scale. -/
theorem whole_radial_residual_limit (s : ℕ → ℝ) (bg : ∀ n, PacketSource (s n))
    (mesh : Tendsto s atTop (𝓝 0)) (k b : ℝ)
    (mode : Radial.Admissible 12 (38 / (4 * Real.pi)) k b) (fine : ∀ n, k * s n ≤ 1 / 2) :
    (∀ n, Summable (fun i : CubicSite => (rawRadialResidual k b (s n) i) ^ 2 / (s n))) ∧
      Tendsto (fun n => ∑' i : CubicSite, (rawRadialResidual k b (s n) i) ^ 2 / (s n)) atTop (𝓝
        0) := by
  let core := cubicBox 3
  let base (n : ℕ) (i : CubicSite) := (rawRadialResidual k b (s n) i) ^ 2 / (s n)
  let f₀ (n : ℕ) (i : CubicSite) := if i ∈ core then base n i else 0
  let f₁ (n : ℕ) (i : CubicSite) := if 4 ≤ latticeRadius i then
    (bareRadialResidual (s n) k b i) ^ 2 / (s n) else 0
  let f₂ (n : ℕ) (i : CubicSite) := (variableRadialCorrection (s n) k b i) ^ 2 / (s n)
  let f₃ (n : ℕ) (i : CubicSite) := (radialOnsiteRemainder (s n) k b i) ^ 2 / (s n)
  let f₄ (n : ℕ) (i : CubicSite) := (38 ^ 2 / (s n) ^ 2)*
    ((radialGreenMismatch i) ^ 2 * Complex.normSq (radialSampleValue (s n) k b i))
  have hs (n : ℕ) := (bg n).strength.1
  have hk := mode.1
  obtain ⟨s₁, l₁⟩ := bare_radial_residual_exterior_limit s k b hk mesh hs fine
  obtain ⟨s₂, l₂⟩ := variable_radial_correction_limit s bg mesh k b hk fine
  obtain ⟨s₃, l₃⟩ := radial_onsite_remainder_limit s bg mesh k b hk
  obtain ⟨g, l⟩ := radial_green_replacement_error_limit s mesh hs
    (fun n => (bg n).strength.2) k b hk (fun n => by linarith [fine n])
  have s₀ (n : ℕ) : Summable (f₀ n) := summable_of_ne_finset_zero
    (s := core) (fun i hi => by simp [f₀, hi])
  have s₄ (n : ℕ) : Summable (f₄ n) := (g n).mul_left _
  have l₀ : Tendsto (fun n => ∑' i, f₀ n i) atTop (𝓝 0) := by
    have finite : ∀ i ∈ core, Tendsto (fun n => base n i) atTop (𝓝 0) := by
      intro i _
      have h := (radial_core_site_limit k b i s mesh hs).pow 2
      rw [zero_pow (by decide : 2 ≠ 0)] at h
      refine h.congr (fun n => ?_)
      dsimp only [base]
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (hs n).le]
      field_simp [(hs n).ne']
    have ready := tendsto_finsetSum core finite
    simp only [Finset.sum_const_zero] at ready
    refine ready.congr fun n => ?_
    rw [tsum_eq_sum (s := core) (fun i hi => by simp [f₀, hi])]
    exact Finset.sum_congr rfl (fun i hi => by simp [f₀, hi])
  have l₄ : Tendsto (fun n => ∑' i, f₄ n i) atTop (𝓝 0) := by
    have h := l.const_mul (38 ^ 2 : ℝ)
    rw [mul_zero] at h
    refine h.congr fun n => ?_
    simp only [f₄, (g n).tsum_mul_left]
    ring
  let upper (n : ℕ) (i : CubicSite) := f₀ n i + 4 * (f₁ n i + f₂ n i + f₃ n i + f₄ n i)
  have hbase (n : ℕ) (i : CubicSite) : 0 ≤ base n i :=
    div_nonneg (sq_nonneg _) (hs n).le
  have each (n : ℕ) (i : CubicSite) : base n i ≤ upper n i := by
    by_cases hi : i ∈ core
    · have h1 : 0 ≤ f₁ n i := by dsimp [f₁]; split <;> positivity [(hs n).le]
      have h2 : 0 ≤ f₂ n i := div_nonneg (sq_nonneg _) (hs n).le
      have h3 : 0 ≤ f₃ n i := div_nonneg (sq_nonneg _) (hs n).le
      have h4 : 0 ≤ f₄ n i := mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))
        (mul_nonneg (sq_nonneg _) (Complex.normSq_nonneg _))
      simp only [upper, f₀, ite_eq_left hi]
      exact le_add_of_nonneg_right (mul_nonneg (by norm_num)
        (add_nonneg (add_nonneg (add_nonneg h1 h2) h3) h4))
    · have index : 4 ≤ cubicIndex i := by
        have no : ¬ cubicIndex i ≤ 3 := fun h => hi (mem_cubic_box.2 h)
        omega
      have far := (show (4 : ℝ) ≤ (cubicIndex i : ℝ) by exact_mod_cast index).trans
        (cubic_index_le_radius i)
      let t := s n
      let x := bareRadialResidual t k b i
      let y := variableRadialCorrection t k b i
      let z := radialOnsiteRemainder t k b i
      let w := -(38 * t * radialGreenMismatch i * radialShape k b t i)
      have split := native_radial_residual_exterior_split t k b (hs n) mode i (by linarith)
      have square : (x + y + z + w) ^ 2 ≤ 4 * (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2) := by
        nlinarith only [sq_nonneg (x - y), sq_nonneg (x - z), sq_nonneg (x - w),
          sq_nonneg (y - z), sq_nonneg (y - w), sq_nonneg (z - w)]
      have greenEq : w ^ 2 / t = f₄ n i := by
        dsimp only [w, f₄]
        unfold radialSampleValue
        rw [Complex.normSq_ofReal, ← pow_two]
        simp only [mul_pow, Real.sq_sqrt (hs n).le, t]
        field_simp [(hs n).ne']
      change rawRadialResidual k b t i = x + y + z + w at split
      change (rawRadialResidual k b t i) ^ 2 / t ≤ _
      rw [split]
      simp only [upper, f₀, ite_eq_right hi, f₁, ite_eq_left far, zero_add]
      change _ ≤ 4 * (x ^ 2 / t + y ^ 2 / t + z ^ 2 / t + f₄ n i)
      rw [← greenEq]
      exact (div_le_div_of_nonneg_right square (hs n).le).trans_eq (by ring)
  have hu (n : ℕ) : Summable (upper n) :=
    (s₀ n).add ((((s₁ n).add (s₂ n)).add (s₃ n)).add (s₄ n) |>.mul_left 4)
  have total (n : ℕ) : Summable (base n) := (hu n).of_nonneg_of_le (hbase n) (each n)
  refine ⟨total, ?_⟩
  have result : Tendsto (fun n => (∑' i, f₀ n i) + 4 * ((∑' i, f₁ n i)+
      (∑' i, f₂ n i) + (∑' i, f₃ n i) + (∑' i, f₄ n i))) atTop (𝓝 0) := by
    simpa using l₀.add ((((l₁.add l₂).add l₃).add l₄).const_mul (4 : ℝ))
  refine squeeze_zero (fun n => tsum_nonneg (hbase n)) (fun n => ?_) result
  refine ((total n).tsum_le_tsum (each n) (hu n)).trans_eq ?_
  simp only [upper]
  rw [(s₀ n).tsum_add (((((s₁ n).add (s₂ n)).add (s₃ n)).add (s₄ n)).mul_left 4),
    ((((s₁ n).add (s₂ n)).add (s₃ n)).add (s₄ n)).tsum_mul_left,
    (((s₁ n).add (s₂ n)).add (s₃ n)).tsum_add (s₄ n), ((s₁ n).add (s₂ n)).tsum_add (s₃ n),
    (s₁ n).tsum_add (s₂ n)]

theorem full_radial_scalar_residual_apply {s : ℝ} (bg : PacketSource s) (n : ℕ)
    (k b : ℝ) (hk : 0 < k) (fine : k * s ≤ 1) (i : CubicSite) :
    scalarTrialDefect bg n (fullRadialSample s k b bg.strength.1 hk fine) (trialRate k s) i =
      (((s * Real.sqrt s) * rawRadialResidual k b s i : ℝ) : ℂ) := by
  let u := fullRadialSample s k b bg.strength.1 hk fine
  have h := raw_radial_residual_matches_samples bg n u k b i rfl (fun _ => rfl)
  unfold scalarTrialDefect
  simp only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply, Complex.real_smul]
  exact h

/-- The exact spatial residual of a full packet in the native matter
row tends to zero after division by the binding scale. The result
holds at any background layer and for either admissible radial shape. -/
theorem full_native_scalar_residual_limit (s : ℕ → ℝ) (bg : ∀ n, PacketSource (s n))
    (mesh : Tendsto s atTop (𝓝 0)) (k b : ℝ)
    (mode : Radial.Admissible 12 (38 / (4 * Real.pi)) k b) (fine : ∀ n, k * s n ≤ 1 / 2)
    (layer : ℕ → ℕ) :
    Tendsto (fun n => ‖scalarTrialDefect (bg n) (layer n)
      (fullRadialSample (s n) k b (bg n).strength.1 mode.1 (by linarith [fine n]))
      (trialRate k (s n))‖ / (s n) ^ 2) atTop (𝓝 0) := by
  let err (n : ℕ) := scalarTrialDefect (bg n) (layer n)
    (fullRadialSample (s n) k b (bg n).strength.1 mode.1 (by linarith [fine n])) (trialRate k (s n))
  obtain ⟨sum, lim⟩ := whole_radial_residual_limit s bg mesh k b mode fine
  have squares : Tendsto (fun n => (‖err n‖ / (s n) ^ 2) ^ 2) atTop (𝓝 0) := by
    refine lim.congr fun n => ?_
    let a := s n
    have ha : 0 < a := (bg n).strength.1
    have law (i : CubicSite) :
        Complex.normSq (err n i) = a ^ 4 * ((rawRadialResidual k b a i) ^ 2 / a) := by
      change Complex.normSq
        (scalarTrialDefect (bg n) (layer n)
          (fullRadialSample (s n) k b (bg n).strength.1 mode.1 (by linarith [fine n]))
          (trialRate k (s n)) i) = _
      rw [full_radial_scalar_residual_apply, Complex.normSq_ofReal, ← pow_two]
      change ((a * Real.sqrt a) * rawRadialResidual k b a i) ^ 2 = _
      simp only [mul_pow, Real.sq_sqrt ha.le]
      field_simp [ha.ne']
    change (∑' i : CubicSite, (rawRadialResidual k b a i) ^ 2 / a) = (‖err n‖ / a ^ 2) ^ 2
    rw [div_pow, ← mass_eq]
    simp only [law]
    rw [(sum n).tsum_mul_left]
    simp only [a]
    field_simp [ha.ne']
    apply (eq_div_iff (show s n ≠ 0 from ha.ne')).2
    ring
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp squares
  rw [Real.sqrt_zero] at h
  exact h.congr (fun n => Real.sqrt_sq (div_nonneg (norm_nonneg _) (sq_nonneg _)))

end
end Rydberg.Quiet
