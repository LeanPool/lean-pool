/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C173.C173DerivativeInputs

/-! The physical covariance and norm moments discharge the weighted generator inputs. -/

@[expose] public section

open MeasureTheory ProbabilityTheory MvPolynomial Set
open scoped NNReal

namespace C173

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω}

/-- A finite increment has moments bounded by the indicated power of the elapsed time. -/
def IncrementMomentScale (μ : Measure Ω) (δ α : ℝ) (F : ℝ → Ω → ι → ℝ) : Prop :=
  ∀ q : ℝ, 1 ≤ q → ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Ioo 0 δ,
    Integrable (fun w ↦ ‖F s w‖ ^ q) μ ∧
      (∫ w, ‖F s w‖ ^ q ∂μ) ≤ C * s ^ (α * q)

private theorem incrementNorm_nat [IsFiniteMeasure μ] {δ α : ℝ} {F : ℝ → Ω → ι → ℝ}
    (h : IncrementMomentScale μ δ α F) {s : ℝ} (hs : s ∈ Ioo 0 δ) (q : ℕ) :
    Integrable (fun w ↦ ‖F s w‖ ^ q) μ := by
  cases q with
  | zero => simp
  | succ q =>
    have hq : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le q)
    obtain ⟨_, _, hh⟩ := h ((q + 1 : ℕ) : ℝ) hq
    have hi := (hh s hs).1
    simpa only [← Nat.cast_succ, Real.rpow_natCast] using hi

/-- The stochastic derivative follows from the state, noise, drift,
and frozen drift moment scales. -/
theorem weightedDerivative_from_increment_moments [IsProbabilityMeasure μ]
    {X : Ω → ι → ℝ} {A : Ω → ℝ} {T δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (p : MvPolynomial ι ℝ) (B : ι → MvPolynomial ι ℝ)
    (Z R : ℝ → Ω → ι → ℝ) (hZ0 : Z 0 = 0) (hR0 : R 0 = 0)
    (hA : HasAllMoments μ A) (hX : AEStronglyMeasurable X μ)
    (hXnorm : ∀ q : ℝ, 1 ≤ q → Integrable (fun w ↦ ‖X w‖ ^ q) μ)
    (hZmeas : ∀ s ∈ Ioo 0 δ, AEStronglyMeasurable (Z s) μ)
    (hRmeas : ∀ s ∈ Ioo 0 δ, AEStronglyMeasurable (R s) μ)
    (hNoise : ∀ s ∈ Ioo 0 δ, ∃ v : ℝ≥0, (v : ℝ) = 2 * T * s ∧
      IndepFun (fun w ↦ (A w, X w)) (Z s) μ ∧
      (∀ i, HasLaw (fun w ↦ Z s w i) (gaussianReal 0 v) μ) ∧ iIndepFun (fun i w ↦ Z s w i) μ)
    (hZm : IncrementMomentScale μ δ (1 / 2) Z)
    (hRm : IncrementMomentScale μ δ 1 R)
    (hDm : IncrementMomentScale μ δ (1 / 2) (fun s w ↦ Z s w + R s w))
    (hFreeze : ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ Ioo 0 δ,
      Integrable (fun w ↦ ‖R s w - s • fun i ↦ eval (X w) (B i)‖ ^ (2 : ℕ)) μ ∧
      (∫ w, ‖R s w - s • fun i ↦ eval (X w) (B i)‖ ^ (2 : ℕ) ∂μ) ≤ L * s ^ (3 : ℕ)) :
    HasDerivWithinAt (fun s ↦ ∫ w, A w * eval (X w + (Z s w + R s w)) p ∂μ)
      (∫ w, A w * eval (X w) (diffusionPolynomial T B p) ∂μ) (Ici 0) 0 := by
  let D (s : ℝ) (w : Ω) := Z s w + R s w
  have hDmeas (s : ℝ) (hs : s ∈ Ioo 0 δ) : AEStronglyMeasurable (D s) μ :=
    (hZmeas s hs).add (hRmeas s hs)
  have hBase (i : ι) : HasAllMoments μ (fun w ↦ X w i) := by
    apply allMoments_coord hX
    intro q
    cases q with
    | zero => simp
    | succ q =>
      have hq : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le q)
      have hi := hXnorm ((q + 1 : ℕ) : ℝ) hq
      simpa only [← Nat.cast_succ, Real.rpow_natCast] using hi
  have hZc (s : ℝ) (hs : s ∈ Ioo 0 δ) (i : ι) : HasAllMoments μ (fun w ↦ Z s w i) :=
    allMoments_coord (hZmeas s hs) (incrementNorm_nat hZm hs) i
  have hRc (s : ℝ) (hs : s ∈ Ioo 0 δ) (i : ι) : HasAllMoments μ (fun w ↦ R s w i) :=
    allMoments_coord (hRmeas s hs) (incrementNorm_nat hRm hs) i
  have hDc (s : ℝ) (hs : s ∈ Ioo 0 δ) (i : ι) : HasAllMoments μ (fun w ↦ D s w i) :=
    (hZc s hs i).add (hRc s hs i)
  have hFmeas (s : ℝ) (hs : s ∈ Ioo 0 δ) :
      AEStronglyMeasurable (fun w ↦ R s w - s • fun i ↦ eval (X w) (B i)) μ := by
    refine (hRmeas s hs).sub ?_
    apply AEMeasurable.aestronglyMeasurable
    apply AEMeasurable.of_eval
    intro i
    exact (allMoments_polynomial_eval hBase (B i)).1.aemeasurable.const_mul _
  have hA4 : Integrable (fun w ↦ |A w| ^ (2 * (2 : ℝ))) μ := by
    have h4 : (2 * (2 : ℝ)) = ((4 : ℕ) : ℝ) := by norm_num
    simpa only [h4, Real.rpow_natCast, Real.norm_eq_abs] using hA.2 4
  let X₀ (_ : Ioo (0 : ℝ) δ) := X
  let D₀ (s : Ioo (0 : ℝ) δ) := D s
  have hXR : UniformRadiusMoments μ X₀ := by
    apply uniformRadiusMoments_of_normMoments (fun _ ↦ hX)
    intro q hq
    let M := ∫ w, ‖X w‖ ^ q ∂μ
    exact ⟨M, integral_nonneg (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      fun _ ↦ ⟨hXnorm q hq, le_rfl⟩⟩
  have hDR : UniformRadiusMoments μ D₀ := by
    apply uniformRadiusMoments_of_normMoments (Y := D₀) (fun s ↦ hDmeas s s.property)
    intro q hq
    obtain ⟨C, hC, hh⟩ := hDm q hq
    refine ⟨C, hC, fun s ↦ ⟨(hh s s.property).1, (hh s s.property).2.trans ?_⟩⟩
    conv_rhs => rw [← mul_one C]
    apply mul_le_mul_of_nonneg_left _ hC
    exact Real.rpow_le_one s.property.1.le (s.property.2.le.trans hδ₁) (by linarith)
  refine weighted_diffusion_right_derivative hδ p B Z R hZ0 hR0 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun q ↦ (hA.mul (allMoments_polynomial_eval hBase q)).integrable
  · intro s hs
    have hXD (i : ι) : HasAllMoments μ (fun w ↦ (X w + D s w) i) := (hBase i).add (hDc s hs i)
    exact (hA.mul (allMoments_polynomial_eval hXD p)).integrable
  · intro s hs
    obtain ⟨v, hv, hp, hl, hii⟩ := hNoise s hs
    have hFreezeC (i : ι) : HasAllMoments μ
        (fun w ↦ (R s w - s • fun j ↦ eval (X w) (B j)) i) :=
      (hRc s hs i).sub ((HasAllMoments.const s).mul (allMoments_polynomial_eval hBase (B i)))
    exact ⟨v, hv, hp, hl, hii, fun i ↦ (hZc s hs i).integrable,
      fun i j ↦ ((hZc s hs i).mul (hZc s hs j)).integrable,
      (hA.mul (allMoments_linearTaylor hBase (hZc s hs) p)).integrable,
      (hA.mul (allMoments_quadraticTaylor hBase (hZc s hs) p)).integrable,
      (hA.mul (allMoments_linearTaylor hBase hFreezeC p)).integrable,
      (hA.mul ((allMoments_quadraticTaylor hBase (hDc s hs) p).sub
        (allMoments_quadraticTaylor hBase (hZc s hs) p))).integrable,
      (hA.mul (allMoments_quadraticRemainder hBase (hDc s hs) p)).integrable⟩
  · obtain ⟨L, hL, hE⟩ := hFreeze
    let F (w : Ω) := |A w| * linearTaylorWeight p (X w)
    let M := ∫ w, F w ^ (2 : ℕ) ∂μ
    exact ⟨M, L, hL, linearTaylorWeight_memLp_two hA hBase p, le_rfl, fun s hs ↦
      ⟨memLp_nat_of_norm_power (q := 2) (by decide) (hFmeas s hs) (hE s hs).1, (hE s hs).2⟩⟩
  · intro k
    let u : Ioo (0 : ℝ) δ := ⟨δ / 2, by constructor <;> linarith⟩
    obtain ⟨M, hM, hW⟩ := weightedState_memLp_two hA.1 hA4 (fun _ ↦ hX) hXR k
    exact ⟨√M, Real.sqrt_nonneg _, (hW u).1, by rw [Real.sq_sqrt hM]; exact (hW u).2.2⟩
  · obtain ⟨D₄, hD₄, hDD⟩ := hDm 4 (by norm_num)
    obtain ⟨Z₄, hZ₄, hZZ⟩ := hZm 4 (by norm_num)
    obtain ⟨R₄, hR₄, hRR⟩ := hRm 4 (by norm_num)
    refine ⟨√(√D₄), √(√Z₄), √(√R₄), Real.sqrt_nonneg _, Real.sqrt_nonneg _, Real.sqrt_nonneg _,
      fun s hs ↦ ?_⟩
    refine ⟨(memLp_nat_of_norm_power (q := 4) (by decide) (hDmeas s hs)
      (incrementNorm_nat hDm hs 4)).norm,
      (memLp_nat_of_norm_power (q := 4) (by decide) (hZmeas s hs)
        (incrementNorm_nat hZm hs 4)).norm,
      (memLp_nat_of_norm_power (q := 4) (by decide) (hRmeas s hs)
        (incrementNorm_nat hRm hs 4)).norm,
      ?_, ?_, ?_⟩
    · rw [sqrt_sqrt_pow_four hD₄]
      convert (hDD s hs).2 using 1 <;> norm_num
    · rw [sqrt_sqrt_pow_four hZ₄]
      convert (hZZ s hs).2 using 1 <;> norm_num
    · rw [sqrt_sqrt_pow_four hR₄]
      convert (hRR s hs).2 using 1 <;> norm_num
  · intro k
    obtain ⟨M, _, hW⟩ := weightedStateIncrement_memLp_two (X := X₀) (D := D₀) hA.1 hA4
      (fun _ ↦ hX) (fun s ↦ hDmeas s s.property) hXR hDR k
    obtain ⟨F, hF, hDD⟩ := hDm 6 (by norm_num)
    refine ⟨M, F, hF, fun s hs ↦ ⟨(hW ⟨s, hs⟩).1,
      memLp_two_norm_cubed (hDmeas s hs) (incrementNorm_nat hDm hs 6), (hW ⟨s, hs⟩).2.2, ?_⟩⟩
    convert (hDD s hs).2 using 1 <;> norm_num

end C173
