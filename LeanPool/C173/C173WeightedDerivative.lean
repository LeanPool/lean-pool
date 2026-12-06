/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C173.C173StepErrors
public import LeanPool.C173.C173WeightedMixedTaylor

/-! The weighted right derivative from the Brownian and drift increment moment bounds. -/

@[expose] public section

open MeasureTheory ProbabilityTheory MvPolynomial Set Filter
open scoped Topology NNReal

namespace C173

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

/-- The three terms other than `s⋅L` vanish after dividing by `s`.
Here `Z` is the Gaussian increment, `R` is the integrated drift, and `B` gives
the drift coordinates evaluated at the present state. -/
theorem weighted_diffusion_right_derivative {μ : Measure Ω} {A : Ω → ℝ} {X : Ω → ι → ℝ}
    {T δ : ℝ} (hδ : 0 < δ) (p : MvPolynomial ι ℝ) (B : ι → MvPolynomial ι ℝ)
    (Z R : ℝ → Ω → ι → ℝ) (hZ0 : Z 0 = 0) (hR0 : R 0 = 0)
    (hCoefficient : ∀ q : MvPolynomial ι ℝ, Integrable (fun w ↦ A w * eval (X w) q) μ)
    (hFuture : ∀ s ∈ Ioo 0 δ, Integrable (fun w ↦ A w * eval (X w + (Z s w + R s w)) p) μ)
    (hIntegrable : ∀ s ∈ Ioo 0 δ, ∃ v : ℝ≥0, (v : ℝ) = 2 * T * s ∧
      IndepFun (fun w ↦ (A w, X w)) (Z s) μ ∧
      (∀ i, HasLaw (fun w ↦ Z s w i) (gaussianReal 0 v) μ) ∧
      iIndepFun (fun i w ↦ Z s w i) μ ∧
      (∀ i, Integrable (fun w ↦ Z s w i) μ) ∧
      (∀ i j, Integrable (fun w ↦ Z s w i * Z s w j) μ) ∧
      Integrable (fun w ↦ A w * linearTaylor p (X w) (Z s w)) μ ∧
      Integrable (fun w ↦ A w * quadraticTaylor p (X w) (Z s w)) μ ∧
      Integrable (fun w ↦ A w * linearTaylor p (X w)
        (R s w - s • fun i ↦ eval (X w) (B i))) μ ∧
      Integrable (fun w ↦ A w * (quadraticTaylor p (X w) (Z s w + R s w) -
        quadraticTaylor p (X w) (Z s w))) μ ∧
      Integrable (fun w ↦ A w * quadraticRemainder p (X w) (Z s w + R s w)) μ)
    (hLinear : ∃ M L : ℝ, 0 ≤ L ∧
      MemLp (fun w ↦ |A w| * linearTaylorWeight p (X w)) 2 μ ∧
      (∫ w, (|A w| * linearTaylorWeight p (X w)) ^ (2 : ℕ) ∂μ) ≤ M ∧
      ∀ s ∈ Ioo 0 δ,
        MemLp (fun w ↦ R s w - s • fun i ↦ eval (X w) (B i)) 2 μ ∧
        (∫ w, ‖R s w - s • fun i ↦ eval (X w) (B i)‖ ^ (2 : ℕ) ∂μ) ≤ L * s ^ (3 : ℕ))
    (hMixedWeight : ∀ k : ℕ, ∃ a : ℝ, 0 ≤ a ∧
      MemLp (fun w ↦ |A w| * (1 + ‖X w‖) ^ k) 2 μ ∧
      (∫ w, (|A w| * (1 + ‖X w‖) ^ k) ^ (2 : ℕ) ∂μ) ≤ a ^ (2 : ℕ))
    (hMixed : ∃ d z r : ℝ, 0 ≤ d ∧ 0 ≤ z ∧ 0 ≤ r ∧ ∀ s ∈ Ioo 0 δ,
      MemLp (fun w ↦ ‖Z s w + R s w‖) 4 μ ∧
      MemLp (fun w ↦ ‖Z s w‖) 4 μ ∧ MemLp (fun w ↦ ‖R s w‖) 4 μ ∧
      (∫ w, ‖Z s w + R s w‖ ^ (4 : ℕ) ∂μ) ≤ d ^ (4 : ℕ) * s ^ (2 : ℕ) ∧
      (∫ w, ‖Z s w‖ ^ (4 : ℕ) ∂μ) ≤ z ^ (4 : ℕ) * s ^ (2 : ℕ) ∧
      (∫ w, ‖R s w‖ ^ (4 : ℕ) ∂μ) ≤ r ^ (4 : ℕ) * s ^ (4 : ℕ))
    (hCubic : ∀ k : ℕ, ∃ M F : ℝ, 0 ≤ F ∧ ∀ s ∈ Ioo 0 δ,
      MemLp (fun w ↦ |A w| * (1 + ‖X w‖ + ‖Z s w + R s w‖) ^ k) 2 μ ∧
      MemLp (fun w ↦ ‖Z s w + R s w‖ ^ (3 : ℕ)) 2 μ ∧
      (∫ w, (|A w| * (1 + ‖X w‖ + ‖Z s w + R s w‖) ^ k) ^ (2 : ℕ) ∂μ) ≤ M ∧
      (∫ w, ‖Z s w + R s w‖ ^ (6 : ℕ) ∂μ) ≤ F * s ^ (3 : ℕ)) :
    HasDerivWithinAt (fun s ↦ ∫ w, A w * eval (X w + (Z s w + R s w)) p ∂μ)
      (∫ w, A w * eval (X w) (diffusionPolynomial T B p) ∂μ) (Ici 0) 0 := by
  obtain ⟨M₁, L, hL, hA₁, hM₁, hstep₁⟩ := hLinear
  obtain ⟨C₂, hC₂, k₂, hbound₂⟩ := weighted_quadraticTaylor_add_sub_time_le (Ω := Ω) p
  obtain ⟨a, ha, hA₂, hMa⟩ := hMixedWeight k₂
  obtain ⟨d, z, r, hd, hz, hr, hstep₂⟩ := hMixed
  obtain ⟨C₃, hC₃, k₃, hbound₃⟩ := weighted_quadraticRemainder_time_le (Ω := Ω) p
  obtain ⟨M₃, F, hF, hstep₃⟩ := hCubic k₃
  let Lerr (s : ℝ) := ∫ w, A w * linearTaylor p (X w)
    (R s w - s • fun i ↦ eval (X w) (B i)) ∂μ
  let Qerr (s : ℝ) := ∫ w, A w * (quadraticTaylor p (X w) (Z s w + R s w) -
    quadraticTaylor p (X w) (Z s w)) ∂μ
  let Terr (s : ℝ) := ∫ w, A w * quadraticRemainder p (X w) (Z s w + R s w) ∂μ
  have hI : ∀ᶠ s in 𝓝[Ici (0 : ℝ)] 0, s ∈ Ico 0 δ := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with s h₀ h₁
    exact ⟨h₀, h₁⟩
  have h0 (s : ℝ) (hs : s = 0) : Lerr s = 0 ∧ Qerr s = 0 ∧ Terr s = 0 := by
    subst s
    simp [Lerr, Qerr, Terr, hZ0, hR0, linearTaylor, quadraticRemainder]
  refine rightDerivative_of_weighted_step (e₁ := Lerr) (e₂ := Qerr) (e₃ := Terr)
    (C₁ := Real.sqrt M₁ * Real.sqrt L) (C₂ := C₂ * a * (d + z) * r)
    (C₃ := C₃ * Real.sqrt M₃ * Real.sqrt F) ?_ ?_ ?_ ?_
  · filter_upwards [hI] with s hs
    rcases eq_or_lt_of_le hs.1 with h | h
    · subst s
      simp [(h0 0 rfl).1, (h0 0 rfl).2.1, (h0 0 rfl).2.2]
    · obtain ⟨v, hv, hp, hl, hi, hZ, hZZ, hL, hQ, hF, hM, hT⟩ := hIntegrable s ⟨h, hs.2⟩
      have hE := weighted_diffusion_step hv p B (Eventually.of_forall fun _ ↦ rfl)
        hp hl hi hCoefficient hZ hZZ hL hQ hF hM hT
      simp_rw [mul_sub] at hE
      rw [integral_sub (hFuture s ⟨h, hs.2⟩) (hCoefficient p)] at hE
      simpa only [Lerr, Qerr, Terr, hZ0, hR0, Pi.zero_apply, add_zero, mul_sub] using hE
  · filter_upwards [hI] with s hs
    rcases eq_or_lt_of_le hs.1 with h | h
    · subst s
      simp [(h0 0 rfl).1]
    · obtain ⟨hD, hDq⟩ := hstep₁ s ⟨h, hs.2⟩
      simpa only [Lerr, Real.norm_of_nonneg hs.1, mul_assoc, mul_comm s (Real.sqrt s)] using
        weighted_linearTaylor_time_le p hA₁ hD hs.1 hL hM₁ hDq
  · filter_upwards [hI] with s hs
    rcases eq_or_lt_of_le hs.1 with h | h
    · subst s
      simp [(h0 0 rfl).2.1]
    · obtain ⟨hD, hZ, hR, hDq, hZq, hRq⟩ := hstep₂ s ⟨h, hs.2⟩
      simpa only [Qerr, Real.norm_of_nonneg hs.1, mul_assoc, mul_comm s (Real.sqrt s)] using
        hbound₂ hA₂ hD hZ hR hs.1 ha hd hz hr hMa hDq hZq hRq
  · filter_upwards [hI] with s hs
    rcases eq_or_lt_of_le hs.1 with h | h
    · subst s
      simp [(h0 0 rfl).2.2]
    · obtain ⟨hA, hD, hMq, hFq⟩ := hstep₃ s ⟨h, hs.2⟩
      simpa only [Terr, Real.norm_of_nonneg hs.1, mul_assoc, mul_comm s (Real.sqrt s)] using
        hbound₃ hA hD hs.1 hF hMq hFq

end C173
