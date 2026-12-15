/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C173.C173StepAssembly

/-! Integrability of the finite products in the weighted observation derivatives. -/

@[expose] public section

open MeasureTheory MvPolynomial Filter

namespace C173

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- A real random variable has all finite integer moments. -/
def HasAllMoments (μ : Measure Ω) (f : Ω → ℝ) : Prop :=
  AEStronglyMeasurable f μ ∧ ∀ n : ℕ, Integrable (fun w ↦ ‖f w‖ ^ n) μ

namespace HasAllMoments

theorem const (c : ℝ) : HasAllMoments μ (fun _ ↦ c) :=
  ⟨aestronglyMeasurable_const, fun _ ↦ integrable_const _⟩

omit [IsFiniteMeasure μ] in
theorem integrable {f : Ω → ℝ} (hf : HasAllMoments μ f) : Integrable f μ :=
  (integrable_norm_iff hf.1).mp (by simpa only [pow_one] using hf.2 1)

omit [IsFiniteMeasure μ] in
theorem neg {f : Ω → ℝ} (hf : HasAllMoments μ f) : HasAllMoments μ (fun w ↦ -f w) :=
  ⟨hf.1.neg, fun n ↦ by simpa only [norm_neg] using hf.2 n⟩

theorem add {f g : Ω → ℝ} (hf : HasAllMoments μ f) (hg : HasAllMoments μ g) :
    HasAllMoments μ (fun w ↦ f w + g w) := by
  refine ⟨hf.1.add hg.1, fun n ↦ ?_⟩
  cases n with
  | zero => simp
  | succ n =>
    have hne : ∀ᵐ w ∂μ, 0 ≤ ‖f w + g w‖ ∧ 0 ≤ ‖f w‖ ∧ 0 ≤ ‖g w‖ ∧ 0 ≤ (0 : ℝ) :=
      Eventually.of_forall fun _ ↦ ⟨norm_nonneg _, norm_nonneg _, norm_nonneg _, le_rfl⟩
    have hb : ∀ᵐ w ∂μ, ‖f w + g w‖ ≤ 2 * ‖f w‖ + 2 * ‖g w‖ + 2 * (0 : ℝ) :=
      Eventually.of_forall fun w ↦ by
        linarith [norm_add_le (f w) (g w), norm_nonneg (f w), norm_nonneg (g w)]
    have hq : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    have hzero : Integrable (fun _ : Ω ↦ (0 : ℝ) ^ ((n + 1 : ℕ) : ℝ)) μ := integrable_const _
    have hfi : Integrable (fun w ↦ ‖f w‖ ^ ((n + 1 : ℕ) : ℝ)) μ := by
      simpa only [Real.rpow_natCast] using hf.2 (n + 1)
    have hgi : Integrable (fun w ↦ ‖g w‖ ^ ((n + 1 : ℕ) : ℝ)) μ := by
      simpa only [Real.rpow_natCast] using hg.2 (n + 1)
    simpa only [Real.rpow_natCast, Pi.add_apply] using
      (stateEnergy_moment_of_majorization hq (hf.1.add hg.1).norm hne hb hfi hgi hzero).1

theorem sub {f g : Ω → ℝ} (hf : HasAllMoments μ f) (hg : HasAllMoments μ g) :
    HasAllMoments μ (fun w ↦ f w - g w) := by simpa only [sub_eq_add_neg] using hf.add hg.neg

omit [IsFiniteMeasure μ] in
theorem mul {f g : Ω → ℝ} (hf : HasAllMoments μ f) (hg : HasAllMoments μ g) :
    HasAllMoments μ (fun w ↦ f w * g w) := by
  refine ⟨hf.1.mul hg.1, fun n ↦ ?_⟩
  refine ((hf.2 (n * 2)).add (hg.2 (n * 2))).mono'
    ((continuous_pow n).comp_aestronglyMeasurable (hf.1.mul hg.1).norm) ?_
  apply Eventually.of_forall
  intro w
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _), norm_mul, mul_pow,
    Pi.add_apply, pow_mul, pow_mul]
  nlinarith [sq_nonneg (‖f w‖ ^ n - ‖g w‖ ^ n)]

theorem finsetSum {α : Type*} (s : Finset α) (f : α → Ω → ℝ)
    (hf : ∀ i ∈ s, HasAllMoments μ (f i)) : HasAllMoments μ (fun w ↦ ∑ i ∈ s, f i w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (const (μ := μ) 0)
  | insert i s his ih =>
    simp only [Finset.sum_insert his]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

theorem pow {f : Ω → ℝ} (hf : HasAllMoments μ f) (n : ℕ) :
    HasAllMoments μ (fun w ↦ f w ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using const (μ := μ) 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

omit [IsFiniteMeasure μ] in
theorem abs {f : Ω → ℝ} (hf : HasAllMoments μ f) : HasAllMoments μ (fun w ↦ |f w|) :=
  ⟨continuous_abs.comp_aestronglyMeasurable hf.1,
    fun n ↦ by simpa only [Real.norm_eq_abs, abs_abs] using hf.2 n⟩

end HasAllMoments

variable {ι : Type*} [Fintype ι]

omit [IsFiniteMeasure μ] in
/-- The coordinates inherit the finite norm moments. -/
theorem allMoments_coord {X : Ω → ι → ℝ} (hX : AEStronglyMeasurable X μ)
    (hR : ∀ q : ℕ, Integrable (fun w ↦ ‖X w‖ ^ q) μ) (i : ι) :
    HasAllMoments μ (fun w ↦ X w i) := by
  have hi := (continuous_apply i).comp_aestronglyMeasurable hX
  refine ⟨hi, fun q ↦ (hR q).mono' ((continuous_pow q).comp_aestronglyMeasurable hi.norm) ?_⟩
  exact Eventually.of_forall fun w ↦ by
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (X w) i) q

omit [Fintype ι] in
/-- Finite polynomial combinations preserve finite moments. -/
theorem allMoments_polynomial_eval {X : Ω → ι → ℝ}
    (hX : ∀ i, HasAllMoments μ (fun w ↦ X w i)) (p : MvPolynomial ι ℝ) :
    HasAllMoments μ (fun w ↦ eval (X w) p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simpa only [eval_C] using HasAllMoments.const (μ := μ) r
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp => simpa only [map_mul, eval_X] using hp.mul (hX i)

theorem allMoments_linearTaylor {X D : Ω → ι → ℝ}
    (hX : ∀ i, HasAllMoments μ (fun w ↦ X w i))
    (hD : ∀ i, HasAllMoments μ (fun w ↦ D w i)) (p : MvPolynomial ι ℝ) :
    HasAllMoments μ (fun w ↦ linearTaylor p (X w) (D w)) := by
  apply HasAllMoments.finsetSum Finset.univ
  intro i _
  exact (allMoments_polynomial_eval hX (pderiv i p)).mul (hD i)

theorem allMoments_quadraticTaylor {X D : Ω → ι → ℝ}
    (hX : ∀ i, HasAllMoments μ (fun w ↦ X w i))
    (hD : ∀ i, HasAllMoments μ (fun w ↦ D w i)) (p : MvPolynomial ι ℝ) :
    HasAllMoments μ (fun w ↦ quadraticTaylor p (X w) (D w)) := by
  apply (HasAllMoments.const (μ := μ) (1 / 2)).mul
  apply HasAllMoments.finsetSum Finset.univ
  intro i _
  apply HasAllMoments.finsetSum Finset.univ
  intro j _
  exact ((allMoments_polynomial_eval hX (pderiv i (pderiv j p))).mul (hD i)).mul (hD j)

theorem allMoments_quadraticRemainder {X D : Ω → ι → ℝ}
    (hX : ∀ i, HasAllMoments μ (fun w ↦ X w i))
    (hD : ∀ i, HasAllMoments μ (fun w ↦ D w i)) (p : MvPolynomial ι ℝ) :
    HasAllMoments μ (fun w ↦ quadraticRemainder p (X w) (D w)) := by
  have hXD (i : ι) : HasAllMoments μ (fun w ↦ (X w + D w) i) := (hX i).add (hD i)
  exact (((allMoments_polynomial_eval hXD p).sub (allMoments_polynomial_eval hX p)).sub
    (allMoments_linearTaylor hX hD p)).sub (allMoments_quadraticTaylor hX hD p)

end C173
