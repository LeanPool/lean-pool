/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Dynamics.BirkhoffSum.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Garsia's maximal ergodic lemma

Let `T` preserve the measure `μ` and let `f` be a measurable integrable real function. The maximal
ergodic lemma says that the integral of `f` over the set of points where some Birkhoff sum of `f`
is positive is nonnegative:
`0 ≤ ∫ x in {x | ∃ n, 0 < birkhoffSum T f n x}, f x ∂μ`.

We follow Garsia's proof. The running maxima `M n = max_{k ≤ n} birkhoffSum T f k` (with
`birkhoffSum T f 0 = 0`) satisfy the recursion `M (n + 1) = max 0 (f + M n ∘ T)`, hence
`M n - M n ∘ T ≤ f` on `{0 < M n}`. Integrating over this set and using `∫ M n ∘ T = ∫ M n`
gives `0 ≤ ∫ x in {0 < M n}, f`, and the sets `{0 < M n}` increase to the set above.

## Main statements

* `AhlbergHoffman.maxBirkhoffSum`: the running maximum of the Birkhoff sums.
* `AhlbergHoffman.setIntegral_nonneg_of_maxBirkhoffSum_pos`: Garsia's inequality for fixed `n`.
* `AhlbergHoffman.setIntegral_setOf_exists_birkhoffSum_pos_nonneg`: the maximal ergodic lemma.
-/

public section

namespace AhlbergHoffman

open MeasureTheory Filter Topology Set

variable {α : Type*} {T : α → α} {f : α → ℝ}

/-- The running maximum `max_{k ≤ n} birkhoffSum T f k x` of the Birkhoff sums of `f`, defined by
the recursion `M 0 = 0` and `M (n + 1) x = max 0 (f x + M n (T x))`. -/
@[expose] noncomputable def maxBirkhoffSum (T : α → α) (f : α → ℝ) : ℕ → α → ℝ
  | 0 => fun _ ↦ 0
  | n + 1 => fun x ↦ max 0 (f x + maxBirkhoffSum T f n (T x))

@[simp]
theorem maxBirkhoffSum_zero (x : α) : maxBirkhoffSum T f 0 x = 0 := rfl

theorem maxBirkhoffSum_succ (n : ℕ) (x : α) :
    maxBirkhoffSum T f (n + 1) x = max 0 (f x + maxBirkhoffSum T f n (T x)) := rfl

theorem maxBirkhoffSum_nonneg (n : ℕ) (x : α) : 0 ≤ maxBirkhoffSum T f n x := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_max_left _ _

/-- Every Birkhoff sum of length at most `n` is bounded by the running maximum. -/
theorem birkhoffSum_le_maxBirkhoffSum {k n : ℕ} (hkn : k ≤ n) (x : α) :
    birkhoffSum T f k x ≤ maxBirkhoffSum T f n x := by
  induction n generalizing k x with
  | zero =>
    obtain rfl : k = 0 := Nat.le_zero.mp hkn
    simp
  | succ n ih =>
    cases k with
    | zero => simpa using maxBirkhoffSum_nonneg (T := T) (f := f) (n + 1) x
    | succ k =>
      rw [birkhoffSum_succ_apply', maxBirkhoffSum_succ]
      exact le_max_of_le_right (by linarith [ih (Nat.succ_le_succ_iff.mp hkn) (T x)])

/-- The running maximum is attained by one of the Birkhoff sums. -/
theorem exists_maxBirkhoffSum_eq (n : ℕ) (x : α) :
    ∃ k ≤ n, maxBirkhoffSum T f n x = birkhoffSum T f k x := by
  induction n generalizing x with
  | zero => exact ⟨0, le_rfl, by simp⟩
  | succ n ih =>
    obtain ⟨k, hk, hx⟩ := ih (T x)
    rw [maxBirkhoffSum_succ, hx]
    rcases le_total 0 (f x + birkhoffSum T f k (T x)) with h | h
    · exact ⟨k + 1, Nat.succ_le_succ hk, by rw [max_eq_right h, birkhoffSum_succ_apply']⟩
    · exact ⟨0, Nat.zero_le _, by rw [max_eq_left h, birkhoffSum_zero_apply]⟩

theorem maxBirkhoffSum_le_succ (n : ℕ) (x : α) :
    maxBirkhoffSum T f n x ≤ maxBirkhoffSum T f (n + 1) x := by
  obtain ⟨k, hk, hx⟩ := exists_maxBirkhoffSum_eq (T := T) (f := f) n x
  rw [hx]
  exact birkhoffSum_le_maxBirkhoffSum (hk.trans n.le_succ) x

theorem monotone_maxBirkhoffSum (x : α) : Monotone fun n ↦ maxBirkhoffSum T f n x :=
  monotone_nat_of_le_succ fun n ↦ maxBirkhoffSum_le_succ n x

theorem maxBirkhoffSum_le_birkhoffSum_abs (n : ℕ) (x : α) :
    maxBirkhoffSum T f n x ≤ birkhoffSum T (fun y ↦ |f y|) n x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [maxBirkhoffSum_succ, birkhoffSum_succ_apply']
    have h0 : 0 ≤ birkhoffSum T (fun y ↦ |f y|) n (T x) :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    exact max_le (add_nonneg (abs_nonneg _) h0) (by linarith [ih (T x), le_abs_self (f x)])

/-- Garsia's pointwise inequality: `M n - M n ∘ T ≤ f` where `M n` is positive. -/
theorem maxBirkhoffSum_sub_le {n : ℕ} {x : α} (hx : 0 < maxBirkhoffSum T f n x) :
    maxBirkhoffSum T f n x - maxBirkhoffSum T f n (T x) ≤ f x := by
  cases n with
  | zero => simp at hx
  | succ n =>
    have hpos : 0 < f x + maxBirkhoffSum T f n (T x) := by
      rw [maxBirkhoffSum_succ] at hx
      rcases lt_max_iff.mp hx with h | h
      · exact absurd h (lt_irrefl 0)
      · exact h
    rw [maxBirkhoffSum_succ, max_eq_right hpos.le]
    linarith [maxBirkhoffSum_le_succ (T := T) (f := f) n (T x)]

variable [MeasurableSpace α] {μ : Measure α}

theorem measurable_birkhoffSum (hT : Measurable T) (hf : Measurable f) (n : ℕ) :
    Measurable (birkhoffSum T f n) :=
  Finset.measurable_sum _ fun k _ ↦ hf.comp (hT.iterate k)

theorem integrable_birkhoffSum (hT : MeasurePreserving T μ μ) (hf : Integrable f μ) (n : ℕ) :
    Integrable (birkhoffSum T f n) μ :=
  integrable_finsetSum _ fun k _ ↦ (hT.iterate k).integrable_comp_of_integrable hf

theorem measurable_maxBirkhoffSum (hT : Measurable T) (hf : Measurable f) (n : ℕ) :
    Measurable (maxBirkhoffSum T f n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact measurable_const.max (hf.add (ih.comp hT))

theorem integrable_maxBirkhoffSum (hT : MeasurePreserving T μ μ) (hfm : Measurable f)
    (hf : Integrable f μ) (n : ℕ) : Integrable (maxBirkhoffSum T f n) μ :=
  (integrable_birkhoffSum hT hf.abs n).mono'
    (measurable_maxBirkhoffSum hT.measurable hfm n).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (maxBirkhoffSum_nonneg n x)]
      exact maxBirkhoffSum_le_birkhoffSum_abs n x)

/-- Garsia's inequality: the integral of `f` over `{0 < M n}` is nonnegative. -/
theorem setIntegral_nonneg_of_maxBirkhoffSum_pos (hT : MeasurePreserving T μ μ)
    (hfm : Measurable f) (hf : Integrable f μ) (n : ℕ) :
    0 ≤ ∫ x in {x | 0 < maxBirkhoffSum T f n x}, f x ∂μ := by
  have hMm := measurable_maxBirkhoffSum hT.measurable hfm n
  have hMi := integrable_maxBirkhoffSum hT hfm hf n
  have hMTi : Integrable (fun x ↦ maxBirkhoffSum T f n (T x)) μ :=
    hT.integrable_comp_of_integrable hMi
  have hP : MeasurableSet {x | 0 < maxBirkhoffSum T f n x} :=
    measurableSet_lt measurable_const hMm
  have h1 : ∫ x in {x | 0 < maxBirkhoffSum T f n x},
        (maxBirkhoffSum T f n x - maxBirkhoffSum T f n (T x)) ∂μ ≤
      ∫ x in {x | 0 < maxBirkhoffSum T f n x}, f x ∂μ :=
    setIntegral_mono_on (hMi.sub hMTi).integrableOn hf.integrableOn hP
      fun x hx ↦ maxBirkhoffSum_sub_le hx
  have h2 : ∫ x in {x | 0 < maxBirkhoffSum T f n x}, maxBirkhoffSum T f n x ∂μ =
      ∫ x, maxBirkhoffSum T f n x ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
      le_antisymm (not_lt.mp hx) (maxBirkhoffSum_nonneg n x)
  have h3 : ∫ x in {x | 0 < maxBirkhoffSum T f n x}, maxBirkhoffSum T f n (T x) ∂μ ≤
      ∫ x, maxBirkhoffSum T f n (T x) ∂μ :=
    setIntegral_le_integral hMTi (ae_of_all _ fun x ↦ maxBirkhoffSum_nonneg n (T x))
  have h4 : ∫ x, maxBirkhoffSum T f n (T x) ∂μ = ∫ x, maxBirkhoffSum T f n x ∂μ := by
    rw [← integral_map hT.measurable.aemeasurable
      (by rw [hT.map_eq]; exact hMm.aestronglyMeasurable), hT.map_eq]
  rw [integral_sub hMi.integrableOn hMTi.integrableOn, h2] at h1
  linarith

/-- **Maximal ergodic lemma.** For a measure-preserving `T` and a measurable integrable `f`, the
integral of `f` over the set where some Birkhoff sum of `f` is positive is nonnegative. -/
theorem setIntegral_setOf_exists_birkhoffSum_pos_nonneg (hT : MeasurePreserving T μ μ)
    (hfm : Measurable f) (hf : Integrable f μ) :
    0 ≤ ∫ x in {x | ∃ n, 0 < birkhoffSum T f n x}, f x ∂μ := by
  have hU : {x | ∃ n, 0 < birkhoffSum T f n x} = ⋃ n, {x | 0 < maxBirkhoffSum T f n x} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n, lt_of_lt_of_le hn (birkhoffSum_le_maxBirkhoffSum le_rfl x)⟩
    · rintro ⟨n, hn⟩
      obtain ⟨k, -, hk⟩ := exists_maxBirkhoffSum_eq (T := T) (f := f) n x
      exact ⟨k, by rw [← hk]; exact hn⟩
  have hmono : Monotone fun n ↦ {x | 0 < maxBirkhoffSum T f n x} :=
    fun m n hmn x hx ↦ lt_of_lt_of_le hx (monotone_maxBirkhoffSum x hmn)
  rw [hU]
  exact ge_of_tendsto' (tendsto_setIntegral_of_monotone
    (fun n ↦ measurableSet_lt measurable_const (measurable_maxBirkhoffSum hT.measurable hfm n))
    hmono hf.integrableOn) fun n ↦ setIntegral_nonneg_of_maxBirkhoffSum_pos hT hfm hf n

end AhlbergHoffman
