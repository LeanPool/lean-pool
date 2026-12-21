/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HermiteMultitimeGapLaw

/-! Bounded multiplier estimates for Hermite Gaussian transitions. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal

namespace PathLaws

/-- An absolutely bounded signed multiplier preserves a Gaussian polynomial
    envelope, by `gaussian_transition_masked_overlap_bound` and
    `measurable_gaussian_masked_transition`. -/
theorem gaussian_transition_signed_multiplier_bound (r s x A C : ℝ) (k : ℕ)
    (hr : |r| ≤ 1) (hs : |s| ≤ 1) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (f q : ℝ → ℝ) (hf : Measurable f) (hq : Measurable q)
    (hqC : ∀ y, |q y| ≤ C)
    (hbound : ∀ y, |f y| ≤ A * (1 + |y|) ^ k) :
    Integrable (fun y => f y * q y)
      (gaussianReal (r * x) ⟨s ^ 2, sq_nonneg s⟩) ∧
    Measurable (fun x => ∫ y, f y * q y
      ∂gaussianReal (r * x) ⟨s ^ 2, sq_nonneg s⟩) ∧
    Integrable (fun z : ℝ => (1 + |z|) ^ k) (gaussianReal 0 1) ∧
    |∫ y, f y * q y ∂gaussianReal (r * x) ⟨s ^ 2, sq_nonneg s⟩| ≤
      ((A * C) * (∫ z : ℝ, (1 + |z|) ^ k ∂gaussianReal 0 1)) * (1 + |x|) ^ k := by
  -- Absolute values control signed multipliers by a polynomial envelope.
  have hb (y : ℝ) : |f y * q y| ≤ (A * C) * (1 + |y|) ^ k := by
    rw [abs_mul]
    calc
      _ ≤ (A * (1 + |y|) ^ k) * C :=
        mul_le_mul (hbound y) (hqC y) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  -- The whole-line cutoff estimates supply both guards and the bound.
  have ht := gaussian_transition_masked_overlap_bound r s x (A * C) k hr hs (mul_nonneg hA hC)
    (fun y => f y * q y) (hf.mul hq) Set.univ MeasurableSet.univ hb
  have hm := measurable_gaussian_masked_transition r s (fun y => f y * q y)
    (hf.mul hq) Set.univ MeasurableSet.univ (A * C) k hb
  refine ⟨?_, ?_, ht.2.1, ?_⟩
  · simpa only [integrableOn_univ] using ht.1
  · simpa only [Measure.restrict_univ] using hm.2
  · simpa only [Measure.restrict_univ] using ht.2.2

/-- The signed weighted Gaussian overlap recursion is measurable and retains a
polynomial envelope, by `gaussian_transition_signed_multiplier_bound`. -/
theorem exists_gaussian_signed_multiplier_overlaps (k : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (B : ℝ) (hB : 0 ≤ B) (r s : ℕ → ℝ) (q : ℕ → ℝ → ℝ) (f₀ : ℝ → ℝ)
    (hr : ∀ j, |r j| ≤ 1) (hs : ∀ j, |s j| ≤ 1)
    (hq : ∀ j, Measurable (q j)) (hqB : ∀ j y, |q j y| ≤ B) (hf₀ : Measurable f₀)
    (hbound : ∀ x, |f₀ x| ≤ C * (1 + |x|) ^ k) :
    ∃ f : ℕ → ℝ → ℝ, f 0 = f₀ ∧
      Integrable (fun z : ℝ => (1 + |z|) ^ k) (gaussianReal 0 1) ∧
      (∀ j, Measurable (f j)) ∧
      ∀ j, (∀ x, Integrable (fun y => f j y * q j y)
        (gaussianReal (r j * x) ⟨(s j) ^ 2, sq_nonneg (s j)⟩) ∧
        f (j + 1) x = ∫ y, f j y * q j y
          ∂gaussianReal (r j * x) ⟨(s j) ^ 2, sq_nonneg (s j)⟩) ∧
        ∀ x, |f j x| ≤
          (C * (B * (∫ z : ℝ, (1 + |z|) ^ k ∂gaussianReal 0 1)) ^ j) * (1 + |x|) ^ k := by
  let f : ℕ → ℝ → ℝ := fun j => Nat.rec f₀
    (fun j g x => ∫ y, g y * q j y
      ∂gaussianReal (r j * x) ⟨(s j) ^ 2, sq_nonneg (s j)⟩) j
  let M := ∫ z : ℝ, (1 + |z|) ^ k ∂gaussianReal 0 1
  have hM : 0 ≤ M := integral_nonneg (fun z => by positivity)
  -- Iterate the transition estimate to establish measurable polynomial growth.
  have hh : ∀ j, Measurable (f j) ∧
      ∀ x, |f j x| ≤ (C * (B * M) ^ j) * (1 + |x|) ^ k := by
    intro j
    induction j with
    | zero =>
      exact ⟨hf₀, by simpa only [f, Nat.rec_zero, pow_zero, mul_one] using hbound⟩
    | succ j ih =>
      have hc : 0 ≤ C * (B * M) ^ j := mul_nonneg hC (pow_nonneg (mul_nonneg hB hM) j)
      constructor
      · change Measurable (fun x => ∫ y, f j y * q j y
          ∂gaussianReal (r j * x) ⟨(s j) ^ 2, sq_nonneg (s j)⟩)
        exact (gaussian_transition_signed_multiplier_bound (r j) (s j) 0 (C * (B * M) ^ j) B k
          (hr j) (hs j) hc hB (f j) (q j) ih.1 (hq j) (hqB j) ih.2).2.1
      · intro x
        have ht := gaussian_transition_signed_multiplier_bound (r j) (s j) x (C * (B * M) ^ j) B k
          (hr j) (hs j) hc hB (f j) (q j) ih.1 (hq j) (hqB j) ih.2
        change |∫ y, f j y * q j y
          ∂gaussianReal (r j * x) ⟨(s j) ^ 2, sq_nonneg (s j)⟩| ≤ _
        calc
          _ ≤ (((C * (B * M) ^ j) * B) * M) * (1 + |x|) ^ k := ht.2.2.2
          _ = _ := by rw [pow_succ]; ring
  -- The same estimate supplies integrability at every transition.
  refine ⟨f, rfl, integrable_gaussian_polynomial_envelope _ _ _, fun j => (hh j).1, ?_⟩
  intro j
  refine ⟨?_, (hh j).2⟩
  intro x
  exact ⟨(gaussian_transition_signed_multiplier_bound (r j) (s j) x (C * (B * M) ^ j) B k
    (hr j) (hs j) (mul_nonneg hC (pow_nonneg (mul_nonneg hB hM) j)) hB (f j) (q j)
    (hh j).1 (hq j) (hqB j) (hh j).2).1, rfl⟩


/-- A bounded nonnegative multiplier preserves the Gaussian polynomial envelope,
by `gaussian_transition_masked_overlap_bound` and
`measurable_gaussian_masked_transition`. -/
theorem gaussian_transition_multiplier_bound (r s x C : ℝ) (k : ℕ)
    (hr : |r| ≤ 1) (hs : |s| ≤ 1) (hC : 0 ≤ C)
    (f q : ℝ → ℝ) (hf : Measurable f) (hq : Measurable q)
    (hq0 : ∀ y, 0 ≤ q y) (hq1 : ∀ y, q y ≤ 1)
    (hbound : ∀ y, |f y| ≤ C * (1 + |y|) ^ k) :
    Integrable (fun y => f y * q y)
      (gaussianReal (r * x) ⟨s ^ 2, sq_nonneg s⟩) ∧
    Measurable (fun x => ∫ y, f y * q y
      ∂gaussianReal (r * x) ⟨s ^ 2, sq_nonneg s⟩) ∧
    Integrable (fun z : ℝ => (1 + |z|) ^ k) (gaussianReal 0 1) ∧
    |∫ y, f y * q y ∂gaussianReal (r * x) ⟨s ^ 2, sq_nonneg s⟩| ≤
      (C * (∫ z : ℝ, (1 + |z|) ^ k ∂gaussianReal 0 1)) * (1 + |x|) ^ k := by
  -- The signed estimate at unit multiplier bound recovers the nonnegative case.
  have h := gaussian_transition_signed_multiplier_bound r s x C 1 k hr hs hC
    (by norm_num) f q hf hq (fun y => abs_le.mpr ⟨by linarith [hq0 y], hq1 y⟩) hbound
  simpa only [mul_one, one_mul] using h

/-- The weighted Gaussian overlap recursion is measurable and retains a
polynomial envelope, by `gaussian_transition_multiplier_bound`. -/
theorem exists_gaussian_multiplier_overlaps (k : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (r s : ℕ → ℝ) (q : ℕ → ℝ → ℝ) (f₀ : ℝ → ℝ)
    (hr : ∀ j, |r j| ≤ 1) (hs : ∀ j, |s j| ≤ 1)
    (hq : ∀ j, Measurable (q j)) (hq0 : ∀ j y, 0 ≤ q j y)
    (hq1 : ∀ j y, q j y ≤ 1) (hf₀ : Measurable f₀)
    (hbound : ∀ x, |f₀ x| ≤ C * (1 + |x|) ^ k) :
    ∃ f : ℕ → ℝ → ℝ, f 0 = f₀ ∧
      Integrable (fun z : ℝ => (1 + |z|) ^ k) (gaussianReal 0 1) ∧
      (∀ j, Measurable (f j)) ∧
      ∀ j, (∀ x, Integrable (fun y => f j y * q j y)
        (gaussianReal (r j * x) ⟨(s j) ^ 2, sq_nonneg (s j)⟩) ∧
        f (j + 1) x = ∫ y, f j y * q j y
          ∂gaussianReal (r j * x) ⟨(s j) ^ 2, sq_nonneg (s j)⟩) ∧
        ∀ x, |f j x| ≤
          (C * (∫ z : ℝ, (1 + |z|) ^ k ∂gaussianReal 0 1) ^ j) * (1 + |x|) ^ k := by
  -- The signed recursion at unit multiplier bound has the same history and envelope.
  have hqB (j : ℕ) (y : ℝ) : |q j y| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hq0 j y], hq1 j y⟩
  simpa only [one_mul] using
    (exists_gaussian_signed_multiplier_overlaps k C hC 1 (by norm_num)
      r s q f₀ hr hs hq hqB hf₀ hbound)



/-- Polynomial modes admit weighted Gaussian overlap recursions and integrable
terminal pairings, by `exists_gaussian_signed_multiplier_overlaps` and
`hermitePolynomialMode_polynomial_envelope`. -/
theorem exists_hermite_signed_multiplier_overlaps (n : ℕ) (r : ℕ → ℝ)
    (hr : ∀ j, (r j) ^ 2 < 1) (B : ℝ) (hB : 0 ≤ B) (q : ℕ → ℝ → ℝ)
    (hq : ∀ j, Measurable (q j)) (hqB : ∀ j y, |q j y| ≤ B) :
    ∃ f : ℕ → Fin n → ℝ → ℝ,
      (∀ i, f 0 i = hermitePolynomialMode i) ∧
      (∀ j i, Measurable (f j i)) ∧
      (∀ j i x,
        let v : ℝ≥0 := ⟨1 - (r j) ^ 2, (sub_pos.mpr (hr j)).le⟩
        Integrable (fun y => f j i y * q j y) (gaussianReal (r j * x) v) ∧
        f (j + 1) i x = ∫ y, f j i y * q j y ∂gaussianReal (r j * x) v) ∧
      ∀ j i l, Integrable (fun y => (f j i y * q j y) * hermitePolynomialMode (l : Fin n) y)
        (gaussianReal 0 1) := by
  classical
  let s (j : ℕ) := Real.sqrt (1 - (r j) ^ 2)
  have hsq (j : ℕ) : s j ^ 2 = 1 - (r j) ^ 2 := Real.sq_sqrt (sub_pos.mpr (hr j)).le
  have hr' (j : ℕ) : |r j| ≤ 1 := by
    have h := hr j
    rw [← sq_abs] at h
    nlinarith [abs_nonneg (r j)]
  have hs' (j : ℕ) : |s j| ≤ 1 := by
    have h := hsq j
    rw [← sq_abs] at h
    nlinarith [abs_nonneg (s j), sq_nonneg (r j)]
  -- Construct one scalar recursion for each polynomial mode.
  have hmode (i : Fin n) := hermitePolynomialMode_polynomial_envelope i.val
  choose C k hC hb using fun i => (hmode i).2
  choose g hzero _ hg hstep using fun i =>
    exists_gaussian_signed_multiplier_overlaps (k i) (C i) (hC i) B hB r s q
      (hermitePolynomialMode i.val) hr' hs' hq hqB (hmode i).1 (hb i)
  refine ⟨fun j i => g i j, hzero, fun j i => hg i j, ?_, ?_⟩
  · intro j i x
    -- Recover the conditional variance from the square-root coefficient.
    have hv : (⟨s j ^ 2, sq_nonneg (s j)⟩ : ℝ≥0) =
        ⟨1 - (r j) ^ 2, (sub_pos.mpr (hr j)).le⟩ := Subtype.ext (hsq j)
    simpa only [hv] using (hstep i j).1 x
  · intro j i l
    -- Bound the terminal product by an integrable Gaussian polynomial envelope.
    let A := C i * (B * (∫ z : ℝ, (1 + |z|) ^ k i ∂gaussianReal 0 1)) ^ j
    have hprod (y : ℝ) : |g i j y * q j y| ≤ (A * B) * (1 + |y|) ^ k i := by
      rw [abs_mul]
      calc
        _ ≤ (A * (1 + |y|) ^ k i) * B :=
          mul_le_mul ((hstep i j).2 y) (hqB j y) (abs_nonneg _) (by
            exact (abs_nonneg _).trans ((hstep i j).2 y))
        _ = _ := by ring
    apply ((integrable_gaussian_polynomial_envelope 0 1 (k i + k l)).const_mul ((A * B) * C
      l)).mono'
      (((hg i j).mul (hq j)).mul (hmode l).1).aestronglyMeasurable
    filter_upwards with y
    rw [Real.norm_eq_abs, Pi.mul_apply, Pi.mul_apply, abs_mul]
    calc
      _ ≤ ((A * B) * (1 + |y|) ^ k i) * (C l * (1 + |y|) ^ k l) :=
        mul_le_mul (hprod y) (hb l y) (abs_nonneg _) ((abs_nonneg _).trans (hprod y))
      _ = _ := by rw [pow_add]; ring

/-- Polynomial modes admit the original [0,1]-multiplier recursion as the
special case `B = 1` of `exists_hermite_signed_multiplier_overlaps`. -/
theorem exists_hermite_multiplier_overlaps (n : ℕ) (r : ℕ → ℝ)
    (hr : ∀ j, (r j) ^ 2 < 1) (q : ℕ → ℝ → ℝ)
    (hq : ∀ j, Measurable (q j)) (hq0 : ∀ j y, 0 ≤ q j y)
    (hq1 : ∀ j y, q j y ≤ 1) :
    ∃ f : ℕ → Fin n → ℝ → ℝ,
      (∀ i, f 0 i = hermitePolynomialMode i) ∧
      (∀ j i, Measurable (f j i)) ∧
      (∀ j i x,
        let v : ℝ≥0 := ⟨1 - (r j) ^ 2, (sub_pos.mpr (hr j)).le⟩
        Integrable (fun y => f j i y * q j y) (gaussianReal (r j * x) v) ∧
        f (j + 1) i x = ∫ y, f j i y * q j y ∂gaussianReal (r j * x) v) ∧
      ∀ j i l, Integrable (fun y => (f j i y * q j y) * hermitePolynomialMode (l : Fin n) y)
        (gaussianReal 0 1) := by
  -- The signed estimate at unit bound contains every multiplier in [0, 1].
  apply exists_hermite_signed_multiplier_overlaps n r hr 1 (by norm_num) q hq
  intro j y
  exact abs_le.mpr ⟨by linarith [hq0 j y], hq1 j y⟩


end PathLaws
