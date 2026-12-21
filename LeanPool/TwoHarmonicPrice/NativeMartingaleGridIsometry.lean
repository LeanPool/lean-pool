/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeCompensatedMartingaleBracket
public import LeanPool.TwoHarmonicPrice.NativeAdaptedGridL2

/-! # Finite-grid isometry on the original martingale and filtration -/
@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped NNReal ENNReal MeasureTheory

namespace C201.AppendixB.Path

variable {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsFiniteMeasure P] {F : Filtration ℝ≥0 mΩ}

omit [IsFiniteMeasure P] in
private theorem weighted_memLp {a f : Ω → ℝ} (m : Measurable a) (C : ℝ) (cap : ∀ ω, ‖a ω‖ ≤ C)
    (hf : MemLp f 2 P) : MemLp (a * f) 2 P :=
  hf.of_le_mul (m.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (Eventually.of_forall fun ω => by
      rw [Pi.mul_apply, norm_mul]
      exact mul_le_mul_of_nonneg_right (cap ω) (norm_nonneg _))

/-- A single weighted cell has zero conditional mean given the actual
information at its left endpoint. -/
theorem native_martingale_cell_condExp_zero {M : ι → ℝ≥0 → Ω → ℝ}
    (hM : ∀ i, Martingale (M i) F P) {s t : ℝ≥0} (hst : s ≤ t) (a : ι → Ω → ℝ) (C : ℝ)
    (am : ∀ i, StronglyMeasurable[F s] (a i)) (cap : ∀ i ω, ‖a i ω‖ ≤ C) :
    P[nativeAdaptedCell a (fun i => M i t - M i s) | F s] =ᵐ[P] 0 := by
  let Y (i : ι) := a i * (M i t - M i s)
  have dI (i : ι) : Integrable (M i t - M i s) P :=
    ((hM i).integrable t).sub ((hM i).integrable s)
  have YI (i : ι) : Integrable (Y i) P :=
    (dI i).bdd_mul ((am i).mono (F.le s)).aestronglyMeasurable (Eventually.of_forall (cap i))
  have Yzero (i : ι) : P[Y i | F s] =ᵐ[P] 0 := by
    have e := condExp_mul_of_stronglyMeasurable_left (am i) (YI i) (dI i)
    filter_upwards [e, native_martingale_increment_condExp_zero (hM i) hst] with ω h₁ h₂
    simpa only [Y, Pi.mul_apply, Pi.zero_apply, h₂, mul_zero] using h₁
  have read : nativeAdaptedCell a (fun i => M i t - M i s) = ∑ i, Y i := by
    funext ω
    simp only [nativeAdaptedCell, Y, Finset.sum_apply, Pi.mul_apply]
  rw [read]
  filter_upwards [condExp_finsetSum (fun (i : ι) _ => YI i) (F s), ae_all_iff.2 Yzero] with ω
    h₁ h₂
  simpa only [Finset.sum_apply, h₂, Finset.sum_const_zero, Pi.zero_apply] using h₁

/-- The second moment of an actual frozen cell pays its actual bracket
increment against the two left coefficients. -/
theorem native_martingale_cell_square {M : ι → ℝ≥0 → Ω → ℝ} {B : ι → ι → ℝ≥0 → Ω → ℝ}
    (hM : ∀ i, Martingale (M i) F P) (h2 : ∀ i t, MemLp (M i t) 2 P)
    (hQ : ∀ i j, Martingale (fun t ω => M i t ω * M j t ω - B i j t ω) F P)
    (hB : ∀ i j t, Integrable (B i j t) P) {s t : ℝ≥0} (hst : s ≤ t) (a : ι → Ω → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (am : ∀ i, StronglyMeasurable[F s] (a i)) (cap : ∀ i ω, ‖a i ω‖ ≤ C) :
    (∫ ω, (nativeAdaptedCell a (fun i => M i t - M i s) ω) ^ 2 ∂P) =
      ∫ ω, ∑ i, ∑ j, a i ω * a j ω * (B i j t ω - B i j s ω) ∂P := by
  let d (i : ι) := M i t - M i s
  let b (i j : ι) := a i * a j
  let db (i j : ι) := B i j t - B i j s
  let U (i j : ι) := b i j * (d i * d j)
  let V (i j : ι) := b i j * db i j
  have bm (i j : ι) : StronglyMeasurable[F s] (b i j) := (am i).mul (am j)
  have bc (i j : ι) : ∀ᵐ ω ∂P, ‖b i j ω‖ ≤ C * C :=
    Eventually.of_forall fun ω => by
      change ‖a i ω * a j ω‖ ≤ C * C
      rw [norm_mul]
      exact mul_le_mul (cap i ω) (cap j ω) (norm_nonneg _) hC
  have dI (i j : ι) : Integrable (d i * d j) P :=
    ((h2 i t).sub (h2 i s)).integrable_mul ((h2 j t).sub (h2 j s))
  have bI (i j : ι) : Integrable (db i j) P := (hB i j t).sub (hB i j s)
  have UI (i j : ι) : Integrable (U i j) P :=
    (dI i j).bdd_mul ((bm i j).mono (F.le s)).aestronglyMeasurable (bc i j)
  have VI (i j : ι) : Integrable (V i j) P :=
    (bI i j).bdd_mul ((bm i j).mono (F.le s)).aestronglyMeasurable (bc i j)
  have paid (i j : ι) : (∫ ω, U i j ω ∂P) = ∫ ω, V i j ω ∂P := by
    have diff : b i j * (d i * d j - db i j) = U i j - V i j := by
      funext ω
      simp only [Pi.mul_apply, Pi.sub_apply, U, V, mul_sub]
    have z :=
      native_martingale_test_condExp_zero (F.le s) ((dI i j).sub (bI i j)) (bm i j)
        (diff.symm ▸ (UI i j).sub (VI i j))
        (native_martingale_increment_product_sub_compensator_condExp_zero (hM i) (hM j) (h2 i)
          (h2 j) (hQ i j) hst)
    change (∫ ω, (b i j * (d i * d j - db i j)) ω ∂P) = 0 at z
    rw [diff] at z
    simp only [Pi.sub_apply] at z
    rw [integral_sub (UI i j) (VI i j)] at z
    exact sub_eq_zero.mp z
  have expand (ω : Ω) :
    (nativeAdaptedCell a (fun i => M i t - M i s) ω) ^ 2 = ∑ i, ∑ j, U i j ω := by
    simp only [nativeAdaptedCell, pow_two]
    rw [sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    simp only [U, b, d, Pi.mul_apply]
    ring
  simp_rw [expand]
  change (∫ ω, ∑ i, ∑ j, U i j ω ∂P) = ∫ ω, ∑ i, ∑ j, V i j ω ∂P
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => UI i j)),
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => VI i j))]
  apply sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => UI i j), integral_finsetSum _ (fun j _ => VI i j)]
  exact sum_congr rfl (fun j _ => paid i j)

/-- Exact second moment for any finite ordered grid and bounded adapted
left coefficients on the original filtration. The covariance is derived
from the actual compensated-product martingale. -/
theorem native_martingale_grid_isometry {M : ι → ℝ≥0 → Ω → ℝ} {B : ι → ι → ℝ≥0 → Ω → ℝ}
    (hM : ∀ i, Martingale (M i) F P)
    (hQ : ∀ i j, Martingale (fun t ω => M i t ω * M j t ω - B i j t ω) F P)
    (hB : ∀ i j t, Integrable (B i j t) P) (t : ℕ → ℝ≥0) (tm : Monotone t) (a : ℕ → ι → Ω → ℝ)
    (C : ℝ) (hC : 0 ≤ C) (am : ∀ k i, StronglyMeasurable[F (t k)] (a k i))
    (cap : ∀ k i ω, ‖a k i ω‖ ≤ C) (n : ℕ) :
    let d k i := M i (t (k + 1)) - M i (t k)
    MemLp (nativeAdaptedCurrent a d n) 2 P ∧
      (∫ ω, (nativeAdaptedCurrent a d n ω) ^ 2 ∂P) =
        ∑ k ∈ range n,
          ∫ ω, ∑ i, ∑ j, a k i ω * a k j ω * (B i j (t (k + 1)) ω - B i j (t k) ω) ∂P := by
  let d k i := M i (t (k + 1)) - M i (t k)
  let Y k := nativeAdaptedCell (a k) (d k)
  let S k := nativeAdaptedCurrent a d k
  let Q k (ω : Ω) := ∑ i, ∑ j, a k i ω * a k j ω * (B i j (t (k + 1)) ω - B i j (t k) ω)
  have h2 (i : ι) (r : ℝ≥0) : MemLp (M i r) 2 P :=
    native_martingale_memLp_two_of_square_compensator (hM i)
      (by simpa only [pow_two] using hQ i i) (hB i i) r
  have Y2 (k : ℕ) : MemLp (Y k) 2 P := by
    apply memLp_finsetSum
    intro i _
    exact
      weighted_memLp ((am k i).mono (F.le (t k))).measurable C (cap k i)
        ((h2 i (t (k + 1))).sub (h2 i (t k)))
  have Sm (k : ℕ) : StronglyMeasurable[F (t k)] (S k) := by
    apply Measurable.stronglyMeasurable
    apply Finset.measurable_fun_sum
    intro l hl
    apply Finset.measurable_fun_sum
    intro i _
    have right : t (l + 1) ≤ t k := tm (mem_range.mp hl)
    have left : t l ≤ t k := (tm (Nat.le_succ l)).trans right
    exact
      (((am l i).mono (F.mono left)).measurable).mul
        ((((hM i).stronglyMeasurable (t (l + 1))).mono (F.mono right)).measurable.sub
          (((hM i).stronglyMeasurable (t l)).mono (F.mono left)).measurable)
  have S2 (k : ℕ) : MemLp (S k) 2 P := memLp_finsetSum (range k) (fun l _ => Y2 l)
  have step (k : ℕ) : S (k + 1) = S k + Y k := by
    funext ω
    exact sum_range_succ _ _
  refine ⟨S2 n, ?_⟩
  change (∫ ω, (S n ω) ^ 2 ∂P) = ∑ k ∈ range n, ∫ ω, Q k ω ∂P
  induction n with
  | zero => simp [S, nativeAdaptedCurrent]
  | succ k
    ih =>
    have oppI : Integrable (S k * Y k) P := (S2 k).integrable_mul (Y2 k)
    have zero :=
      native_martingale_test_condExp_zero (F.le (t k)) ((Y2 k).integrable (by norm_num))
        (Sm k) oppI
        (native_martingale_cell_condExp_zero hM (tm (Nat.le_succ k)) (a k) C (am k) (cap k))
    have midI : Integrable (fun ω => 2 * (S k ω * Y k ω)) P := oppI.const_mul 2
    have mid : (∫ ω, 2 * (S k ω * Y k ω) ∂P) = 0 := by rw [integral_const_mul, zero, mul_zero]
    have e :
      (fun ω => (S (k + 1) ω) ^ 2) = fun ω =>
        ((S k ω) ^ 2 + 2 * (S k ω * Y k ω)) + (Y k ω) ^ 2 := by
      funext ω
      rw [step, Pi.add_apply]
      ring
    have outer :
      (∫ ω, ((S k ω) ^ 2 + 2 * (S k ω * Y k ω)) + (Y k ω) ^ 2 ∂P) =
        (∫ ω, (S k ω) ^ 2 + 2 * (S k ω * Y k ω) ∂P) + (∫ ω, (Y k ω) ^ 2 ∂P) :=
      integral_add ((S2 k).integrable_sq.add midI) (Y2 k).integrable_sq
    have inner :
      (∫ ω, (S k ω) ^ 2 + 2 * (S k ω * Y k ω) ∂P) =
        (∫ ω, (S k ω) ^ 2 ∂P) + (∫ ω, 2 * (S k ω * Y k ω) ∂P) :=
      integral_add (S2 k).integrable_sq midI
    rw [e, outer, inner, mid, add_zero, ih, sum_range_succ]
    exact
      congrArg (fun x : ℝ => (∑ l ∈ range k, ∫ ω, Q l ω ∂P) + x)
        (native_martingale_cell_square hM h2 hQ hB (tm (Nat.le_succ k)) (a k) C hC (am k)
          (cap k))

end C201.AppendixB.Path
