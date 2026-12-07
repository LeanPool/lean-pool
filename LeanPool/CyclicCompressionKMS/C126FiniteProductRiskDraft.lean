/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126FiniteICMeasurementDraft

/-!
# Product Born law and finite-sample risk

The product POVM yields Born factorization, finite indicator moments,
and absolute risk bounds. The claims are finite-sample statements.
-/

@[expose] public section

noncomputable section
namespace C126FiniteProductRiskDraft
open C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open C126ContinuousLawPhysicalStates C126TypedCyclicActualCovariance
open C126HaarChoiCoreDraft
open scoped BigOperators Matrix ComplexOrder Kronecker
attribute [local instance] Classical.propDecidable

variable {A Y : Type} [Fintype A] [Fintype Y] [DecidableEq A]

/-- The tensor-product measurement effect for a sequence of outcomes. -/
def productEffect (E : Y → Mat A) : (N : ℕ) → Basis Y N → Mat (Basis A N)
  | 0, _ => fun _ _ => 1
  | N+1, z => tensor (E z.1) (productEffect E N z.2)

omit [Fintype A] [Fintype Y] [DecidableEq A] in
theorem productEffect_posSemidef (E : Y → Mat A)
    (hE : ∀ y, (Matrix.of (E y)).PosSemidef) (N : ℕ) (z : Basis Y N) :
    (Matrix.of (productEffect E N z)).PosSemidef := by
  induction N with
  | zero =>
      have he : Matrix.of (productEffect E 0 z) =
          Matrix.vecMulVec (fun _ : PUnit => (1 : ℂ)) (star (fun _ : PUnit => (1 : ℂ))) := by
        ext a b
        change (1 : ℂ) = 1 * star (1 : ℂ)
        simp
      rw [he]
      exact Matrix.posSemidef_vecMulVec_self_star _
  | succ N ih => exact tensor_posSemidef _ _ (hE z.1) (ih z.2)

omit [Fintype A] in
theorem productEffect_complete (E : Y → Mat A) (hE : ∑ y, E y = rawOne A)
    (N : ℕ) : (∑ z : Basis Y N, productEffect E N z) = rawOne (Basis A N) := by
  classical
  induction N with
  | zero =>
      have hone : @rawOne (Basis A 0) _ = @rawOne PUnit _ := by
        apply congrArg (fun d : DecidableEq (Basis A 0) => @rawOne (Basis A 0) d)
        exact Subsingleton.elim _ _
      rw [hone]
      change (∑ _z : PUnit, fun _ _ : PUnit => (1 : ℂ)) = rawOne PUnit
      funext a b
      simp [Finset.sum_apply, rawOne]
  | succ N ih =>
      have hone : @rawOne (Basis A (N+1)) _ =
          @rawOne (A × Basis A N) _ := by
        apply congrArg (fun d : DecidableEq (Basis A (N+1)) =>
          @rawOne (Basis A (N+1)) d)
        exact Subsingleton.elim _ _
      rw [hone]
      change (∑ z : Y × Basis Y N, tensor (E z.1) (productEffect E N z.2)) =
        rawOne (A × Basis A N)
      rw [Fintype.sum_prod_type]
      have hsum : (∑ y, ∑ z, tensor (E y) (productEffect E N z)) =
          tensor (∑ y, E y) (∑ z, productEffect E N z) := by
        funext a b
        simp only [tensor, Finset.sum_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
      rw [hsum, hE, ih, tensor_rawOne]

omit [DecidableEq A] in
theorem pair_tensor {B : Type} [Fintype B]
    (E X : Mat A) (F Z : Mat B) :
    pair (Matrix.of (tensor E F)) (Matrix.of (tensor X Z)) =
      pair (Matrix.of E) (Matrix.of X) * pair (Matrix.of F) (Matrix.of Z) := by
  rw [pair_eq_trace, pair_eq_trace, pair_eq_trace]
  change Matrix.trace ((Matrix.of E ⊗ₖ Matrix.of F) *
    (Matrix.of X ⊗ₖ Matrix.of Z)) = _
  rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]

/-- The product mass of an outcome sequence with the same one-site mass at each position. -/
def iid (p : Y → ℝ) : (N : ℕ) → Basis Y N → ℝ
  | 0, _ => 1
  | N+1, z => p z.1 * iid p N z.2

omit [Fintype Y] in
theorem iid_nonneg (p : Y → ℝ) (hp : ∀ y, 0 ≤ p y) (N : ℕ) (z : Basis Y N) :
    0 ≤ iid p N z := by
  induction N with
  | zero => exact zero_le_one
  | succ N ih => exact mul_nonneg (hp z.1) (ih z.2)

theorem iid_sum (p : Y → ℝ) (hp : ∑ y, p y = 1) (N : ℕ) :
    (∑ z : Basis Y N, iid p N z) = 1 := by
  induction N with
  | zero =>
      change (∑ _z : PUnit, (1 : ℝ)) = 1
      simp
  | succ N ih =>
      change (∑ z : Y × Basis Y N, p z.1 * iid p N z.2) = 1
      simp only [Fintype.sum_prod_type, ← Finset.mul_sum, ih, mul_one, hp]

/-- The real part of the effect-state pairing that gives the Born weight. -/
def born (E : Y → Mat A) (X : Mat A) (y : Y) : ℝ :=
  (pair (Matrix.of (E y)) (Matrix.of X)).re

omit [Fintype Y] [DecidableEq A] in
theorem born_complex (E : Y → Mat A) (X : Mat A)
    (hE : ∀ y, (Matrix.of (E y)).PosSemidef) (hX : (Matrix.of X).PosSemidef) (y : Y) :
    (born E X y : ℂ) = pair (Matrix.of (E y)) (Matrix.of X) := by
  apply Complex.ext
  · rfl
  · exact (Complex.nonneg_iff.mp (pair_nonneg _ _ (hE y) hX)).2

omit [Fintype Y] [DecidableEq A] in
theorem born_nonneg (E : Y → Mat A) (X : Mat A)
    (hE : ∀ y, (Matrix.of (E y)).PosSemidef) (hX : (Matrix.of X).PosSemidef) (y : Y) :
    0 ≤ born E X y := (Complex.nonneg_iff.mp (pair_nonneg _ _ (hE y) hX)).1

theorem born_sum (E : Y → Mat A) (X : Mat A) (hE : ∑ y, E y = rawOne A)
    (hX : tr X = 1) : ∑ y, born E X y = 1 := by
  have hsum : ∑ y, pair (Matrix.of (E y)) (Matrix.of X) = 1 := by
    rw [← pair_sum]
    have he : (∑ y, Matrix.of (E y)) = 1 := by
      calc
        (∑ y, Matrix.of (E y)) = Matrix.of (∑ y, E y) := by
          ext i j
          simp only [Matrix.sum_apply, Matrix.of_apply, Finset.sum_apply]
        _ = 1 := by rw [hE, matrix_rawOne]
    rw [he, pair_one]
    exact hX
  have hr := congrArg Complex.reCLM hsum
  simpa only [born, map_sum, Complex.reCLM_apply, Complex.one_re] using hr

omit [Fintype Y] [DecidableEq A] in
/-- ACTUAL product quantum Born coefficient, not a distribution surrogate.
Completeness is not needed for this identity, only PSD for real coercion. -/
theorem born_product (E : Y → Mat A) (X : Mat A)
    (hE : ∀ y, (Matrix.of (E y)).PosSemidef) (hX : (Matrix.of X).PosSemidef)
    (N : ℕ) (z : Basis Y N) :
    pair (Matrix.of (productEffect E N z)) (Matrix.of (power X N)) =
      (iid (born E X) N z : ℂ) := by
  induction N with
  | zero =>
      change (∑ _i : PUnit, ∑ _j : PUnit, (1 : ℂ) * 1) = 1
      simp
  | succ N ih =>
      change pair (Matrix.of (tensor (E z.1) (productEffect E N z.2)))
        (Matrix.of (tensor X (power X N))) = _
      rw [pair_tensor, ih z.2, ← born_complex E X hE hX z.1]
      simp only [iid, Complex.ofReal_mul]

section FiniteMoments
variable [DecidableEq Y]

/-- The real-valued indicator that an outcome equals the designated outcome. -/
def indicator (a y : Y) : ℝ := if y = a then 1 else 0
/-- The number of occurrences of the designated outcome in the sample sequence. -/
def count (a : Y) : (N : ℕ) → Basis Y N → ℝ
  | 0, _ => 0
  | N+1, z => indicator a z.1 + count a N z.2
/-- The empirical frequency of the designated outcome in the sample sequence. -/
def frequency (a : Y) (N : ℕ) (z : Basis Y N) : ℝ := count a N z / N

omit [Fintype Y] in
theorem indicator_sq (a y : Y) : indicator a y ^ 2 = indicator a y := by
  by_cases h : y = a <;> simp [indicator,h]

theorem indicator_mean (p : Y → ℝ) (a : Y) :
    (∑ y, p y * indicator a y) = p a := by simp [indicator]

theorem indicator_second (p : Y → ℝ) (a : Y) :
    (∑ y, p y * indicator a y ^ 2) = p a := by
  simp_rw [indicator_sq]
  exact indicator_mean p a

omit [DecidableEq Y] in
theorem sum_factor {B : Type} [Fintype B] (f : Y → ℝ) (g : B → ℝ) :
    (∑ y, ∑ z, f y * g z) = (∑ y, f y) * ∑ z, g z := by
  simp only [← Finset.mul_sum, ← Finset.sum_mul]

theorem count_mean (p : Y → ℝ) (hp : ∑ y, p y = 1) (a : Y) (N : ℕ) :
    (∑ z : Basis Y N, iid p N z * count a N z) = (N : ℝ) * p a := by
  induction N with
  | zero => simp [Basis, iid, count]
  | succ N ih =>
      change (∑ z : Y × Basis Y N,
        (p z.1 * iid p N z.2) * (indicator a z.1 + count a N z.2)) = _
      rw [Fintype.sum_prod_type]
      calc
        (∑ y, ∑ z, (p y * iid p N z) * (indicator a y + count a N z)) =
            (∑ y, ∑ z, (p y * indicator a y) * iid p N z) +
            (∑ y, ∑ z, p y * (iid p N z * count a N z)) := by
          simp only [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro y _
          apply Finset.sum_congr rfl
          intro z _
          ring
        _ = _ := by
          rw [sum_factor, sum_factor, indicator_mean, iid_sum p hp, hp, ih]
          push_cast
          ring

/-- Diagonal indicator contribution p; distinct-copy contribution p².
The closed form avoids a truncated N-1 term at N=0. -/
theorem count_second (p : Y → ℝ) (hp : ∑ y, p y = 1) (a : Y) (N : ℕ) :
    (∑ z : Basis Y N, iid p N z * count a N z ^ 2) =
      (N : ℝ) * p a * (1 - p a) + ((N : ℝ) * p a) ^ 2 := by
  induction N with
  | zero => simp [Basis, iid, count]
  | succ N ih =>
      change (∑ z : Y × Basis Y N,
        (p z.1 * iid p N z.2) * (indicator a z.1 + count a N z.2) ^ 2) = _
      rw [Fintype.sum_prod_type]
      calc
        (∑ y, ∑ z, (p y * iid p N z) * (indicator a y + count a N z)^2) =
            (∑ y, ∑ z, (p y * indicator a y^2) * iid p N z) +
            2 * (∑ y, ∑ z, (p y * indicator a y) * (iid p N z * count a N z)) +
            (∑ y, ∑ z, p y * (iid p N z * count a N z^2)) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro y _
          apply Finset.sum_congr rfl
          intro z _
          ring
        _ = _ := by
          rw [sum_factor, sum_factor, sum_factor, indicator_second,
            indicator_mean, iid_sum p hp, count_mean p hp, hp, ih]
          push_cast
          ring

theorem frequency_variance (p : Y → ℝ) (hp : ∑ y, p y = 1)
    (a : Y) {N : ℕ} (hN : 0 < N) :
    (∑ z : Basis Y N, iid p N z * (frequency a N z - p a)^2) =
      p a * (1 - p a) / N := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  calc
    (∑ z, iid p N z * (frequency a N z - p a)^2) =
        (∑ z, iid p N z * count a N z^2) / (N : ℝ)^2 -
        2 * p a * (∑ z, iid p N z * count a N z) / N +
        p a^2 * (∑ z, iid p N z) := by
      simp only [Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro z _
      unfold frequency
      field_simp [hn]
      ring
    _ = _ := by
      rw [count_second p hp, count_mean p hp, iid_sum p hp]
      field_simp [hn]
      ring

/-- Finite weighted Cauchy–Schwarz, with no positive-probability assumption. -/
theorem mean_abs_sq_le {Z : Type} [Fintype Z] (w u : Z → ℝ)
    (hw : ∀ z, 0 ≤ w z) (hs : ∑ z, w z = 1) :
    (∑ z, w z * |u z|)^2 ≤ ∑ z, w z * u z^2 := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun z => w z * |u z|) (f := w) (g := fun z => w z * u z^2)
    (fun z _ => hw z) (fun z _ => mul_nonneg (hw z) (sq_nonneg _))
    (fun z _ => by rw [mul_pow, sq_abs]; ring_nf; rfl)
  simpa only [hs, one_mul] using h

theorem frequency_abs_bound (p : Y → ℝ) (hp0 : ∀ y, 0 ≤ p y)
    (hp1 : ∑ y, p y = 1) (a : Y) {N : ℕ} (hN : 0 < N) :
    (∑ z : Basis Y N, iid p N z * |frequency a N z - p a|) ≤
      1 / (2 * Real.sqrt N) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hroot : 0 < Real.sqrt N := Real.sqrt_pos.mpr hn
  have hsq : (Real.sqrt (N : ℝ))^2 = N := Real.sq_sqrt hn.le
  have hv := mean_abs_sq_le (iid p N) (fun z => frequency a N z - p a)
    (iid_nonneg p hp0 N) (iid_sum p hp1 N)
  rw [frequency_variance p hp1 a hN] at hv
  have hpbound : p a * (1 - p a) ≤ 1 / 4 := by nlinarith [sq_nonneg (p a - 1/2)]
  have hv' : (∑ z : Basis Y N, iid p N z * |frequency a N z - p a|)^2 ≤
      1 / (4 * (N : ℝ)) := by
    exact hv.trans (by simpa [div_div, div_eq_mul_inv,
      mul_comm] using div_le_div_of_nonneg_right hpbound hn.le)
  have hR : 0 ≤ 1 / (2 * Real.sqrt (N : ℝ)) := by positivity
  have hRsq : (1 / (2 * Real.sqrt (N : ℝ)))^2 = 1 / (4 * (N : ℝ)) := by
    field_simp [ne_of_gt hn, ne_of_gt hroot]
    nlinarith
  apply le_of_sq_le_sq
  · rw [hRsq]
    exact hv'
  · exact hR

end FiniteMoments
end C126FiniteProductRiskDraft
