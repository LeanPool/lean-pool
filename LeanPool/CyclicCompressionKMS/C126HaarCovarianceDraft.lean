/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126WeightedCommonLawDraft

/-!
# All-input Haar covariance

All-input covariance follows by the left Haar substitution g = h * k. The
proof uses left invariance of Haar measure and the explicitly constructed
channel, with covariance proved on all inputs.
-/

@[expose] public section

noncomputable section
namespace C126HaarCovarianceDraft
open MeasureTheory C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open C126ContinuousExpectationBridge C126ContinuousLawPhysicalStates
open C126TypedCyclicActualCovariance C126HaarChoiCoreDraft C126HaarOrbitDataDraft
open scoped BigOperators Matrix ComplexOrder Kronecker
attribute [local instance] Classical.propDecidable

variable {A : Type} [Fintype A] [DecidableEq A]

omit [Fintype A] [DecidableEq A] in
theorem tensor_rawAdj {B : Type} (U : Mat A) (V : Mat B) :
    tensor (rawAdj U) (rawAdj V) = rawAdj (tensor U V) := by
  apply Matrix.of.injective
  simp only [matrix_rawAdj, tensor_matrix, Matrix.conjTranspose_kronecker]

omit [Fintype A] [DecidableEq A] in
theorem power_rawAdj (U : Mat A) (M : ℕ) : power (rawAdj U) M = rawAdj (power U M) := by
  induction M with
  | zero =>
    funext a b
    cases a; cases b
    change (1 : ℂ) = star 1
    simp
  | succ M ih =>
    change tensor (rawAdj U) (power (rawAdj U) M) = rawAdj (tensor U (power U M))
    rw [ih, tensor_rawAdj]

omit [DecidableEq A] in
theorem power_ad (U X : Mat A) (M : ℕ) :
    power (ad U X) M = ad (power U M) (power X M) := by
  have ha : ad U X = rawMul (rawMul U X) (rawAdj U) := rfl
  rw [ha, power_rawMul, power_rawMul, power_rawAdj]
  rfl

theorem pair_conjugate_simultaneous (U E X : Rect A A) (hU : Uᴴ * U = 1) :
    pair (conjugate U E) (conjugate U X) = pair E X := by
  rw [conjugate_pair, ← conjugate_mul, hU]
  simp only [conjugate, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]

section Orbit
variable {G : Type} [Group G] [TopologicalSpace G]
variable {T Y : Type} [Fintype T] [DecidableEq T] [Fintype Y]

omit [Fintype Y] in
theorem effect_shift (U : Rep G A) (E₀ : Y → Rect A A) (k g : G) (z : Y) :
    effect U E₀ (k*g) z = conjugate (U.matrix k) (effect U E₀ g z) := by
  unfold effect
  rw [U.mul, conjugate_mul]

omit [Fintype Y] in
theorem theta_shift (V : Rep G T) (σ : Mat T) (h : Y → G) (k g : G) (z : Y) :
    theta V σ h (k*g) z = ad (Matrix.of.symm (V.matrix k)) (theta V σ h g z) := by
  apply Matrix.of.injective
  change conjugate (V.matrix (k*g)) _ = conjugate (V.matrix k) (conjugate (V.matrix g) _)
  rw [V.mul, conjugate_mul]

omit [Fintype Y] in
theorem targets_shift (V : Rep G T) (σ : Mat T) (h : Y → G) (M : ℕ)
    (k g : G) (z : Y) :
    targets V σ h M (k*g) z =
      ad (power (Matrix.of.symm (V.matrix k)) M) (targets V σ h M g z) := by
  unfold targets
  rw [theta_shift, power_ad]

/-- A matrix-valued branch sum, before integrating. -/
def integrand (U : Rep G A) (V : Rep G T) (E₀ : Y → Rect A A)
    (σ : Mat T) (h : Y → G) (M : ℕ) (g : G) (X : Rect A A) :
    Rect (Basis T M) (Basis T M) :=
  ∑ z, pair (effect U E₀ g z) X • Matrix.of (targets V σ h M g z)

theorem integrand_shift (U : Rep G A) (V : Rep G T) (E₀ : Y → Rect A A)
    (σ : Mat T) (h : Y → G) (M : ℕ) (k g : G) (X : Rect A A) :
    integrand U V E₀ σ h M (k*g) (conjugate (U.matrix k) X) =
      conjugate (Matrix.of (power (Matrix.of.symm (V.matrix k)) M))
        (integrand U V E₀ σ h M g X) := by
  unfold integrand
  simp only [effect_shift, pair_conjugate_simultaneous _ _ _ (U.unitary k).1,
    targets_shift, matrix_ad]
  simp only [conjugate, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

theorem continuous_integrand_entry (U : Rep G A) (V : Rep G T) (E₀ : Y → Rect A A)
    (σ : Mat T) (h : Y → G) (M : ℕ) (X : Rect A A) (a b : Basis T M) :
    Continuous (fun g => integrand U V E₀ σ h M g X a b) := by
  simp only [integrand, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply continuous_finsetSum
  intro z _
  apply Continuous.mul
  · unfold pair
    exact continuous_finsetSum _ (fun i _ => continuous_finsetSum _
      (fun j _ => ((effect_continuous U E₀ z).matrix_elem j i).mul continuous_const))
  · exact targets_continuous V σ h M z a b

end Orbit

section Integral
variable {G B : Type} [MeasurableSpace G] [Fintype B]
  (ν : Measure G) (W : Rect B B) (X : G → Mat B)

/-- Fixed finite conjugation commutes with the actual integrable entry integral. -/
theorem entrywiseIntegral_conjugate
    (hi : ∀ a b, Integrable (fun g => X g a b) ν) :
    Matrix.of (entrywiseIntegral ν (fun g => Matrix.of.symm (W * Matrix.of (X g) * Wᴴ))) =
      W * Matrix.of (entrywiseIntegral ν X) * Wᴴ := by
  ext a b
  change (∫ g, (W * Matrix.of (X g) * Wᴴ) a b ∂ν) = _
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul,
    Matrix.of_apply, entrywiseIntegral]
  have hij (i j : B) : Integrable
      (fun g => W a i * X g i j * star (W b j)) ν :=
    ((hi i j).const_mul _).mul_const _
  rw [integral_finsetSum Finset.univ (fun j _ =>
    integrable_finsetSum Finset.univ (fun i _ => hij i j))]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_finsetSum Finset.univ (fun i _ => hij i j)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_mul_const, integral_const_mul]

end Integral

section Covariance
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
variable {T Y : Type} [Fintype T] [DecidableEq T] [Fintype Y]
  (U : Rep G A) (V : Rep G T) (E₀ : Y → Rect A A)
  (σ : Mat T) (h : Y → G) (hE : ∀ z, (E₀ z).PosSemidef)
  (hσ : Density (Matrix.of σ))

include hE hσ in
omit [T2Space G] in
theorem haarChannel_matrix_integral (M : ℕ) (X : Mat A) :
    Matrix.of (haarChannel U V E₀ σ h M X) =
      Matrix.of (entrywiseIntegral normalizedHaar
        (fun g => Matrix.of.symm (integrand U V E₀ σ h M g (Matrix.of X)))) := by
  ext b c
  change haarChannel U V E₀ σ h M X b c = _
  rw [haarChannel_all_input U V E₀ σ h hE hσ M X b c]
  change _ = ∫ g, integrand U V E₀ σ h M g (Matrix.of X) b c ∂normalizedHaar
  simp only [integrand, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]

omit [T2Space G] in
include hE hσ in
/-- Covariance on every complex input, with actual tensor representation powers. -/
theorem haarChannel_covariant (M : ℕ) (k : G) (X : Mat A) :
    haarChannel U V E₀ σ h M (ad (Matrix.of.symm (U.matrix k)) X) =
      ad (power (Matrix.of.symm (V.matrix k)) M) (haarChannel U V E₀ σ h M X) := by
  let W := Matrix.of (power (Matrix.of.symm (V.matrix k)) M)
  have hi (a b : Basis T M) : Integrable
      (fun g => integrand U V E₀ σ h M g (Matrix.of X) a b) normalizedHaar :=
    integrable_of_compact_continuous _ _ (continuous_integrand_entry U V E₀ σ h M _ a b)
  apply Matrix.of.injective
  rw [haarChannel_matrix_integral U V E₀ σ h hE hσ]
  calc
    Matrix.of (entrywiseIntegral normalizedHaar
        (fun g => Matrix.of.symm (integrand U V E₀ σ h M g
          (Matrix.of (ad (Matrix.of.symm (U.matrix k)) X))))) =
      Matrix.of (entrywiseIntegral normalizedHaar
        (fun g => Matrix.of.symm (W * integrand U V E₀ σ h M g (Matrix.of X) * Wᴴ))) := by
      ext a b
      change (∫ g, integrand U V E₀ σ h M g (conjugate (U.matrix k) (Matrix.of X)) a b
        ∂normalizedHaar) = _
      rw [← integral_mul_left_eq_self _ k]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun g => congrFun
        (congrFun (integrand_shift U V E₀ σ h M k g (Matrix.of X)) a) b)
    _ = W * Matrix.of (entrywiseIntegral normalizedHaar
        (fun g => Matrix.of.symm (integrand U V E₀ σ h M g (Matrix.of X)))) * Wᴴ :=
      entrywiseIntegral_conjugate _ W _ hi
    _ = Matrix.of (ad (power (Matrix.of.symm (V.matrix k)) M)
        (haarChannel U V E₀ σ h M X)) := by
      rw [← haarChannel_matrix_integral U V E₀ σ h hE hσ]
      rfl

end Covariance
end C126HaarCovarianceDraft

-- Ordinary audits of every explicit owned declaration and representation field.
