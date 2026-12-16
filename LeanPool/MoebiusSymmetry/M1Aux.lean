/-
Copyright (c) 2026 Carlo Perassi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carlo Perassi
-/
module

public import LeanPool.SharpSymmetryBounds.RotationSupport
public import LeanPool.SharpSymmetryBounds.Irreducibility

/-!
# Auxiliary lemmas for milestone M1

Coefficient computations used by the proofs of Lemmas 1 to 3 in
`MoebiusSymmetry/Statements.lean`. Nothing here is a frozen statement.
-/

@[expose] public section

namespace MoebiusSymmetry.M1

open MvPolynomial
open CurveSymmetry

/-- Shorthand for `A(XY)`; definitionally equal to `MoebiusSymmetry.ofXY`. -/
local notation "xy" A => Polynomial.aeval ((X 0 : BPoly) * X 1) A

lemma exponent_inj {a b c d : ℕ} : exponent a b = exponent c d ↔ a = c ∧ b = d := by
  rw [exponent_eq_iff]; simp

lemma exponent_self (s : Exponent) : s = exponent (s 0) (s 1) :=
  exponent_eq_iff.mpr ⟨rfl, rfl⟩

lemma coeff_add' (s : Exponent) (P Q : BPoly) : (P + Q).coeff s = P.coeff s + Q.coeff s :=
  rfl

lemma mul_star_of_norm_one {a : ℂ} (ha : ‖a‖ = 1) : a * star a = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, ha]
  simp

/-! ## Weights of a rotation -/

lemma rotate_weight {ζ μ : ℂ} {P : BPoly} (hrot : rotate ζ P = C μ * P) {s : Exponent}
    (hs : s ∈ P.support) : ζ ^ s 0 * ζ⁻¹ ^ s 1 = μ := by
  have h := congrArg (fun Q : BPoly => Q.coeff s) hrot
  simp only [coeff_rotate, coeff_C_mul] at h
  have hc : P.coeff s ≠ 0 := mem_support_iff.mp hs
  exact mul_left_cancel₀ hc (h.trans (mul_comm _ _))

lemma weight_zpow {ζ : ℂ} (hζ : ζ ≠ 0) (a b : ℕ) :
    ζ ^ a * ζ⁻¹ ^ b = ζ ^ ((a : ℤ) - b) := by
  rw [zpow_sub₀ hζ, zpow_natCast, zpow_natCast, inv_pow, div_eq_mul_inv]

/-- Two support exponents have congruent weights `i - j` modulo `N`. -/
lemma weight_dvd {N : ℕ} {ζ μ : ℂ} (hζ : IsPrimitiveRoot ζ N) (hN : 0 < N) {P : BPoly}
    (hrot : rotate ζ P = C μ * P) {s t : Exponent} (hs : s ∈ P.support)
    (ht : t ∈ P.support) :
    (N : ℤ) ∣ ((s 0 : ℤ) - s 1) - ((t 0 : ℤ) - t 1) := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hN.ne'
  have h1 := rotate_weight hrot hs
  have h2 := rotate_weight hrot ht
  rw [weight_zpow hζ0] at h1 h2
  have hμ : μ ≠ 0 := by rw [← h2]; exact zpow_ne_zero _ hζ0
  rw [← hζ.zpow_eq_one_iff_dvd, zpow_sub₀ hζ0, h1, h2, div_self hμ]

/-- An integer multiple of `N` of absolute value below `2N` is `0`, `N` or `-N`. -/
lemma small_multiple {N x : ℤ} (hN : 0 < N) (hdvd : N ∣ x) (hlt : |x| < 2 * N) :
    x = 0 ∨ x = N ∨ x = -N := by
  obtain ⟨k, rfl⟩ := hdvd
  rw [abs_lt] at hlt
  have h1 : k < 2 := by nlinarith
  have h2 : -2 < k := by nlinarith
  interval_cases k <;> simp

/-! ## The form `X^m A(XY) + Y^m B(XY)` -/

lemma X0_mul_xy (m : ℕ) (A : Polynomial ℂ) :
    (X 0 : BPoly) ^ m * (xy A) =
      ∑ k ∈ A.support, monomial (exponent (m + k) k) (A.coeff k) := by
  conv_lhs => rw [A.as_sum_support]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.aeval_monomial, monomial_exponent, algebraMap_eq]
  ring

lemma X1_mul_xy (m : ℕ) (A : Polynomial ℂ) :
    (X 1 : BPoly) ^ m * (xy A) =
      ∑ k ∈ A.support, monomial (exponent k (m + k)) (A.coeff k) := by
  conv_lhs => rw [A.as_sum_support]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.aeval_monomial, monomial_exponent, algebraMap_eq]
  ring

lemma coeff_X0_mul_xy (m : ℕ) (A : Polynomial ℂ) (a b : ℕ) :
    ((X 0 : BPoly) ^ m * (xy A)).coeff (exponent a b) =
      if a = m + b then A.coeff b else 0 := by
  classical
  rw [X0_mul_xy, coeff_sum]
  simp only [coeff_monomial, exponent_inj]
  rw [Finset.sum_eq_single b]
  · by_cases h : a = m + b <;> simp [h, eq_comm]
  · intro k _ hk
    simp [hk]
  · intro hb
    rw [Polynomial.notMem_support_iff] at hb
    simp [hb]

lemma coeff_X1_mul_xy (m : ℕ) (A : Polynomial ℂ) (a b : ℕ) :
    ((X 1 : BPoly) ^ m * (xy A)).coeff (exponent a b) =
      if b = m + a then A.coeff a else 0 := by
  classical
  rw [X1_mul_xy, coeff_sum]
  simp only [coeff_monomial, exponent_inj]
  rw [Finset.sum_eq_single a]
  · by_cases h : b = m + a <;> simp [h, eq_comm]
  · intro k _ hk
    simp [hk]
  · intro ha
    rw [Polynomial.notMem_support_iff] at ha
    simp [ha]

/-- For `m > 0` the decomposition `X^m A(XY) + Y^m B(XY)` is unique. -/
lemma form_unique {m : ℕ} (hm : 0 < m) {A B A' B' : Polynomial ℂ}
    (h : (X 0 : BPoly) ^ m * (xy A) + X 1 ^ m * (xy B) =
      (X 0 : BPoly) ^ m * (xy A') + X 1 ^ m * (xy B')) :
    A = A' ∧ B = B' := by
  constructor
  · ext k
    have hk := congrArg (fun Q : BPoly => Q.coeff (exponent (m + k) k)) h
    simp only [coeff_add', coeff_X0_mul_xy, coeff_X1_mul_xy] at hk
    have : ¬ k = m + (m + k) := by omega
    simpa [this] using hk
  · ext k
    have hk := congrArg (fun Q : BPoly => Q.coeff (exponent k (m + k))) h
    simp only [coeff_add', coeff_X0_mul_xy, coeff_X1_mul_xy] at hk
    have : ¬ k = m + (m + k) := by omega
    simpa [this] using hk

/-- `X^m A(XY) + Y^m B(XY)` is reducible when `B = κ A` and `m ≥ 2`. -/
lemma not_irreducible_proportional {m : ℕ} (hm : 2 ≤ m) (A : Polynomial ℂ) (κ : ℂ) :
    ¬ Irreducible ((X 0 : BPoly) ^ m * (xy A) + X 1 ^ m * (xy (Polynomial.C κ * A))) := by
  intro hirr
  have hfac : (X 0 : BPoly) ^ m * (xy A) + X 1 ^ m * (xy (Polynomial.C κ * A)) =
      (xy A) * ((X 0 : BPoly) ^ m + C κ * X 1 ^ m) := by
    rw [map_mul, Polynomial.aeval_C, algebraMap_eq]
    ring
  rw [hfac] at hirr
  rcases hirr.isUnit_or_isUnit rfl with hA | hF
  · obtain ⟨-, h0⟩ := isUnit_iff_totalDegree_of_isReduced.mp hA
    have hu := totalDegree_eq_zero_iff_eq_C.mp h0
    set u := (xy A).coeff 0
    apply not_irreducible_pure_powers m hm u (u * κ)
    have hirr' := hirr
    rw [hu] at hirr'
    convert hirr' using 1
    rw [map_mul]
    ring
  · have h := hF.map (eval₂Hom (RingHom.id ℂ) (fun _ : Fin 2 => (0 : ℂ)))
    have hm0 : m ≠ 0 := by omega
    simp [hm0] at h

/-- A ring endomorphism fixing constants and sending `X ↦ aY`, `Y ↦ āX` with `|a| = 1`
fixes every `A(XY)`. -/
lemma swap_fixes_xy (f : BPoly →+* BPoly) {a : ℂ} (ha : ‖a‖ = 1)
    (hC : ∀ c : ℂ, f (C c) = C c) (hX : f (X 0) = C a * X 1)
    (hY : f (X 1) = C (star a) * X 0) (A : Polynomial ℂ) :
    f (xy A) = xy A := by
  have hxy : f ((X 0 : BPoly) * X 1) = (X 0 : BPoly) * X 1 := by
    have haa : a * star a = 1 := mul_star_of_norm_one ha
    rw [map_mul, hX, hY]
    calc C a * X 1 * (C (star a) * X 0) = C (a * star a) * ((X 0 : BPoly) * X 1) := by
          rw [map_mul]; ring
      _ = (X 0 : BPoly) * X 1 := by rw [haa, map_one, one_mul]
  rw [Polynomial.aeval_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_C_mul, map_mul, map_pow, hC, hxy]

/-! ## Support of a polynomial of bidegree `(n, n)` -/

lemma support_bound {n : ℕ} {P : BPoly} (hX : P.degreeOf 0 = n) (hY : P.degreeOf 1 = n)
    {s : Exponent} (hs : s ∈ P.support) : s 0 ≤ n ∧ s 1 ≤ n :=
  ⟨degreeOf_le_iff.mp hX.le s hs, degreeOf_le_iff.mp hY.le s hs⟩

lemma swap_mem {P : BPoly}
    (hsymm : ∀ a b : ℕ, P.coeff (exponent a b) ≠ 0 → P.coeff (exponent b a) ≠ 0)
    {s : Exponent} (hs : s ∈ P.support) : exponent (s 1) (s 0) ∈ P.support := by
  rw [mem_support_iff] at hs ⊢
  exact hsymm _ _ (by rwa [← exponent_self s])

lemma support_nonempty {P : BPoly} (hP : P ≠ 0) : P.support.Nonempty :=
  Finset.nonempty_iff_ne_empty.mpr fun h => hP (support_eq_empty.mp h)

/-- An irreducible `P` with `degreeOf 0 P = n ≥ 2` is not a polynomial in `XY`. -/
lemma not_diagonal {n : ℕ} {P : BPoly} (h2 : 2 ≤ n) (hX : P.degreeOf 0 = n)
    (hirr : Irreducible P) (hdiag : ∀ s ∈ P.support, s 0 = s 1) : False := by
  obtain ⟨a, r, -, hP⟩ := irreducible_radial_form hirr hdiag
  have hex : ∃ s ∈ P.support, n ≤ s 0 := by
    by_contra h
    simp only [not_exists, not_and, not_le] at h
    have := (degreeOf_lt_iff (by omega)).mpr h
    omega
  obtain ⟨s, hs, hsn⟩ := hex
  have htot := le_totalDegree hs
  rw [exponent_degree] at htot
  have h1 := totalDegree_mul (C a : BPoly) ((X 0 : BPoly) * X 1 - C r)
  have h2' := totalDegree_sub ((X 0 : BPoly) * X 1) (C r)
  have h3 := totalDegree_mul (X 0 : BPoly) (X 1)
  simp only [totalDegree_C, totalDegree_X] at h1 h2' h3
  rw [← hP] at h1
  have := hdiag s hs
  omega

/-- The support step of Lemma 2: `N` is even and `i - j = ±N/2` on the support. -/
theorem long_core {n N : ℕ} {P : BPoly} (h2 : 2 ≤ n) (hX : P.degreeOf 0 = n)
    (hY : P.degreeOf 1 = n) (hirr : Irreducible P)
    (hsymm : ∀ a b : ℕ, P.coeff (exponent a b) ≠ 0 → P.coeff (exponent b a) ≠ 0)
    {ζ μ : ℂ} (hζ : IsPrimitiveRoot ζ N) (hrot : rotate ζ P = C μ * P) (hNn : n < N) :
    N % 2 = 0 ∧ ∀ s ∈ P.support, s 0 = N / 2 + s 1 ∨ s 1 = N / 2 + s 0 := by
  have hN : 0 < N := by omega
  have hNz : (0 : ℤ) < N := by exact_mod_cast hN
  obtain ⟨s₀, hs₀⟩ := support_nonempty hirr.ne_zero
  have hb₀ := support_bound hX hY hs₀
  have h2d := weight_dvd hζ hN hrot hs₀ (swap_mem hsymm hs₀)
  simp only [exponent_zero, exponent_one] at h2d
  rcases small_multiple hNz h2d (by rw [abs_lt]; constructor <;> omega) with h | h | h
  · exfalso
    apply not_diagonal h2 hX hirr
    intro s hs
    have hb := support_bound hX hY hs
    have hd := weight_dvd hζ hN hrot hs hs₀
    rcases small_multiple hNz hd (by rw [abs_lt]; constructor <;> omega) with h' | h' | h' <;>
      omega
  all_goals
    refine ⟨by omega, fun s hs => ?_⟩
    have hb := support_bound hX hY hs
    have hd := weight_dvd hζ hN hrot hs hs₀
    rcases small_multiple hNz hd (by rw [abs_lt]; constructor <;> omega) with h' | h' | h' <;>
      omega

/-! ## Building `A` and `B` -/

/-- `A(t) = ∑ p_{m+k,k} t^k`. -/
noncomputable def partA (m n : ℕ) (P : BPoly) : Polynomial ℂ :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.monomial k (P.coeff (exponent (m + k) k))

/-- `B(t) = ∑ p_{k,m+k} t^k`. -/
noncomputable def partB (m n : ℕ) (P : BPoly) : Polynomial ℂ :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.monomial k (P.coeff (exponent k (m + k)))

lemma coeff_eq_zero_of_X_gt {n : ℕ} {P : BPoly} (hX : P.degreeOf 0 = n) {a b : ℕ}
    (h : n < a) : P.coeff (exponent a b) = 0 := by
  by_contra hc
  have := degreeOf_le_iff.mp hX.le _ (mem_support_iff.mpr hc)
  simp only [exponent_zero] at this
  omega

lemma coeff_eq_zero_of_Y_gt {n : ℕ} {P : BPoly} (hY : P.degreeOf 1 = n) {a b : ℕ}
    (h : n < b) : P.coeff (exponent a b) = 0 := by
  by_contra hc
  have := degreeOf_le_iff.mp hY.le _ (mem_support_iff.mpr hc)
  simp only [exponent_one] at this
  omega

lemma partA_coeff (m : ℕ) {n : ℕ} {P : BPoly} (hX : P.degreeOf 0 = n) (k : ℕ) :
    (partA m n P).coeff k = P.coeff (exponent (m + k) k) := by
  classical
  simp only [partA, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply,
    Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with hk
  · rfl
  · exact (coeff_eq_zero_of_X_gt hX (by omega)).symm

lemma partB_coeff (m : ℕ) {n : ℕ} {P : BPoly} (hY : P.degreeOf 1 = n) (k : ℕ) :
    (partB m n P).coeff k = P.coeff (exponent k (m + k)) := by
  classical
  simp only [partB, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply,
    Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with hk
  · rfl
  · exact (coeff_eq_zero_of_Y_gt hY (by omega)).symm

lemma partA_natDegree (m : ℕ) {n : ℕ} {P : BPoly} (hX : P.degreeOf 0 = n) :
    (partA m n P).natDegree ≤ n - m := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [partA_coeff m hX]
  exact coeff_eq_zero_of_X_gt hX (by omega)

lemma partB_natDegree (m : ℕ) {n : ℕ} {P : BPoly} (hY : P.degreeOf 1 = n) :
    (partB m n P).natDegree ≤ n - m := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [partB_coeff m hY]
  exact coeff_eq_zero_of_Y_gt hY (by omega)

lemma form_of_support {m n : ℕ} (hm : 0 < m) {P : BPoly} (hX : P.degreeOf 0 = n)
    (hY : P.degreeOf 1 = n) (hsupp : ∀ s ∈ P.support, s 0 = m + s 1 ∨ s 1 = m + s 0) :
    P = (X 0 : BPoly) ^ m * (xy partA m n P) + X 1 ^ m * (xy partB m n P) := by
  have key : ∀ a b : ℕ, P.coeff (exponent a b) =
      ((X 0 : BPoly) ^ m * (xy partA m n P) + X 1 ^ m * (xy partB m n P)).coeff
        (exponent a b) := by
    intro a b
    rw [coeff_add', coeff_X0_mul_xy, coeff_X1_mul_xy, partA_coeff m hX, partB_coeff m hY]
    by_cases h1 : a = m + b
    · have h2 : ¬ b = m + a := by omega
      subst h1
      simp [h2]
    · by_cases h2 : b = m + a
      · subst h2
        simp [h1]
      · simp only [h1, h2, ite_false, add_zero]
        by_contra hc
        have := hsupp _ (mem_support_iff.mpr hc)
        simp only [exponent_zero, exponent_one] at this
        omega
  ext s
  rw [exponent_self s]
  exact key _ _

/-- With constant `A` and `B` and `m ≥ 2`, the form is a sum of pure powers. -/
lemma not_irreducible_const_form {m : ℕ} (hm : 2 ≤ m) {A B : Polynomial ℂ}
    (hA : A.natDegree ≤ 0) (hB : B.natDegree ≤ 0) :
    ¬ Irreducible ((X 0 : BPoly) ^ m * (xy A) + X 1 ^ m * (xy B)) := by
  rw [Polynomial.eq_C_of_natDegree_le_zero hA, Polynomial.eq_C_of_natDegree_le_zero hB,
    Polynomial.aeval_C, Polynomial.aeval_C, algebraMap_eq]
  intro h
  apply not_irreducible_pure_powers m hm (A.coeff 0) (B.coeff 0)
  convert h using 1
  ring

end MoebiusSymmetry.M1
