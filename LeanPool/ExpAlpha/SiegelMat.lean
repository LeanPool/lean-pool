/-
Copyright (c) 2026 G. V. Chudnovsky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. V. Chudnovsky
-/

-- Modified for Lean Pool.

module

public import LeanPool.ExpAlpha.PSRel
public import LeanPool.ExpAlpha.DoubleSum

/-!
# The matrix of the Siegel system.  Unknowns ξ_{j,k} ∈ R (j < d, k ≤ H);  g_{a,k} = ∑_j s_j(a)
ξ_{j,k}; P_a = ∑_k φ(g_{a,k}) x^k / k!.  The (A,m) equation is  m! D^m [x^m] L_A = 0.
-/

@[expose] public section

open Polynomial

namespace ExpAlpha
variable {K : Type*} [Field K] [CharZero K] {R : Type*} [CommRing R] (φ : R →+* K)
variable {ι γ : Type*} [Fintype ι] [Fintype γ] {d : ℕ}

/-- `P_a = ∑_{k ≤ H} φ(g_{a,k}) x^k / k!` -/
noncomputable def polyOf (g : ι → ℕ → R) (H : ℕ) : ι → K[X] :=
  fun a => ∑ k ∈ Finset.range (H + 1), C (φ (g a k) / (k.factorial : K)) * X ^ k

omit [CharZero K] [Fintype ι] in
theorem coeff_polyOf (g : ι → ℕ → R) (H : ℕ) (hg : ∀ a k, H < k → g a k = 0) (a : ι) (k : ℕ) :
    (polyOf φ g H a).coeff k = φ (g a k) / (k.factorial : K) := by
  classical
  have h1 : ∀ n, (C (φ (g a n) / (n.factorial : K)) * X ^ n : K[X]).coeff k
      = if k = n then φ (g a n) / (n.factorial : K) else 0 := by
    intro n
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs <;> simp
  change (∑ n ∈ Finset.range (H + 1), C (φ (g a n) / (n.factorial : K)) * X ^ n : K[X]).coeff k = _
  rw [Polynomial.finsetSum_coeff, Finset.sum_congr rfl (fun n _ => h1 n), Finset.sum_ite_eq]
  by_cases hk : k ≤ H
  · rw [ite_eq_left (Finset.mem_range.mpr (by omega))]
  · rw [ite_eq_right (fun h => hk (by have := Finset.mem_range.mp h; omega)), hg a k (by omega),
      map_zero, zero_div]

omit [CharZero K] [Fintype ι] in
theorem natDegree_polyOf_le (g : ι → ℕ → R) (H : ℕ) (a : ι) : (polyOf φ g H a).natDegree ≤ H := by
  classical
  change (∑ n ∈ Finset.range (H + 1), C (φ (g a n) / (n.factorial : K)) * X ^ n : K[X]).natDegree ≤
    H
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro n hn
  have h := Finset.mem_range.mp hn
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)

/-- `m! D^m [x^m] (∑_a lam_a P_a exp(ω_a x))` as an integral expression -/
theorem coeff_gps_polyOf (ω : ι → K) (D : K) (g : ι → ℕ → R) (H : ℕ)
    (hg : ∀ a k, H < k → g a k = 0) (lam : ι → K) (m : ℕ) :
    (m.factorial : K) * D ^ m * PowerSeries.coeff m (gps ω (polyOf φ g H) lam 0)
      = ∑ a, lam a * ∑ k ∈ Finset.range (m + 1),
          (m.choose k : K) * D ^ k * φ (g a k) * (D * ω a) ^ (m - k) := by
  classical
  rw [gps_zero_eq, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_smul, smul_eq_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i ((polyOf φ g H a : K[X]) : PowerSeries K)
        * PowerSeries.coeff j (E (ω a))) m]
  have key : ∀ k ∈ Finset.range (m + 1),
      (m.factorial : K) * D ^ m * (PowerSeries.coeff k ((polyOf φ g H a : K[X]) : PowerSeries K)
        * PowerSeries.coeff (m - k) (E (ω a)))
      = (m.choose k : K) * D ^ k * φ (g a k) * (D * ω a) ^ (m - k) := by
    intro k hk
    have hk' : k ≤ m := by
      have := Finset.mem_range.mp hk
      omega
    rw [Polynomial.coeff_coe, coeff_polyOf φ g H hg, coeff_E]
    have hch : (m.factorial : K)
        = (m.choose k : K) * (k.factorial : K) * ((m - k).factorial : K) := by
      exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hk').symm
    have hD : D ^ m = D ^ k * D ^ (m - k) := by
      rw [← pow_add]
      congr 1
      omega
    have hk0 : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hm0 : ((m - k).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hch, hD, mul_pow]
    field_simp
  have hs : ∑ k ∈ Finset.range (m + 1),
      (m.factorial : K) * D ^ m * (PowerSeries.coeff k ((polyOf φ g H a : K[X]) : PowerSeries K)
        * PowerSeries.coeff (m - k) (E (ω a)))
      = ∑ k ∈ Finset.range (m + 1), (m.choose k : K) * D ^ k * φ (g a k) * (D * ω a) ^ (m - k) :=
    Finset.sum_congr rfl key
  rw [← hs, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

omit [Fintype ι] in
/-- the same sum over `k ≤ H` instead of `k ≤ m` -/
theorem sum_range_F (ω : ι → K) (D : K) (g : ι → ℕ → R) (H : ℕ)
    (hg : ∀ a k, H < k → g a k = 0) (m : ℕ) (a : ι) :
    ∑ k ∈ Finset.range (m + 1), (m.choose k : K) * D ^ k * φ (g a k) * (D * ω a) ^ (m - k)
      = ∑ k ∈ Finset.range (H + 1), (m.choose k : K) * D ^ k * φ (g a k) * (D * ω a) ^ (m - k) := by
  classical
  have h1 : ∀ k, m + 1 ≤ k →
      (m.choose k : K) * D ^ k * φ (g a k) * (D * ω a) ^ (m - k) = 0 := by
    intro k hk
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp
  have h2 : ∀ k, H + 1 ≤ k →
      (m.choose k : K) * D ^ k * φ (g a k) * (D * ω a) ^ (m - k) = 0 := by
    intro k hk
    rw [hg a k (by omega)]
    simp
  exact (range_sum_eq _ (m + 1) (max (m + 1) (H + 1)) h1 (le_max_left _ _)).symm.trans
    (range_sum_eq _ (H + 1) (max (m + 1) (H + 1)) h2 (le_max_right _ _))

/-- the matrix of the Siegel system -/
noncomputable def sMat (D : R) (ωI : ι → R) (CI : Matrix γ ι R) (s : Fin d → ι → R) (H T : ℕ)
    (γ0 : Finset γ) : Matrix (γ0 × Fin T) (Fin d × Fin (H + 1)) R :=
  fun r c => ((r.2.val.choose c.2.val : ℕ) : R) * D ^ c.2.val *
    ∑ a, CI (r.1 : γ) a * s c.1 a * (ωI a) ^ (r.2.val - c.2.val)

/-- `g_{a,k} = ∑_j s_j(a) ξ_{j,k}` -/
noncomputable def gOf (s : Fin d → ι → R) (H : ℕ) (ξ : Fin d × Fin (H + 1) → R) : ι → ℕ → R :=
  fun a k => if h : k < H + 1 then ∑ j, s j a * ξ (j, ⟨k, h⟩) else 0

omit [Fintype ι] in
theorem gOf_zero (s : Fin d → ι → R) (H : ℕ) (ξ : Fin d × Fin (H + 1) → R) (a : ι) (k : ℕ)
    (hk : H < k) : gOf s H ξ a k = 0 := by
  classical
  unfold gOf
  rw [dite_eq_right (by omega)]

omit [Fintype ι] in
theorem gOf_fin (s : Fin d → ι → R) (H : ℕ) (ξ : Fin d × Fin (H + 1) → R) (a : ι)
    (k : Fin (H + 1)) : gOf s H ξ a k.val = ∑ j, s j a * ξ (j, k) := by
  classical
  unfold gOf
  rw [dite_eq_left k.isLt]

omit [Fintype γ] in
/-- **The Siegel equations.**  `φ((M ξ)_(A,m)) = m! D^m [x^m] L_A`. -/
theorem mulVec_sMat (ω : ι → K) (Cm : Matrix γ ι K) (D : R) (ωI : ι → R) (CI : Matrix γ ι R)
    (hωI : ∀ a, φ (ωI a) = φ D * ω a) (hCI : ∀ A a, φ (CI A a) = Cm A a)
    (s : Fin d → ι → R) (H T : ℕ) (γ0 : Finset γ) (ξ : Fin d × Fin (H + 1) → R)
    (r : γ0 × Fin T) :
    φ ((sMat D ωI CI s H T γ0).mulVec ξ r)
      = (r.2.val.factorial : K) * (φ D) ^ r.2.val * PowerSeries.coeff r.2.val
          (gps ω (polyOf φ (gOf s H ξ) H) (fun a => Cm (r.1 : γ) a) 0) := by
  classical
  obtain ⟨A, m⟩ := r
  have hL : φ ((sMat D ωI CI s H T γ0).mulVec ξ (A, m))
      = ∑ j, ∑ k : Fin (H + 1), ∑ a, (m.val.choose k.val : K) * φ D ^ k.val *
          (Cm (A : γ) a * φ (s j a) * (φ D * ω a) ^ (m.val - k.val)) * φ (ξ (j, k)) := by
    change φ (∑ c : Fin d × Fin (H + 1), sMat D ωI CI s H T γ0 (A, m) c * ξ c) = _
    rw [map_sum, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    change φ (((m.val.choose k.val : ℕ) : R) * D ^ k.val *
      (∑ a, CI (A : γ) a * s j a * (ωI a) ^ (m.val - k.val)) * ξ (j, k)) = _
    rw [map_mul, map_mul, map_mul, map_natCast, map_pow, map_sum, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    have e : φ (CI (A : γ) a * s j a * (ωI a) ^ (m.val - k.val))
        = Cm (A : γ) a * φ (s j a) * (φ D * ω a) ^ (m.val - k.val) := by
      rw [map_mul, map_mul, map_pow, hCI, hωI]
    rw [e]
  have hR : ∀ a, Cm (A : γ) a * ∑ k ∈ Finset.range (H + 1),
        (m.val.choose k : K) * φ D ^ k * φ (gOf s H ξ a k) * (φ D * ω a) ^ (m.val - k)
      = ∑ k : Fin (H + 1), ∑ j, (m.val.choose k.val : K) * φ D ^ k.val *
          (Cm (A : γ) a * φ (s j a) * (φ D * ω a) ^ (m.val - k.val)) * φ (ξ (j, k)) := by
    intro a
    rw [Finset.sum_range, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    change Cm (A : γ) a * ((m.val.choose k.val : K) * φ D ^ k.val * φ (gOf s H ξ a k.val)
      * (φ D * ω a) ^ (m.val - k.val)) = _
    rw [gOf_fin, map_sum]
    simp only [Finset.mul_sum, Finset.sum_mul, map_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  change φ ((sMat D ωI CI s H T γ0).mulVec ξ (A, m))
      = (m.val.factorial : K) * (φ D) ^ m.val * PowerSeries.coeff m.val
          (gps ω (polyOf φ (gOf s H ξ) H) (fun a => Cm (A : γ) a) 0)
  rw [hL, coeff_gps_polyOf φ ω (φ D) (gOf s H ξ) H (gOf_zero s H ξ) (fun a => Cm (A : γ) a) m.val]
  have hsum : ∑ a, (fun a => Cm (A : γ) a) a * ∑ k ∈ Finset.range (m.val + 1),
        (m.val.choose k : K) * φ D ^ k * φ (gOf s H ξ a k) * (φ D * ω a) ^ (m.val - k)
      = ∑ a, ∑ k : Fin (H + 1), ∑ j, (m.val.choose k.val : K) * φ D ^ k.val *
          (Cm (A : γ) a * φ (s j a) * (φ D * ω a) ^ (m.val - k.val)) * φ (ξ (j, k)) := by
    apply Finset.sum_congr rfl
    intro a _
    change Cm (A : γ) a * _ = _
    rw [sum_range_F φ ω (φ D) (gOf s H ξ) H (gOf_zero s H ξ) m.val a, hR a]
  rw [hsum]
  refine (Finset.sum_congr rfl (fun j _ => Finset.sum_comm)).trans ?_
  refine Finset.sum_comm.trans ?_
  exact Finset.sum_congr rfl (fun a _ => Finset.sum_comm)

end ExpAlpha
