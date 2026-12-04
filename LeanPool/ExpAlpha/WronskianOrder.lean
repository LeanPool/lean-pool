/-
Copyright (c) 2026 G. V. Chudnovsky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. V. Chudnovsky
-/

-- Modified for Lean Pool.

module

public import LeanPool.ExpAlpha.Wronskian
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Tactic.Polynomial.Basic

/-!
# Paper, Lemma 3.4, second step: vanishing at 0 forces a power of X to divide the Wronskian
determinant.
-/

@[expose] public section

open Polynomial

namespace ExpAlpha
variable {K : Type*} [Field K] [CharZero K]

/-- the formal power series `exp (w x)` -/
noncomputable def E (w : K) : PowerSeries K := PowerSeries.mk fun n => w ^ n / (n.factorial : K)

omit [CharZero K] in
theorem coeff_E (w : K) (n : ℕ) : PowerSeries.coeff n (E w) = w ^ n / (n.factorial : K) := by
  classical
  unfold E
  rw [PowerSeries.coeff_mk]

theorem derivative_E (w : K) : PowerSeries.derivative (E w) = PowerSeries.C w * E w := by
  classical
  ext n
  rw [PowerSeries.coeff_derivative, coeff_E, PowerSeries.coeff_C_mul, coeff_E]
  have h : ((n + 1).factorial : K) = ((n : K) + 1) * (n.factorial : K) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have h1 : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h2 : ((n : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [h, pow_succ]
  field_simp

theorem isUnit_E (w : K) : IsUnit (E w) := by
  classical
  rw [PowerSeries.isUnit_iff_constantCoeff]
  have h : PowerSeries.constantCoeff (E w) = 1 := by
    simp [E]
  rw [h]
  exact isUnit_one

variable {ι : Type*} [Fintype ι]

/-- the power series of the `m`-th derivative of `P_α exp(ω_α x)` -/
noncomputable def fps (ω : ι → K) (P : ι → K[X]) (m : ℕ) (α : ι) : PowerSeries K :=
  ((Q ω P m α : K[X]) : PowerSeries K) * E (ω α)

omit [Fintype ι] in
theorem derivative_fps (ω : ι → K) (P : ι → K[X]) (m : ℕ) (α : ι) :
    PowerSeries.derivative (fps ω P m α) = fps ω P (m + 1) α := by
  classical
  unfold fps
  rw [Derivation.leibniz, derivative_E, PowerSeries.derivative_coe, Q_succ]
  simp only [smul_eq_mul, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C]
  ring

omit [Fintype ι] in
theorem coeff_zero_fps (ω : ι → K) (P : ι → K[X]) (m : ℕ) (α : ι) :
    PowerSeries.coeff 0 (fps ω P m α) = (Q ω P m α).coeff 0 := by
  classical
  unfold fps
  rw [PowerSeries.coeff_mul]
  simp [coeff_E, Polynomial.coeff_coe]

/-- a constant-coefficient combination of the columns -/
noncomputable def gps (ω : ι → K) (P : ι → K[X]) (lam : ι → K) (m : ℕ) : PowerSeries K :=
  ∑ α, lam α • fps ω P m α

theorem derivative_gps (ω : ι → K) (P : ι → K[X]) (lam : ι → K) (m : ℕ) :
    PowerSeries.derivative (gps ω P lam m) = gps ω P lam (m + 1) := by
  classical
  unfold gps
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro α _
  rw [Derivation.map_smul, derivative_fps]

theorem coeff_zero_gps (ω : ι → K) (P : ι → K[X]) (lam : ι → K) (m : ℕ) :
    PowerSeries.coeff 0 (gps ω P lam m) = ∑ α, lam α * (Q ω P m α).coeff 0 := by
  classical
  unfold gps
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro α _
  rw [map_smul, coeff_zero_fps, smul_eq_mul]

theorem coeff_gps (ω : ι → K) (P : ι → K[X]) (lam : ι → K) :
    ∀ (j m : ℕ), PowerSeries.coeff j (gps ω P lam m) * (j.factorial : K)
      = PowerSeries.coeff 0 (gps ω P lam (m + j)) := by
  classical
  intro j
  induction j with
  | zero => intro m; simp
  | succ j ih =>
    intro m
    have h1 := PowerSeries.coeff_derivative (gps ω P lam m) j
    rw [derivative_gps] at h1
    have h2 := ih (m + 1)
    have e : m + (j + 1) = m + 1 + j := by omega
    rw [e, ← h2, h1, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    ring

theorem X_pow_dvd_gps (ω : ι → K) (P : ι → K[X]) (lam : ι → K) (T : ℕ)
    (hv : ∀ m < T, ∑ α, lam α * (Q ω P m α).coeff 0 = 0) (m : ℕ) :
    PowerSeries.X ^ (T - m) ∣ gps ω P lam m := by
  classical
  rw [PowerSeries.X_pow_dvd_iff]
  intro j hj
  have h := coeff_gps ω P lam j m
  rw [coeff_zero_gps, hv (m + j) (by omega)] at h
  have hf : (j.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  exact (mul_eq_zero.mp h).resolve_right hf

/-- **Divisibility.**  If the columns `j ∈ S` of an invertible constant matrix `G` give combinations
vanishing to order `T` at `0`, then `X ^ (|S| (T - (d-1)))` divides the Wronskian determinant. -/
theorem X_pow_dvd_det {d : ℕ} (ω : Fin d → K) (P : Fin d → K[X])
    (G : Matrix (Fin d) (Fin d) K) (hG : G.det ≠ 0) (S : Finset (Fin d)) (T : ℕ)
    (hS : ∀ j ∈ S, ∀ m < T, ∑ α, G α j * (Q ω P m α).coeff 0 = 0) :
    X ^ (S.card * (T - (d - 1))) ∣ (Matrix.of fun (m : Fin d) (α : Fin d) => Q ω P m α).det := by
  classical
  -- power series matrices
  have hMdet : (Matrix.of fun (m : Fin d) (α : Fin d) => fps ω P m α).det
      = (∏ α, E (ω α)) *
        (((Matrix.of fun (m : Fin d) (α : Fin d) => Q ω P m α).det : K[X]) : PowerSeries K) := by
    have h1 : (Matrix.of fun (m : Fin d) (α : Fin d) => fps ω P m α)
        = Matrix.of fun (m : Fin d) (α : Fin d) => (fun α => E (ω α)) α *
            (Matrix.of fun (m : Fin d) (α : Fin d) =>
              ((Q ω P m α : K[X]) : PowerSeries K)) m α := by
      apply Matrix.ext
      intro m α
      simp only [Matrix.of_apply, fps]
      ring
    have h2 := RingHom.map_det (Polynomial.coeToPowerSeries.ringHom (R := K))
      (Matrix.of fun (m : Fin d) (α : Fin d) => Q ω P m α)
    rw [h1, Matrix.det_mul_row]
    congr 1
    exact h2.symm
  have hGdet : ((algebraMap K (PowerSeries K)).mapMatrix G).det =
      algebraMap K (PowerSeries K) G.det :=
    (RingHom.map_det (algebraMap K (PowerSeries K)) G).symm
  have hentry : ∀ (m j : Fin d),
      ((Matrix.of fun (m : Fin d) (α : Fin d) => fps ω P m α) *
        (algebraMap K (PowerSeries K)).mapMatrix G) m j = gps ω P (fun α => G α j) m := by
    intro m j
    simp only [Matrix.mul_apply, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, gps,
      Algebra.smul_def]
    apply Finset.sum_congr rfl
    intro α _
    ring
  have hdvd : ∀ (m j : Fin d), ∃ q : PowerSeries K,
      ((Matrix.of fun (m : Fin d) (α : Fin d) => fps ω P m α) *
        (algebraMap K (PowerSeries K)).mapMatrix G) m j
        = (if j ∈ S then PowerSeries.X ^ (T - (d - 1)) else 1) * q := by
    intro m j
    by_cases hj : j ∈ S
    · have h1 : PowerSeries.X ^ (T - (m : ℕ)) ∣ gps ω P (fun α => G α j) m :=
        X_pow_dvd_gps ω P (fun α => G α j) T (hS j hj) m
      have h2 : PowerSeries.X ^ (T - (d - 1)) ∣ (PowerSeries.X : PowerSeries K) ^ (T - (m : ℕ)) :=
        pow_dvd_pow _ (by have := m.isLt; omega)
      obtain ⟨q, hq⟩ := h2.trans h1
      exact ⟨q, by rw [hentry, hq, ite_eq_left hj]⟩
    · exact ⟨_, by rw [ite_eq_right hj, one_mul]⟩
  choose A' hA' using hdvd
  have hfac : (Matrix.of fun (m : Fin d) (α : Fin d) => fps ω P m α) *
        (algebraMap K (PowerSeries K)).mapMatrix G
      = Matrix.of fun (m : Fin d) (j : Fin d) =>
          (fun j => if j ∈ S then PowerSeries.X ^ (T - (d - 1)) else (1 : PowerSeries K)) j *
            (Matrix.of A') m j := by
    apply Matrix.ext
    intro m j
    simp only [Matrix.of_apply]
    exact hA' m j
  have hprod : (∏ j : Fin d, if j ∈ S then PowerSeries.X ^ (T - (d - 1)) else (1 : PowerSeries K))
      = PowerSeries.X ^ (S.card * (T - (d - 1))) := by
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, ← pow_mul, mul_comm]
  have hdet : (Matrix.of fun (m : Fin d) (α : Fin d) => fps ω P m α).det *
        algebraMap K (PowerSeries K) G.det
      = PowerSeries.X ^ (S.card * (T - (d - 1))) * (Matrix.of A').det := by
    rw [← hGdet, ← Matrix.det_mul, hfac, Matrix.det_mul_row, hprod]
  have hu1 : IsUnit (algebraMap K (PowerSeries K) G.det) :=
    (isUnit_iff_ne_zero.mpr hG).map (algebraMap K (PowerSeries K))
  have hu2 : IsUnit (∏ α, E (ω α)) :=
    Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one
      (fun α _ => isUnit_E (ω α))
  have h3 : PowerSeries.X ^ (S.card * (T - (d - 1))) ∣
      (Matrix.of fun (m : Fin d) (α : Fin d) => fps ω P m α).det :=
    (IsUnit.dvd_mul_right hu1).mp (hdet ▸ dvd_mul_right _ _)
  rw [hMdet] at h3
  have h4 := (IsUnit.dvd_mul_left hu2).mp h3
  rw [Polynomial.X_pow_dvd_iff]
  intro k hk
  have h5 := PowerSeries.X_pow_dvd_iff.mp h4 k hk
  rwa [Polynomial.coeff_coe] at h5

end ExpAlpha
