/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113SpatialDuhamel
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
DRE11 Eq. (23) for actual finite-Hermitian exponential dynamics. The sequence
is recursively built from an initial restriction and actual onsite/bond terms.
Static commutations are explicit geometric premises, not support conclusions.
-/

@[expose] public section

open Matrix MeasureTheory Set Finset
open scoped Matrix.Norms.L2Operator Topology
namespace C113.FactorialLocality
noncomputable section
variable {n : Type*} [Fintype n] [DecidableEq n]
open C113.ThermalSpectral C113.SpatialDuhamel

/-- `H 0` is the restriction ending at the original support's right endpoint.
`H (r+1)` includes the next onsite term and the next boundary bond. -/
def hamiltonian (H₀ : Matrix n n ℂ) (h V : ℕ → Matrix n n ℂ) : ℕ → Matrix n n ℂ
  | 0 => H₀
  | r + 1 => hamiltonian H₀ h V r + h r + V r

omit [Fintype n] [DecidableEq n] in
lemma hamiltonian_hermitian {H₀ : Matrix n n ℂ} {h V : ℕ → Matrix n n ℂ}
    (hH₀ : H₀.IsHermitian) (hh : ∀ r, (h r).IsHermitian)
    (hV : ∀ r, (V r).IsHermitian) (r : ℕ) :
    (hamiltonian H₀ h V r).IsHermitian := by
  induction r with
  | zero => exact hH₀
  | succ r ih => exact (ih.add (hh r)).add (hV r)

/-- Integrating the induction majorant gives the next factorial, exactly. -/
lemma integral_factorial_step (q J t : ℝ) (k : ℕ) :
    2 * J * (∫ s : ℝ in 0..t, q * (2 * J * s) ^ (k + 1) /
      ((k + 1).factorial : ℝ)) =
      q * (2 * J * t) ^ (k + 2) / ((k + 2).factorial : ℝ) := by
  simp_rw [mul_pow]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow]
  simp only [zero_pow (Nat.succ_ne_zero _), sub_zero]
  have hfact : ((k + 2).factorial : ℝ) =
      ((k + 2 : ℕ) : ℝ) * ((k + 1).factorial : ℝ) := by
    rw [show k + 2 = (k + 1) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
  rw [hfact]
  have hf : ((k + 1).factorial : ℝ) ≠ 0 := by positivity
  have hk : ((k : ℝ) + 2) ≠ 0 := by positivity
  push_cast
  simp only [pow_succ]
  field_simp
  ring

/-- Eq. (23), successor-index form. Every premise concerns actual static
Hamiltonian data. No recursive error inequality or factorial bound is assumed.
The first boundary bond V 0 is unrestricted except for Hermiticity/norm;
only later V (r+1) must commute with H r and Q. Onsite norms are unrestricted. -/
theorem factorial_successor {H₀ Q : Matrix n n ℂ} {h V : ℕ → Matrix n n ℂ}
    {J : ℝ} (hJ : 0 ≤ J) (hH₀ : H₀.IsHermitian)
    (hh : ∀ r, (h r).IsHermitian) (hVherm : ∀ r, (V r).IsHermitian)
    (hVbound : ∀ r, ‖V r‖ ≤ J)
    (hhH : ∀ r, Commute (h r) (hamiltonian H₀ h V r))
    (hhQ : ∀ r, Commute (h r) Q)
    (hVH : ∀ r, Commute (V (r + 1)) (hamiltonian H₀ h V r))
    (hVQ : ∀ r, Commute (V (r + 1)) Q) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖tau (hamiltonian H₀ h V (k + 1)) t Q -
       tau (hamiltonian H₀ h V k) t Q‖ ≤
      ‖Q‖ * (2 * J * t) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  induction k generalizing t with
  | zero =>
      simpa [hamiltonian, mul_comm, mul_left_comm, mul_assoc] using
        restricted_base hH₀ (hh 0) (hVherm 0) Q ht hJ (hVbound 0) (hhH 0) (hhQ 0)
  | succ k ih =>
      have hstep := restricted_step
        (hamiltonian_hermitian hH₀ hh hVherm (k + 1))
        (hh (k + 1)) (hVherm (k + 1)) Q ht hJ (hVbound (k + 1))
        (hhH (k + 1)) (hhQ (k + 1)) (hVH k) (hVQ k)
      have hc : Continuous (fun s : ℝ ↦
          ‖tau (hamiltonian H₀ h V (k + 1)) s Q -
            tau (hamiltonian H₀ h V k) s Q‖) :=
        ((continuous_tau _ Q).sub (continuous_tau _ Q)).norm
      have hp : Continuous (fun s : ℝ ↦
          ‖Q‖ * (2 * J * s) ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
        fun_prop
      calc
        _ ≤ 2 * J * ∫ s : ℝ in 0..t,
            ‖tau (hamiltonian H₀ h V (k + 1)) s Q -
              tau (hamiltonian H₀ h V k) s Q‖ := by
          simpa only [hamiltonian] using hstep
        _ ≤ 2 * J * ∫ s : ℝ in 0..t,
            ‖Q‖ * (2 * J * s) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) hJ)
          exact intervalIntegral.integral_mono_on ht (hc.intervalIntegrable 0 t)
            (hp.intervalIntegrable 0 t) (fun s hs ↦ ih hs.1)
        _ = _ := integral_factorial_step ‖Q‖ J t k

/-- Eq. (23) in the original `m ≥ 1` indexing. -/
theorem factorial_nonneg {H₀ Q : Matrix n n ℂ} {h V : ℕ → Matrix n n ℂ}
    {J : ℝ} (hJ : 0 ≤ J) (hH₀ : H₀.IsHermitian)
    (hh : ∀ r, (h r).IsHermitian) (hVherm : ∀ r, (V r).IsHermitian)
    (hVbound : ∀ r, ‖V r‖ ≤ J)
    (hhH : ∀ r, Commute (h r) (hamiltonian H₀ h V r))
    (hhQ : ∀ r, Commute (h r) Q)
    (hVH : ∀ r, Commute (V (r + 1)) (hamiltonian H₀ h V r))
    (hVQ : ∀ r, Commute (V (r + 1)) Q)
    {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 ≤ t) :
    ‖tau (hamiltonian H₀ h V m) t Q -
       tau (hamiltonian H₀ h V (m - 1)) t Q‖ ≤
      ‖Q‖ * (2 * J * t) ^ m / (m.factorial : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  simpa using factorial_successor hJ hH₀ hh hVherm hVbound hhH hhQ hVH hVQ k ht

/-- Negating actual Hamiltonians reverses the real-time dynamics exactly. -/
lemma tau_neg_hamiltonian (H Q : Matrix n n ℂ) (t : ℝ) :
    tau (-H) t Q = tau H (-t) Q := by
  have he (s : ℝ) : timeExp (-H) s = timeExp H (-s) := by
    simp [timeExp, neg_mul, smul_neg, neg_smul]
  simp only [tau, he, neg_neg]

omit [Fintype n] [DecidableEq n] in
lemma hamiltonian_neg (H₀ : Matrix n n ℂ) (h V : ℕ → Matrix n n ℂ) (r : ℕ) :
    hamiltonian (-H₀) (fun k ↦ -h k) (fun k ↦ -V k) r =
      -hamiltonian H₀ h V r := by
  induction r with
  | zero => rfl
  | succ r ih =>
      simp only [hamiltonian, ih]
      abel

/-- Eq. (23) for every real time, derived via the actual reversed chain. -/
theorem factorial_successor_abs {H₀ Q : Matrix n n ℂ} {h V : ℕ → Matrix n n ℂ}
    {J : ℝ} (hJ : 0 ≤ J) (hH₀ : H₀.IsHermitian)
    (hh : ∀ r, (h r).IsHermitian) (hVherm : ∀ r, (V r).IsHermitian)
    (hVbound : ∀ r, ‖V r‖ ≤ J)
    (hhH : ∀ r, Commute (h r) (hamiltonian H₀ h V r))
    (hhQ : ∀ r, Commute (h r) Q)
    (hVH : ∀ r, Commute (V (r + 1)) (hamiltonian H₀ h V r))
    (hVQ : ∀ r, Commute (V (r + 1)) Q) (k : ℕ) (t : ℝ) :
    ‖tau (hamiltonian H₀ h V (k + 1)) t Q -
       tau (hamiltonian H₀ h V k) t Q‖ ≤
      ‖Q‖ * (2 * J * |t|) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  rcases le_total 0 t with ht | ht
  · simpa only [abs_of_nonneg ht] using
      factorial_successor hJ hH₀ hh hVherm hVbound hhH hhQ hVH hVQ k ht
  · have hc := factorial_successor
        (H₀ := -H₀) (h := fun r ↦ -h r) (V := fun r ↦ -V r) (Q := Q)
        hJ hH₀.neg (fun r ↦ (hh r).neg) (fun r ↦ (hVherm r).neg)
        (fun r ↦ by simpa only [norm_neg] using hVbound r)
        (fun r ↦ by simpa only [hamiltonian_neg] using (hhH r).neg_left.neg_right)
        (fun r ↦ (hhQ r).neg_left)
        (fun r ↦ by simpa only [hamiltonian_neg] using (hVH r).neg_left.neg_right)
        (fun r ↦ (hVQ r).neg_left) k (by linarith : 0 ≤ -t)
    simpa only [hamiltonian_neg, tau_neg_hamiltonian, neg_neg, abs_of_nonpos ht] using hc

theorem factorial_abs {H₀ Q : Matrix n n ℂ} {h V : ℕ → Matrix n n ℂ}
    {J : ℝ} (hJ : 0 ≤ J) (hH₀ : H₀.IsHermitian)
    (hh : ∀ r, (h r).IsHermitian) (hVherm : ∀ r, (V r).IsHermitian)
    (hVbound : ∀ r, ‖V r‖ ≤ J)
    (hhH : ∀ r, Commute (h r) (hamiltonian H₀ h V r))
    (hhQ : ∀ r, Commute (h r) Q)
    (hVH : ∀ r, Commute (V (r + 1)) (hamiltonian H₀ h V r))
    (hVQ : ∀ r, Commute (V (r + 1)) Q) {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    ‖tau (hamiltonian H₀ h V m) t Q -
       tau (hamiltonian H₀ h V (m - 1)) t Q‖ ≤
      ‖Q‖ * (2 * J * |t|) ^ m / (m.factorial : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  simpa using factorial_successor_abs hJ hH₀ hh hVherm hVbound hhH hhQ hVH hVQ k t

omit [Fintype n] [DecidableEq n] in
/-- The finite vector telescope, before taking the operator norm. -/
lemma telescope (A : ℕ → Matrix n n ℂ) {a b : ℕ} (hab : a ≤ b) :
    (∑ k ∈ Ico a b, (A (k + 1) - A k)) = A b - A a := by
  rw [Finset.sum_Ico_eq_sub _ hab, Finset.sum_range_sub, Finset.sum_range_sub]
  abel

/-- Actual comparison to any retained prefix, with the finite factorial tail. -/
theorem finite_prefix_nonneg {H₀ Q : Matrix n n ℂ} {h V : ℕ → Matrix n n ℂ}
    {J : ℝ} (hJ : 0 ≤ J) (hH₀ : H₀.IsHermitian)
    (hh : ∀ r, (h r).IsHermitian) (hVherm : ∀ r, (V r).IsHermitian)
    (hVbound : ∀ r, ‖V r‖ ≤ J)
    (hhH : ∀ r, Commute (h r) (hamiltonian H₀ h V r))
    (hhQ : ∀ r, Commute (h r) Q)
    (hVH : ∀ r, Commute (V (r + 1)) (hamiltonian H₀ h V r))
    (hVQ : ∀ r, Commute (V (r + 1)) Q)
    {a b : ℕ} (hab : a ≤ b) {t : ℝ} (ht : 0 ≤ t) :
    ‖tau (hamiltonian H₀ h V b) t Q - tau (hamiltonian H₀ h V a) t Q‖ ≤
      ‖Q‖ * ∑ m ∈ Ico (a + 1) (b + 1),
        (2 * J * t) ^ m / (m.factorial : ℝ) := by
  rw [← telescope (fun r ↦ tau (hamiltonian H₀ h V r) t Q) hab]
  calc
    _ ≤ ∑ k ∈ Ico a b,
        ‖tau (hamiltonian H₀ h V (k + 1)) t Q - tau (hamiltonian H₀ h V k) t Q‖ :=
      norm_sum_le _ _
    _ ≤ ∑ k ∈ Ico a b,
        ‖Q‖ * (2 * J * t) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
      exact Finset.sum_le_sum fun k _ ↦
        factorial_successor hJ hH₀ hh hVherm hVbound hhH hhQ hVH hVQ k ht
    _ = _ := by
      simp_rw [mul_div_assoc]
      rw [← Finset.mul_sum]
      congr 1
      exact Finset.sum_Ico_add' (fun m ↦ (2 * J * t) ^ m / (m.factorial : ℝ)) a b 1

/-- Finite tail for all real times, beginning at the first removed extension. -/
theorem finite_prefix_abs {H₀ Q : Matrix n n ℂ} {h V : ℕ → Matrix n n ℂ}
    {J : ℝ} (hJ : 0 ≤ J) (hH₀ : H₀.IsHermitian)
    (hh : ∀ r, (h r).IsHermitian) (hVherm : ∀ r, (V r).IsHermitian)
    (hVbound : ∀ r, ‖V r‖ ≤ J)
    (hhH : ∀ r, Commute (h r) (hamiltonian H₀ h V r))
    (hhQ : ∀ r, Commute (h r) Q)
    (hVH : ∀ r, Commute (V (r + 1)) (hamiltonian H₀ h V r))
    (hVQ : ∀ r, Commute (V (r + 1)) Q) {a b : ℕ} (hab : a ≤ b) (t : ℝ) :
    ‖tau (hamiltonian H₀ h V b) t Q - tau (hamiltonian H₀ h V a) t Q‖ ≤
      ‖Q‖ * ∑ m ∈ Ico (a + 1) (b + 1),
        (2 * J * |t|) ^ m / (m.factorial : ℝ) := by
  rw [← telescope (fun r ↦ tau (hamiltonian H₀ h V r) t Q) hab]
  calc
    _ ≤ ∑ k ∈ Ico a b,
        ‖tau (hamiltonian H₀ h V (k + 1)) t Q - tau (hamiltonian H₀ h V k) t Q‖ :=
      norm_sum_le _ _
    _ ≤ ∑ k ∈ Ico a b,
        ‖Q‖ * (2 * J * |t|) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
      exact Finset.sum_le_sum fun k _ ↦
        factorial_successor_abs hJ hH₀ hh hVherm hVbound hhH hhQ hVH hVQ k t
    _ = _ := by
      simp_rw [mul_div_assoc]
      rw [← Finset.mul_sum]
      congr 1
      exact Finset.sum_Ico_add' (fun m ↦ (2 * J * |t|) ^ m / (m.factorial : ℝ)) a b 1

/-- The source radius convention: retain `R-1` extensions, so the first term
in the tail is `m=R`. This is the one-cut finite form of DRE11 Eq. (24). -/
theorem finite_chain_tail {H₀ Q : Matrix n n ℂ} {h V : ℕ → Matrix n n ℂ}
    {J : ℝ} (hJ : 0 ≤ J) (hH₀ : H₀.IsHermitian)
    (hh : ∀ r, (h r).IsHermitian) (hVherm : ∀ r, (V r).IsHermitian)
    (hVbound : ∀ r, ‖V r‖ ≤ J)
    (hhH : ∀ r, Commute (h r) (hamiltonian H₀ h V r))
    (hhQ : ∀ r, Commute (h r) Q)
    (hVH : ∀ r, Commute (V (r + 1)) (hamiltonian H₀ h V r))
    (hVQ : ∀ r, Commute (V (r + 1)) Q)
    {R M : ℕ} (hR : 1 ≤ R) (hRM : R - 1 ≤ M) (t : ℝ) :
    ‖tau (hamiltonian H₀ h V M) t Q - tau (hamiltonian H₀ h V (R - 1)) t Q‖ ≤
      ‖Q‖ * min 2 (∑ m ∈ Ico R (M + 1), (2 * J * |t|) ^ m / (m.factorial : ℝ)) := by
  have htail := finite_prefix_abs hJ hH₀ hh hVherm hVbound hhH hhQ hVH hVQ hRM t
  have hi : R - 1 + 1 = R := by omega
  rw [hi] at htail
  have htrivial :
      ‖tau (hamiltonian H₀ h V M) t Q - tau (hamiltonian H₀ h V (R - 1)) t Q‖ ≤
        ‖Q‖ * 2 := by
    calc
      _ ≤ ‖tau (hamiltonian H₀ h V M) t Q‖ +
          ‖tau (hamiltonian H₀ h V (R - 1)) t Q‖ := norm_sub_le _ _
      _ = ‖Q‖ * 2 := by
        rw [norm_tau (hamiltonian_hermitian hH₀ hh hVherm M),
          norm_tau (hamiltonian_hermitian hH₀ hh hVherm (R - 1))]
        ring
  rw [mul_min_of_nonneg 2
    (∑ m ∈ Ico R (M + 1), (2 * J * |t|) ^ m / (m.factorial : ℝ)) (norm_nonneg Q)]
  exact le_min htrivial htail

end
end C113.FactorialLocality
