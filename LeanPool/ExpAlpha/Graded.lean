/-
Copyright (c) 2026 G. V. Chudnovsky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. V. Chudnovsky
-/

-- Modified for Lean Pool.

module

public import LeanPool.ExpAlpha.Prop311
public import LeanPool.ExpAlpha.FinrankPos
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The concrete graded system (paper, Section 3.3) and Proposition 3.12.
-/

@[expose] public section

open Polynomial Module

namespace ExpAlpha
variable {K : Type*} [Field K] [CharZero K]

variable {n : ℕ} {𝔅 : Type*} [Fintype 𝔅]

/-- exponents: the function at position `(i,w)` is `P_(i,w)(x) exp(-w x)` -/
def omG (n : ℕ) (Ω : Finset K) : Fin n × Ω → K := fun p => -(p.2 : K)

open Classical in
/-- matrix of the system: `L_A = ∑_{i,β,w : b_β + w = A} c_{iβ} P_(i,w) exp(-w x)` -/
noncomputable def CmG (b : 𝔅 → K) (c : Fin n → 𝔅 → K) (Ω Γ : Finset K) :
    Matrix Γ (Fin n × Ω) K :=
  fun A p => ∑ β, if b β + (p.2 : K) = (A : K) then c p.1 β else 0

/-- `Q^(k)_i = ∑_w w^k P_(i,w)` -/
noncomputable def Qk (Ω : Finset K) (P : Fin n × Ω → K[X]) (k : ℕ) : Fin n → K[X] :=
  fun i => ∑ w : Ω, C ((w : K) ^ k) * P (i, w)

omit [CharZero K] in
theorem coe_Qk (Ω : Finset K) (P : Fin n × Ω → K[X]) (k : ℕ) (i : Fin n) :
    ((Qk Ω P k i : K[X]) : PowerSeries K) = ∑ w : Ω, (w : K) ^ k • (P (i, w) : PowerSeries K) := by
  classical
  ext j
  simp only [Qk, map_sum, Polynomial.coeff_coe, Polynomial.finsetSum_coeff,
    PowerSeries.coeff_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro w _
  rw [Polynomial.coeff_C_mul]

open Classical in
theorem Lps_term (b : 𝔅 → K) (c : Fin n → 𝔅 → K) (Ω Γ : Finset K) (P : Fin n × Ω → K[X])
    (k : ℕ) (A : Γ) :
    (A : K) ^ k • (gps (omG n Ω) P (fun p => CmG b c Ω Γ A p) 0 * E (A : K))
      = ∑ i, ∑ w : Ω, ∑ β, if b β + (w : K) = (A : K) then
          ((b β + (w : K)) ^ k * c i β) • ((P (i, w) : PowerSeries K) * E (b β)) else 0 := by
  classical
  rw [gps_zero_eq, Fintype.sum_prod_type, Finset.sum_mul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro w _
  change (A : K) ^ k • ((∑ β, if b β + (w : K) = (A : K) then c i β else 0) •
      ((P (i, w) : PowerSeries K) * E (-(w : K))) * E (A : K)) = _
  rw [Finset.sum_smul, Finset.sum_mul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro β _
  split_ifs with h
  · rw [← h, smul_mul_assoc, mul_assoc, ← E_add, smul_smul]
    have e : -(w : K) + (b β + (w : K)) = b β := by ring
    rw [e]
  · rw [zero_smul, zero_mul, smul_zero]

theorem Lps_sum (b : 𝔅 → K) (c : Fin n → 𝔅 → K) (Ω Γ : Finset K)
    (hΩ : ∀ w ∈ Ω, ∀ β, b β + w ∈ Γ) (P : Fin n × Ω → K[X]) (k : ℕ) :
    ∑ A : Γ, (A : K) ^ k • (gps (omG n Ω) P (fun p => CmG b c Ω Γ A p) 0 * E (A : K))
      = ∑ i, ∑ w : Ω, ∑ β,
          ((b β + (w : K)) ^ k * c i β) • ((P (i, w) : PowerSeries K) * E (b β)) := by
  classical
  rw [Finset.sum_congr rfl (fun A _ => Lps_term b c Ω Γ P k A)]
  refine Finset.sum_comm.trans ?_
  apply Finset.sum_congr rfl
  intro i _
  refine Finset.sum_comm.trans ?_
  apply Finset.sum_congr rfl
  intro w _
  refine Finset.sum_comm.trans ?_
  apply Finset.sum_congr rfl
  intro β _
  rw [Finset.sum_eq_single (⟨b β + (w : K), hΩ _ w.property β⟩ : Γ)]
  · exact ite_eq_left rfl
  · intro A _ hne
    exact ite_eq_right (fun h => hne (Subtype.ext h.symm))
  · intro h
    exact absurd (Finset.mem_univ _) h

omit [CharZero K] in
theorem binom_sum (b : 𝔅 → K) (c : Fin n → 𝔅 → K) (Ω : Finset K) (P : Fin n × Ω → K[X])
    (k : ℕ) :
    ∑ i, ∑ w : Ω, ∑ β, ((b β + (w : K)) ^ k * c i β) • ((P (i, w) : PowerSeries K) * E (b β))
      = ∑ m ∈ Finset.range (k + 1), ∑ i, ∑ β,
          ((b β) ^ (k - m) * (k.choose m : K) * c i β) •
            ((Qk Ω P m i : PowerSeries K) * E (b β)) := by
  classical
  have hL : ∀ (i : Fin n) (w : Ω) (β : 𝔅),
      ((b β + (w : K)) ^ k * c i β) • ((P (i, w) : PowerSeries K) * E (b β))
        = ∑ m ∈ Finset.range (k + 1), ((b β) ^ (k - m) * (k.choose m : K) * c i β * (w : K) ^ m) •
            ((P (i, w) : PowerSeries K) * E (b β)) := by
    intro i w β
    have e : (b β + (w : K)) ^ k * c i β
        = ∑ m ∈ Finset.range (k + 1), (b β) ^ (k - m) * (k.choose m : K) * c i β * (w : K) ^ m := by
      rw [show b β + (w : K) = (w : K) + b β from add_comm _ _, add_pow, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro m _
      ring
    rw [e, Finset.sum_smul]
  have hR : ∀ (m : ℕ) (i : Fin n) (β : 𝔅),
      ((b β) ^ (k - m) * (k.choose m : K) * c i β) • ((Qk Ω P m i : PowerSeries K) * E (b β))
        = ∑ w : Ω, ((b β) ^ (k - m) * (k.choose m : K) * c i β * (w : K) ^ m) •
            ((P (i, w) : PowerSeries K) * E (b β)) := by
    intro m i β
    rw [coe_Qk, Finset.sum_mul, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro w _
    rw [smul_mul_assoc, smul_smul]
  simp only [hL, hR]
  refine Eq.trans ?_ Finset.sum_comm
  apply Finset.sum_congr rfl
  intro i _
  refine Eq.trans Finset.sum_comm ?_
  refine Eq.trans ?_ Finset.sum_comm
  apply Finset.sum_congr rfl
  intro β _
  exact Finset.sum_comm

/-- for the least `k` with `Q^(k) ≠ 0`:  `∑_A A^k L_A exp(A x) = ∑_i Q^(k)_i f_i` -/
theorem sum_pow_Lps (b : 𝔅 → K) (c : Fin n → 𝔅 → K) (Ω Γ : Finset K)
    (hΩ : ∀ w ∈ Ω, ∀ β, b β + w ∈ Γ) (P : Fin n × Ω → K[X]) (k : ℕ)
    (hmin : ∀ m < k, Qk Ω P m = 0) :
    ∑ A : Γ, (A : K) ^ k • (gps (omG n Ω) P (fun p => CmG b c Ω Γ A p) 0 * E (A : K))
      = gps (om1 n b) (P1 𝔅 (Qk Ω P k)) (c1 c) 0 := by
  classical
  have h0 : ∀ m ∈ Finset.range k, (∑ i, ∑ β, ((b β) ^ (k - m) * (k.choose m : K) * c i β) •
      ((Qk Ω P m i : PowerSeries K) * E (b β))) = 0 := by
    intro m hm
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro β _
    rw [congrFun (hmin m (Finset.mem_range.mp hm)) i]
    simp
  rw [Lps_sum b c Ω Γ hΩ P k, binom_sum b c Ω P k, Finset.sum_range_succ,
    Finset.sum_eq_zero h0, zero_add, gps_zero_eq, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro β _
  change (b β ^ (k - k) * (k.choose k : K) * c i β) • ((Qk Ω P k i : PowerSeries K) * E (b β))
    = c i β • ((Qk Ω P k i : PowerSeries K) * E (b β))
  rw [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul, one_mul]

/-- if all `Q^(k)` vanish then `P = 0` -/
theorem P_eq_zero_of_Qk (Ω : Finset K) (P : Fin n × Ω → K[X]) (hall : ∀ m, Qk Ω P m = 0) :
    P = 0 := by
  classical
  funext p
  obtain ⟨i, w0⟩ := p
  ext j
  have h : ∑ w : Ω, ((P (i, w)).coeff j) • E (w : K) = 0 := by
    ext m
    have hq := congrArg (fun q : K[X] => q.coeff j) (congrFun (hall m) i)
    simp only [Qk, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_zero,
      Pi.zero_apply] at hq
    rw [map_sum, map_zero]
    have e : ∀ w : Ω, PowerSeries.coeff m (((P (i, w)).coeff j) • E (w : K))
        = ((w : K) ^ m * (P (i, w)).coeff j) / (m.factorial : K) := by
      intro w
      simp only [PowerSeries.coeff_smul, coeff_E, smul_eq_mul]
      ring
    rw [Finset.sum_congr rfl (fun w _ => e w), ← Finset.sum_div, hq, zero_div]
  have h2 := congrFun (eq_zero_of_sum_smul_E Ω (fun w => (P (i, w)).coeff j) h) w0
  simpa using h2

/-- **Proposition 3.12** (algebraic form).  In the graded system, suppose the forms `L_A` vanish
to order `T` at `0`, the conclusion of Proposition 3.11 holds for this `T`, and the core zero
estimate holds at `x0` with order `M0`.  If `u` is orthogonal to all the vectors
`(P_i^<m>(x0))_i`, `m < M0`, then `u = 0`. -/
theorem zero_estimate_graded (b : 𝔅 → K) (c : Fin n → 𝔅 → K) (Ω Γ : Finset K)
    (hΩ : ∀ w ∈ Ω, ∀ β, b β + w ∈ Γ) (P : Fin n × Ω → K[X]) (H : ℕ)
    (hdeg : ∀ p, (P p).natDegree ≤ H) (hP : P ≠ 0) (T : ℕ)
    (hrows : ∀ A : Γ, (fun p => CmG b c Ω Γ A p) ∈ vanishG (omG n Ω) P 0 T)
    (hindep : ∀ Qp : Fin n → K[X], (∀ i, (Qp i).natDegree ≤ H) → Qp ≠ 0 →
      c1 c ∈ vanishG (om1 n b) (P1 𝔅 Qp) 0 T → finrank K (LinearMap.range (QL Qp)) = n)
    (x0 : K) (M0 : ℕ) (hzero : vanishG (omG n Ω) P x0 M0 ≤ relSub (omG n Ω) P)
    (u : Fin n → K) (hu : (fun p : Fin n × Ω => u p.1) ∈ vanishG (omG n Ω) P x0 M0) :
    u = 0 := by
  classical
  have hrel := hzero hu
  have hex : ∃ k, Qk Ω P k ≠ 0 := by
    by_contra h
    push Not at h
    exact hP (P_eq_zero_of_Qk Ω P h)
  obtain ⟨k, hk, hmin⟩ : ∃ k, Qk Ω P k ≠ 0 ∧ ∀ m < k, Qk Ω P m = 0 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => not_not.mp (Nat.find_min hex hm)⟩
  have hdegQ : ∀ i, (Qk Ω P k i).natDegree ≤ H := by
    intro i
    change (∑ w : Ω, C ((w : K) ^ k) * P (i, w)).natDegree ≤ H
    exact Polynomial.natDegree_sum_le_of_forall_le _ _
      (fun w _ => (Polynomial.natDegree_C_mul_le _ _).trans (hdeg (i, w)))
  have hR : c1 c ∈ vanishG (om1 n b) (P1 𝔅 (Qk Ω P k)) 0 T := by
    rw [mem_vanishG_iff_dvd, ← sum_pow_Lps b c Ω Γ hΩ P k hmin]
    apply Finset.dvd_sum
    intro A _
    obtain ⟨q, hq⟩ := (mem_vanishG_iff_dvd _ _ _ _).mp (hrows A)
    exact ⟨(A : K) ^ k • (q * E (A : K)), by rw [hq, mul_assoc, mul_smul_comm]⟩
  have hfr := hindep (Qk Ω P k) hdegQ hk hR
  have h1 : ∀ w : Ω, ∑ i, C (u i) * P (i, w) = 0 := by
    intro w
    have h2 := hrel (-(w : K))
    rw [Fintype.sum_prod_type] at h2
    refine Eq.trans ?_ h2
    apply Finset.sum_congr rfl
    intro i _
    symm
    rw [Finset.sum_eq_single w]
    · exact ite_eq_left rfl
    · intro w' _ hne
      apply ite_eq_right
      intro h
      have h' : -(w' : K) = -(w : K) := h
      exact hne (Subtype.ext (neg_injective h'))
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hker : QL (Qk Ω P k) u = 0 := by
    rw [QL_apply]
    calc ∑ i, u i • Qk Ω P k i
        = ∑ i, ∑ w : Ω, C ((w : K) ^ k) * (C (u i) * P (i, w)) := by
          apply Finset.sum_congr rfl
          intro i _
          change u i • (∑ w : Ω, C ((w : K) ^ k) * P (i, w)) = _
          rw [Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro w _
          rw [Polynomial.smul_eq_C_mul]
          ring
      _ = ∑ w : Ω, ∑ i, C ((w : K) ^ k) * (C (u i) * P (i, w)) := Finset.sum_comm
      _ = 0 := by
          apply Finset.sum_eq_zero
          intro w _
          rw [← Finset.mul_sum, h1 w, mul_zero]
  have hrank := LinearMap.finrank_range_add_finrank_ker (QL (Qk Ω P k))
  rw [Module.finrank_fin_fun, hfr] at hrank
  by_contra hu0
  have hpos := finrank_pos_of_mem (LinearMap.ker (QL (Qk Ω P k))) u (LinearMap.mem_ker.mpr hker) hu0
  omega

end ExpAlpha
