/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic

/-!
# Full-charge central-sector moment induction

This is a conditional finite-dimensional operator engine for Original Lemma 1 /
DRE1 §3.3.  `Q ^ n` is always computed on the FULL catalyst index type `C`.
`P` need not commute with `Q`.  The consumed-source construction of `W`, its
binomial moment identity, and the faithful-support/fixed-algebra theorem are
explicit premises, to be joined to separate prerequisites.

`E` includes the consumed output and an inert purifying reference, after a
fixed tensor reindexing; `B` is the corresponding output charge tensored with
the identity on that reference. No invariant purification is required.
-/

@[expose] public section

open scoped BigOperators Kronecker

namespace C126FullChargeInduction

variable {C E : Type*} [Fintype C] [DecidableEq C] [Fintype E] [DecidableEq E]

/-- Full-space pullback of a product observable. -/
def pullback (W : Matrix (C × E) C ℂ) (A : Matrix C C ℂ)
    (D : Matrix E E ℂ) : Matrix C C ℂ :=
  W.conjTranspose * (A ⊗ₖ D) * W

/-- The restricted dual channel, embedded by zero outside recurrent support. -/
def recurrentDual (P : Matrix C C ℂ) (W : Matrix (C × E) C ℂ)
    (X : Matrix C C ℂ) : Matrix C C ℂ :=
  P * pullback W X (1 : Matrix E E ℂ) * P

/-- Explicit physical/algebraic interfaces.  None assert cross-power separation.
The fixed-centrality field is the required consequence of a faithful stationary
channel's fixed algebra, restricted to P-supported observables.  Minimality of
the two central sectors is unnecessary for this algebraic implication. -/
structure Hypotheses where
  /-- The recurrent support projection. -/
  P : Matrix C C ℂ
  /-- The catalyst charge matrix. -/
  Q : Matrix C C ℂ
  /-- The projection onto the first sector of the recurrent support. -/
  Pa : Matrix C C ℂ
  /-- The projection onto the second sector of the recurrent support. -/
  Pb : Matrix C C ℂ
  /-- The charge matrix of the output environment. -/
  B : Matrix E E ℂ
  /-- The dilation isometry into the catalyst and environment indices. -/
  W : Matrix (C × E) C ℂ
  /-- The scalar sequence specifying the environment charge moments in the induction. -/
  mu : ℕ → ℂ
  charge_hermitian : Q.conjTranspose = Q
  output_charge_hermitian : B.conjTranspose = B
  support_hermitian : P.conjTranspose = P
  support_idempotent : P * P = P
  sectorA_hermitian : Pa.conjTranspose = Pa
  sectorB_hermitian : Pb.conjTranspose = Pb
  sectorA_idempotent : Pa * Pa = Pa
  sectorB_idempotent : Pb * Pb = Pb
  sectorA_supported : P * Pa = Pa
  sectorB_supported : Pb * P = Pb
  distinct_orthogonal : Pb * Pa = 0
  isometry : W.conjTranspose * W = 1
  sectorA_preserved : (Pa ⊗ₖ (1 : Matrix E E ℂ)) * W * P = W * Pa
  sectorB_preserved : (Pb ⊗ₖ (1 : Matrix E E ℂ)) * W * P = W * Pb
  mu_zero : mu 0 = 1
  conserved_moments : ∀ n : ℕ,
    (∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) •
      pullback W (Q ^ k) (B ^ (n - k))) =
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) • (mu (n - k) • Q ^ k)
  fixed_centrality : ∀ X : Matrix C C ℂ,
    P * X * P = X → recurrentDual P W X = X → Pa * X = X * Pa

variable (h : Hypotheses (C := C) (E := E))

/-- Adjoint sector preservation is derived, rather than separately postulated. -/
theorem adjoint_sectorA :
    h.Pa * h.W.conjTranspose =
      h.P * h.W.conjTranspose * (h.Pa ⊗ₖ (1 : Matrix E E ℂ)) := by
  have ht := congrArg Matrix.conjTranspose h.sectorA_preserved
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, h.support_hermitian, h.sectorA_hermitian,
    Matrix.mul_assoc] using ht.symm

/-- Lifting two sector projectors sandwiches the FULL charge power. -/
theorem lifted_sandwich (A : Matrix C C ℂ) (D : Matrix E E ℂ) :
    (h.Pa ⊗ₖ (1 : Matrix E E ℂ)) * (A ⊗ₖ D) *
      (h.Pb ⊗ₖ (1 : Matrix E E ℂ)) = (h.Pa * A * h.Pb) ⊗ₖ D := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [Matrix.one_mul, Matrix.mul_one]

/-- Moving recurrent-sector projectors through W retains every transient
excursion inside A.  In particular one may set A = Q^k on full C. -/
theorem sandwich_pullback (A : Matrix C C ℂ) (D : Matrix E E ℂ) :
    h.Pa * pullback h.W A D * h.Pb =
      h.P * pullback h.W (h.Pa * A * h.Pb) D * h.P := by
  unfold pullback
  calc
    h.Pa * (h.W.conjTranspose * (A ⊗ₖ D) * h.W) * h.Pb =
        (h.Pa * h.W.conjTranspose) * (A ⊗ₖ D) * (h.W * h.Pb) := by
          simp only [Matrix.mul_assoc]
    _ = (h.P * h.W.conjTranspose * (h.Pa ⊗ₖ (1 : Matrix E E ℂ))) *
        (A ⊗ₖ D) * ((h.Pb ⊗ₖ (1 : Matrix E E ℂ)) * h.W * h.P) := by
          rw [adjoint_sectorA h, ← h.sectorB_preserved]
    _ = h.P * h.W.conjTranspose *
        ((h.Pa ⊗ₖ (1 : Matrix E E ℂ)) * (A ⊗ₖ D) *
          (h.Pb ⊗ₖ (1 : Matrix E E ℂ))) * h.W * h.P := by
          simp only [Matrix.mul_assoc]
    _ = h.P * (h.W.conjTranspose * ((h.Pa * A * h.Pb) ⊗ₖ D) * h.W) * h.P := by
          rw [lifted_sandwich h]
          simp only [Matrix.mul_assoc]

/-- A vanishing full cross block kills the corresponding environmental-moment
term even if A visits the transient complement of P. -/
theorem sandwich_pullback_zero (A : Matrix C C ℂ) (D : Matrix E E ℂ)
    (hzero : h.Pa * A * h.Pb = 0) :
    h.Pa * pullback h.W A D * h.Pb = 0 := by
  rw [sandwich_pullback h, hzero]
  simp only [pullback, Matrix.zero_kronecker, Matrix.mul_zero, Matrix.zero_mul]

/-- Every full-power cross block is supported on P; no P-Q commutation occurs. -/
theorem cross_supported (n : ℕ) :
    h.P * (h.Pa * h.Q ^ n * h.Pb) * h.P = h.Pa * h.Q ^ n * h.Pb := by
  calc
    h.P * (h.Pa * h.Q ^ n * h.Pb) * h.P =
        (h.P * h.Pa) * h.Q ^ n * (h.Pb * h.P) := by
          simp only [Matrix.mul_assoc]
    _ = h.Pa * h.Q ^ n * h.Pb := by
          rw [h.sectorA_supported, h.sectorB_supported]

/-- At induction step n, the conserved binomial identity loses precisely its
lower powers and yields the compressed off-sector fixed-point equation. -/
theorem cross_fixed_of_lower (n : ℕ)
    (hlower : ∀ k < n, h.Pa * h.Q ^ k * h.Pb = 0) :
    recurrentDual h.P h.W (h.Pa * h.Q ^ n * h.Pb) = h.Pa * h.Q ^ n * h.Pb := by
  have hm := congrArg (fun X : Matrix C C ℂ => h.Pa * X * h.Pb)
    (h.conserved_moments n)
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul] at hm
  have hleft :
      (∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) •
        (h.Pa * pullback h.W (h.Q ^ k) (h.B ^ (n - k)) * h.Pb)) =
        recurrentDual h.P h.W (h.Pa * h.Q ^ n * h.Pb) := by
    rw [Finset.sum_eq_single n]
    · simp only [Nat.choose_self, Nat.cast_one, one_smul, Nat.sub_self, pow_zero,
        sandwich_pullback h, recurrentDual]
    · intro k hk hkn
      have hlt : k < n := lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) hkn
      rw [sandwich_pullback_zero h _ _ (hlower k hlt)]
      simp only [smul_zero]
    · intro hn
      exact (hn (Finset.mem_range.mpr (Nat.lt_succ_self n))).elim
  have hright :
      (∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) •
        (h.mu (n - k) • (h.Pa * h.Q ^ k * h.Pb))) = h.Pa * h.Q ^ n * h.Pb := by
    rw [Finset.sum_eq_single n]
    · simp only [Nat.choose_self, Nat.cast_one, one_smul, Nat.sub_self, h.mu_zero]
    · intro k hk hkn
      have hlt : k < n := lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) hkn
      rw [hlower k hlt]
      simp only [smul_zero]
    · intro hn
      exact (hn (Finset.mem_range.mpr (Nat.lt_succ_self n))).elim
  rw [hleft, hright] at hm
  exact hm

/-- The centrality contradiction is proved on the supported block itself. -/
theorem cross_zero_of_fixed (n : ℕ)
    (hfixed : recurrentDual h.P h.W (h.Pa * h.Q ^ n * h.Pb) =
      h.Pa * h.Q ^ n * h.Pb) : h.Pa * h.Q ^ n * h.Pb = 0 := by
  have hc := h.fixed_centrality _ (cross_supported h n) hfixed
  have hleft : h.Pa * (h.Pa * h.Q ^ n * h.Pb) = h.Pa * h.Q ^ n * h.Pb := by
    calc
      h.Pa * (h.Pa * h.Q ^ n * h.Pb) = (h.Pa * h.Pa) * h.Q ^ n * h.Pb := by
        simp only [Matrix.mul_assoc]
      _ = h.Pa * h.Q ^ n * h.Pb := by rw [h.sectorA_idempotent]
  have hright : (h.Pa * h.Q ^ n * h.Pb) * h.Pa = 0 := by
    calc
      (h.Pa * h.Q ^ n * h.Pb) * h.Pa = h.Pa * h.Q ^ n * (h.Pb * h.Pa) := by
        simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h.distinct_orthogonal, Matrix.mul_zero]
  rw [hleft, hright] at hc
  exact hc

/-- The all-orders full-charge separation engine, by actual strong induction.
No lower-power hypothesis escapes the induction. -/
theorem full_charge_offSector_all_moments : ∀ n : ℕ, h.Pa * h.Q ^ n * h.Pb = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    exact cross_zero_of_fixed h n (cross_fixed_of_lower h n ih)

end C126FullChargeInduction
