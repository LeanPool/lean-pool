/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149GeneralEarlyPhysical
public import LeanPool.C149.C149.DRE43RepeatedCompletion

/-!
Supporting-line bounds for compact rate profiles and the repeated-helper trace identity.
-/

@[expose] public section


noncomputable section
open Matrix MeasureTheory Set
open scoped MatrixOrder ComplexOrder BigOperators
namespace C149.GeneralEarlyProfile
open C003B.BlockGap C149.DRE43ThresholdSupport C149.DRE43Completion
open C149.ScalarSupportMax C149.TwoEigenvalueGeometricWrapper

variable {k : Type*} [Fintype k] [DecidableEq k]

/-- Literal compact rate profile lies below any explicit scalar supporting
line proved on the source angle interval. -/
theorem profile_le_support
    (tau : Matrix k k ℂ) (p q scale c alpha beta lam bound xi : ℝ)
    (hTau : tau.IsHermitian) (hNorm : rTr tau = 1)
    (hp : 0 < p) (hq : 0 < q) (hscale : 0 < scale) (hsum : p + q = 1)
    (hlo : (q * scale) • (1 : Matrix k k ℂ) ≤ tau)
    (hhi : tau ≤ (p * scale) • (1 : Matrix k k ℂ))
    (hc : 0 ≤ c) (hc1 : c < 1) (halpha : 0 < alpha) (hab : alpha < beta)
    (hlam : 0 ≤ lam) (hbound : 0 ≤ bound) (hxi : 0 ≤ xi)
    (hUnpaired : beta * max 0 (aValue c - lam) ≤ bound)
    (hSupport : ∀ z ∈ Set.Icc (4 * p * q) 1,
      alpha * max 0 (bValue c z - lam) * z +
        (beta - alpha) * max 0 (aValue c - lam) * C149.OnePlaneScalar.mPlus p q z ≤ bound) :
    C149.GeneralRateProfile.profile tau c alpha beta xi≤bound+lam*xi := by
  have htau := C149.DRE45FiniteScalarCert.physical_tau_psd tau (q*scale)
    (mul_pos hq hscale) hlo
  apply csSup_le (C149.GeneralRateProfile.rateValues_nonempty tau c alpha beta xi
    htau hc hc1 halpha.le (halpha.le.trans hab.le) hxi)
  rintro y ⟨C0,F0,F1,gamma0,gamma1,hF,rfl⟩
  have hh := C149.GeneralEarlyPhysical.physical_rate_support tau p q scale c alpha beta
    lam bound hTau hNorm hp hq hscale hsum hlo hhi hc hc1 halpha hab hbound hUnpaired hSupport
    F0 F1 gamma0 gamma1 hF.gamma0_nonneg hF.gamma1_nonneg hF.gamma0_cap hF.gamma1_cap
    hF.compatible C0 (tau-C0) hF.c0_pos hF.c1_pos (by abel)
  have hbudget := mul_le_mul_of_nonneg_left hF.budget hlam
  rw [rTr_add] at hh
  linarith

/-- The prescribed repeated helper has total trace exactly one. -/
theorem repeatedHelper_trace (N : ℕ) (hN : 0 < N) (p q : ℝ) (hpq : p + q = 1) :
    rTr (repeatedHelper N p q)=1 := by
  have hNpos : (0:ℝ)<N := by exact_mod_cast hN
  unfold rTr
  have htc : Matrix.trace (repeatedHelper N p q)=1 := by
    simp only [repeatedHelper,Matrix.trace_diagonal,Fintype.sum_sum_type,
      Sum.elim_inl,Sum.elim_inr,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    push_cast
    have hNc : (N:ℂ)≠0 := by exact_mod_cast hNpos.ne'
    have hpc : (p:ℂ)+(q:ℂ)=1 := by exact_mod_cast hpq
    field_simp
    linear_combination hpc
  rw [htc]
  norm_num

/-- Necessary early support for arbitrary repeated multiplicity, physical
parameters, noncommuting comparison effects and compatible threshold schedules. -/
theorem repeated_profile_le_support
    (N : ℕ) (hN : 0 < N) (p q c alpha beta lam bound xi : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hqp : q ≤ p) (hpq : p + q = 1)
    (hc : 0 ≤ c) (hc1 : c < 1) (halpha : 0 < alpha) (hab : alpha < beta)
    (hlam : 0 ≤ lam) (hbound : 0 ≤ bound) (hxi : 0 ≤ xi)
    (hUnpaired : beta * max 0 (aValue c - lam) ≤ bound)
    (hSupport : ∀ z ∈ Set.Icc (4 * p * q) 1,
      alpha * max 0 (bValue c z - lam) * z +
        (beta - alpha) * max 0 (aValue c - lam) * C149.OnePlaneScalar.mPlus p q z ≤ bound) :
    C149.GeneralRateProfile.profile (repeatedHelper N p q) c alpha beta xi≤bound+lam*xi := by
  have hNpos : (0:ℝ)<N := by exact_mod_cast hN
  have hTau := repeatedHelper_posDef N hN p q hp hq
  obtain ⟨hlo,hhi⟩ := C149.DRE43Completion.repeatedHelper_bounds N hN p q hqp
  apply profile_le_support (repeatedHelper N p q) p q (1/(N:ℝ)) c alpha beta lam bound xi
    hTau.isHermitian (repeatedHelper_trace N hN p q hpq) hp hq
    (div_pos (by norm_num) hNpos) hpq
    (by simpa only [div_eq_mul_inv,one_mul] using hlo)
    (by simpa only [div_eq_mul_inv,one_mul] using hhi)
    hc hc1 halpha hab hlam hbound hxi hUnpaired hSupport

end C149.GeneralEarlyProfile
