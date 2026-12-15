/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113UntouchedSite
public import LeanPool.FiniteStrictKMSLocality.C113ForwardObstruction

/-! Actual tensor-site forward-convergence obstruction. Its comparison
Hamiltonian/jumps have literal identity factors. The general chain thermal
truncation and KMS stability coefficient are not assumed or proved here. -/

@[expose] public section

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder BigOperators Matrix.Norms.Elementwise
namespace C113.UntouchedSite
variable {n m k l : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
  [Fintype m] [DecidableEq m] [Fintype k] [Fintype l]

/-- Source forward argument with the untouched-site witness derived, for
actual finite GKSL exponentials. The common matrix need not be stationary. -/
theorem tensor_common_state_obstruction
    {B : Matrix (n × m) (n × m) ℂ} (hB : B.IsHermitian)
    (L : l → Matrix (n × m) (n × m) ℂ)
    {C : Matrix n n ℂ} (hC : C.IsHermitian) (K : k → Matrix n n ℂ)
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (htrace : Matrix.trace ρ = 1)
    {u v : m} (huv : u ≠ v) {t ε : ℝ} (ht : 0 ≤ t)
    (σ : Matrix (n × m) (n × m) ℂ)
    (hmix : ∀ X : Matrix (n × m) (n × m) ℂ, X.PosSemidef → Matrix.trace X = 1 →
      SchattenOne.norm (gkslChannel B L t X - σ) ≤ ε) :
    1 - ε ≤ t * SchattenOne.diamondNorm
      (SchattenOne.generatorMap B L -
        SchattenOne.generatorMap (lift C) (fun a => lift (K a))) := by
  obtain ⟨hXu, htu⟩ := siteState_density hρ htrace u
  obtain ⟨hXv, htv⟩ := siteState_density hρ htrace v
  exact SchattenOne.gksl_density_common_state_obstruction hB (lift_hermitian hC)
    L (fun a => lift (K a)) ht (siteState ρ u) (siteState ρ v) σ
    hXu htu hXv htv (untouched_site_separation hC K hρ htrace huv ht)
    (hmix _ hXu htu) (hmix _ hXv htv)

/-- A proved upper bound on the actual entire generator error gives the
source denominator form, with no assumed comparison-output separation. -/
theorem tensor_convergence_time_lower_bound
    {B : Matrix (n × m) (n × m) ℂ} (hB : B.IsHermitian)
    (L : l → Matrix (n × m) (n × m) ℂ)
    {C : Matrix n n ℂ} (hC : C.IsHermitian) (K : k → Matrix n n ℂ)
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (htrace : Matrix.trace ρ = 1)
    {u v : m} (huv : u ≠ v) {t ε D : ℝ} (ht : 0 ≤ t) (hD : 0 < D)
    (herror : SchattenOne.diamondNorm
      (SchattenOne.generatorMap B L -
        SchattenOne.generatorMap (lift C) (fun a => lift (K a))) ≤ D)
    (σ : Matrix (n × m) (n × m) ℂ)
    (hmix : ∀ X : Matrix (n × m) (n × m) ℂ, X.PosSemidef → Matrix.trace X = 1 →
      SchattenOne.norm (gkslChannel B L t X - σ) ≤ ε) :
    (1 - ε) / D ≤ t := by
  have h := tensor_common_state_obstruction hB L hC K hρ htrace huv ht σ hmix
  exact (div_le_iff₀ hD).mpr (h.trans (mul_le_mul_of_nonneg_left herror ht))

/-- Literal untouched site and zero generator error prohibit convergence
of every density matrix to one common matrix at any finite nonnegative time. -/
theorem tensor_zero_error_no_common_convergence
    {B : Matrix (n × m) (n × m) ℂ} (hB : B.IsHermitian)
    (L : l → Matrix (n × m) (n × m) ℂ)
    {C : Matrix n n ℂ} (hC : C.IsHermitian) (K : k → Matrix n n ℂ)
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (htrace : Matrix.trace ρ = 1)
    {u v : m} (huv : u ≠ v) {t ε : ℝ} (ht : 0 ≤ t) (hε : ε < 1)
    (hzero : SchattenOne.diamondNorm
      (SchattenOne.generatorMap B L -
        SchattenOne.generatorMap (lift C) (fun a => lift (K a))) = 0)
    (σ : Matrix (n × m) (n × m) ℂ)
    (hmix : ∀ X : Matrix (n × m) (n × m) ℂ, X.PosSemidef → Matrix.trace X = 1 →
      SchattenOne.norm (gkslChannel B L t X - σ) ≤ ε) : False := by
  have h := tensor_common_state_obstruction hB L hC K hρ htrace huv ht σ hmix
  rw [hzero, mul_zero] at h
  linarith

end C113.UntouchedSite
