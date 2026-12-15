/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.HalflineCapacityBounds.PhysicalRankOneFeasibility

/-! Physical Density Trace Inequality for the accepted finite-energy statements. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter InnerProductSpace
open scoped ENNReal ComplexOrder
namespace C112.Hilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*}
/-- The genuine trace uses the same CFC square root as the physical forms. -/
theorem positiveParticleTrace_eq_tsum_positiveOperatorSqrt
    (b : HilbertBasis ι ℂ H) {G : H →L[ℂ] H} (hG : G.IsPositive) :
    positiveParticleTrace b G = ∑' i, ENNReal.ofReal (‖positiveOperatorSqrt G (b i)‖^2) := by
  unfold positiveParticleTrace
  simp_rw [particleDiagonal_eq_norm_sq_sqrt b hG]
  rfl
end C112.Hilbert
namespace CXS6105f.DirichletCore
open HalflineGround C112.Hilbert
/-- Summation of the physical orbital oscillator inequality. All three
traces are the existing genuine extended traces, including infinity. -/
theorem physicalDensity_oscillator_of_orbital_bound {ι : Type*}
    (b : HilbertBasis ι ℂ HL2) {G : HL2 →L[ℂ] HL2} (hG : G.IsPositive)
    (k : ℝ) (hk : 0 ≤ k)
    (horb : ∀ i, ENNReal.ofReal (3 * k * ‖positiveOperatorSqrt G (b i)‖ ^ 2) ≤
      extendedMoment volume (physicalWavefunction (positiveOperatorSqrt G (b i))) +
        ENNReal.ofReal (k ^ 2) * extendedMoment halfline (positiveOperatorSqrt G (b i))) :
    ENNReal.ofReal (3*k)*positiveParticleTrace b G ≤
      physicalPositionTrace b G+ENNReal.ofReal (k^2)*physicalEnergyTrace b G := by
  rw [positiveParticleTrace_eq_tsum_positiveOperatorSqrt b hG,
    physicalPositionTrace_eq_tsum, physicalEnergyTrace_eq_tsum,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
  apply tsum_le_tsum
  intro i
  simpa only [ENNReal.ofReal_mul (by positivity : 0 ≤ 3 * k)] using horb i

/-- Scalar optimization after a genuine unit particle trace and finite caps.
Both caps are nonnegative real budgets. -/
theorem physical_oneparticle_product_of_oscillator (E₀ Q₀ : ℝ)
    (hE₀ : 0 ≤ E₀) (hQ₀ : 0 ≤ Q₀)
    (hb : ∀ k : ℝ, 0 ≤ k → 3*k ≤ Q₀+k^2*E₀) :
    0 < E₀ ∧ (9:ℝ)/4 ≤ E₀*Q₀ := by
  have hE : 0 < E₀ := by
    by_contra h
    have hz : E₀=0 := le_antisymm (le_of_not_gt h) hE₀
    have h := hb (Q₀+1) (by linarith)
    rw [hz,mul_zero,add_zero] at h
    nlinarith
  have h := mul_le_mul_of_nonneg_left (hb (3/(2*E₀)) (by positivity))
    (by positivity : 0 ≤ 4*E₀)
  have hl : 4*E₀*(3*(3/(2*E₀)))=18 := by field_simp; norm_num
  have hr : 4*E₀*(Q₀+(3/(2*E₀))^2*E₀)=4*E₀*Q₀+9 := by field_simp; ring
  rw [hl,hr] at h
  exact ⟨hE,by nlinarith⟩

/-- Arbitrary positive-density necessity once each actual square-root image
has its physical orbital oscillator bound. This intermediate theorem isolates
only the analytic domain step; it assumes no Pauli complement. -/
theorem physical_oneparticle_density_budget_of_orbital_bound {ι : Type*}
    (b : HilbertBasis ι ℂ HL2) {G : HL2 →L[ℂ] HL2} (hG : G.IsPositive)
    (ht : positiveParticleTrace b G = 1) (E₀ Q₀ : ℝ)
    (hE₀ : 0 ≤ E₀) (hQ₀ : 0 ≤ Q₀)
    (hE : physicalEnergyTrace b G ≤ ENNReal.ofReal E₀)
    (hQ : physicalPositionTrace b G ≤ ENNReal.ofReal Q₀)
    (horb : ∀ k : ℝ, 0 ≤ k → ∀ i,
      ENNReal.ofReal (3*k*‖positiveOperatorSqrt G (b i)‖^2) ≤
      extendedMoment volume (physicalWavefunction (positiveOperatorSqrt G (b i))) +
        ENNReal.ofReal (k^2)*extendedMoment halfline (positiveOperatorSqrt G (b i))) :
    0 < E₀ ∧ (9:ℝ)/4 ≤ E₀*Q₀ := by
  apply physical_oneparticle_product_of_oscillator E₀ Q₀ hE₀ hQ₀
  intro k hk
  have hd := physicalDensity_oscillator_of_orbital_bound b hG k hk (horb k hk)
  rw [ht,mul_one] at hd
  have hc : ENNReal.ofReal (3*k) ≤
      ENNReal.ofReal Q₀+ENNReal.ofReal (k^2)*ENNReal.ofReal E₀ :=
    hd.trans (add_le_add hQ (mul_le_mul le_rfl hE zero_le zero_le))
  rw [← ENNReal.ofReal_mul (sq_nonneg k),
    ← ENNReal.ofReal_add hQ₀ (by positivity : 0 ≤ k^2*E₀)] at hc
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ Q₀+k^2*E₀)).mp hc
end CXS6105f.DirichletCore
