/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149RepeatedAllocationLower

/-! Explicit faithful output of the actual repeated-block construction.
The old supported-domain witnesses are retained unchanged; this series exports
the positive definiteness already supplied by their actual finite direct sum. -/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Topology
namespace C149.RepeatedFaithfulWitnessPath
open C149.RepeatedDirectSum C149.RepeatedPhysicalAllocation C149.RepeatedAllocationPaths
open C149.DRE44.PhysicalProfileSupremum C149.DRE44.NoisyProfileIndexTransport
open C149.DRE41.NoisyOutputOrder C149.DRE41.FixedOutputUmegaki C149.PhysicalHS
open C149.TwoEigenvalueGeometricWrapper C149.DRE44.FixedAnchorSupport
open C149.DRE44.QubitFaithfulHPath C149.DRE44.QubitPhysicalProfileLower

/-- Faithfulness survives the positive equal weights and the exact helper reindex. -/
theorem repeatedPair_faithful {N : ℕ} (hN : 0 < N)
    (P : Fin N → PSDPair (Fin 2))
    (hC : ∀ i, (P i).comparison.PosDef) (hR : ∀ i, (P i).reference.PosDef) :
    (repeatedPair N P).comparison.PosDef ∧ (repeatedPair N P).reference.PosDef := by
  let : NeZero N := ⟨hN.ne'⟩
  constructor
  · exact (inputSum_posDef _ hC).submatrix (jointEquiv (blockHelperEquiv N)).symm.injective
  · exact (inputSum_posDef _ hR).submatrix (jointEquiv (blockHelperEquiv N)).symm.injective

/-- Same actual output limit and exact averaged cost, now with both inputs
explicitly faithful on the shared finite-block tail. -/
theorem repeatedPair_faithful_path {N : ℕ} (hN : 0 < N)
    (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    (P : Fin N → ℝ → PSDPair (Fin 2)) (x : Fin N → ℝ → ℝ) (y : Fin N → ℝ)
    (hP : ∀ i, ∀ᶠ T : ℝ in atTop,
      (P i T).comparison.PosDef ∧ (P i T).reference.PosDef ∧
      P i T ∈ admissiblePairs (C149.DRE44OnePlane.tau p q) .exact (x i T))
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (c alpha beta kappa K : ℝ) (hkappa : 0 < kappa)
    (hnoise : SourceNoise c alpha beta kappa K sigma0 sigma1)
    (hy : ∀ i, Tendsto (fun T : ℝ => noisyOutputValue (sigma0 T) (sigma1 T) (P i T)/T)
      atTop (𝓝 (y i))) :
    (∀ᶠ T : ℝ in atTop,
      (repeatedPair N (fun i => P i T)).comparison.PosDef ∧
      (repeatedPair N (fun i => P i T)).reference.PosDef ∧
      repeatedPair N (fun i => P i T) ∈ admissiblePairs (repeatedHelper N p q) .exact
        ((N:ℝ)⁻¹ * ∑ i, x i T)) ∧
    Tendsto (fun T : ℝ => noisyOutputValue (sigma0 T) (sigma1 T)
      (repeatedPair N (fun i => P i T))/T) atTop
      (𝓝 ((N:ℝ)⁻¹ * ∑ i, y i)) := by
  obtain ⟨had,hl⟩ := repeatedPair_path hN p q hp hq hpq P x y hP
    sigma0 sigma1 c alpha beta kappa K hkappa hnoise hy
  refine ⟨?_,hl⟩
  filter_upwards [had,eventually_all.mpr hP] with T ha hT
  have hf := repeatedPair_faithful hN (fun i => P i T) (fun i => (hT i).1) (fun i => (hT i).2.1)
  exact ⟨hf.1,hf.2,ha⟩

/-- Every nonnegative finite allocation with positive average has an actual
faithful exact-input repeated-helper path attaining its averaged literal H. -/
theorem exists_faithful_allocation_path {N : ℕ} (hN : 0 < N)
    (v : Fin N → ℝ) (hv : ∀ i, 0 ≤ v i) (xi : ℝ) (hxi : 0 < xi)
    (hmean : (N : ℝ)⁻¹ * ∑ i, v i = xi)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 xi)) :
    ∃ Q : ℝ → PSDPair (Fin N ⊕ Fin N),
      (∀ᶠ T : ℝ in atTop,
        (Q T).comparison.PosDef ∧ (Q T).reference.PosDef ∧
        Q T ∈ admissiblePairs (repeatedHelper N (4/5) (1/5)) .exact (x T)) ∧
      Tendsto (fun T => noisyOutputValue (sigma0 T) (sigma1 T) (Q T)/T)
        atTop (𝓝 ((N:ℝ)⁻¹ * ∑ i, H (v i))) := by
  classical
  let s (T : ℝ) := x T/xi
  have hs : Tendsto (fun T : ℝ => s T/T) atTop (𝓝 (1:ℝ)) := by
    have hs' : Tendsto (fun T : ℝ => (x T/T)/xi) atTop (𝓝 (1:ℝ)) := by
      simpa only [div_self hxi.ne'] using hx.div_const xi
    apply hs'.congr'
    filter_upwards [] with T
    dsimp [s]
    ring
  have hex (i : Fin N) := exists_faithful_proportional_H_path (v i) (hv i)
    sigma0 sigma1 hkappa hK hnoise s hs
  choose P hP hy using hex
  obtain ⟨hq,hl⟩ := repeatedPair_faithful_path hN (4/5) (1/5)
    (by norm_num) (by norm_num) (by norm_num)
    P (fun i T => v i*s T) (fun i => H (v i)) hP
    sigma0 sigma1 (1/2) 1 2 kappa K hkappa hnoise hy
  refine ⟨fun T => repeatedPair N (fun i => P i T),?_,hl⟩
  filter_upwards [hq] with T hT
  have he : (N:ℝ)⁻¹ * ∑ i, v i*s T=x T := by
    rw [← Finset.sum_mul, ← mul_assoc,hmean]
    dsimp [s]
    exact mul_div_cancel₀ (x T) hxi.ne'
  rwa [he] at hT

end C149.RepeatedFaithfulWitnessPath
