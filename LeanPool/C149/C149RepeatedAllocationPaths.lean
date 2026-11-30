/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149RepeatedPhysicalAllocation
public import LeanPool.C149.C149QubitPhysicalComplete

/-! The equal-weight direct sum uses the same noise path at every finite
block. Exact costs hold at finite T; the output limit is derived from actual
channel additivity and finite summation. There is no joint N,T limit. -/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Topology

namespace C149.RepeatedAllocationPaths
open C149.RepeatedDirectSum C149.RepeatedPhysicalAllocation
open C149.DRE44.PhysicalProfileSupremum C149.DRE44.NoisyProfileIndexTransport
open C149.DRE41.NoisyOutputOrder C149.DRE41.FixedOutputUmegaki C149.PhysicalHS
open C149.TwoEigenvalueGeometricWrapper

/-- A finite direct sum of actual faithful exact paths has the averaged exact
input and averaged actual output limit with the prescribed repeated helper. -/
theorem repeatedPair_path {N : ℕ} (hN : 0 < N)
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
      repeatedPair N (fun i => P i T) ∈ admissiblePairs (repeatedHelper N p q) .exact
        ((N:ℝ)⁻¹ * ∑ i, x i T)) ∧
    Tendsto (fun T : ℝ => noisyOutputValue (sigma0 T) (sigma1 T)
      (repeatedPair N (fun i => P i T))/T) atTop
      (𝓝 ((N:ℝ)⁻¹ * ∑ i, y i)) := by
  have hall : ∀ᶠ T : ℝ in atTop, ∀ i,
      (P i T).comparison.PosDef ∧ (P i T).reference.PosDef ∧
      P i T ∈ admissiblePairs (C149.DRE44OnePlane.tau p q) .exact (x i T) :=
    eventually_all.mpr hP
  obtain ⟨htau,ht⟩ := C149.DRE44.QubitFaithfulExactLower.tau_faithful p q hp hq hpq
  have heq : (fun T : ℝ =>
      noisyOutputValue (sigma0 T) (sigma1 T) (repeatedPair N (fun i => P i T))/T) =ᶠ[atTop]
        (fun T => (N:ℝ)⁻¹ * ∑ i, noisyOutputValue (sigma0 T) (sigma1 T) (P i T)/T) := by
    filter_upwards [hall,hnoise] with T hPT hn
    have hout (i : Fin N) := admissible_noisy_outputs_faithful
      (C149.DRE44OnePlane.tau p q) htau ht .exact (x i T) (P i T) (hPT i).2.2
      (sigma0 T) (sigma1 T) hn.2.2.1 hn.2.2.2.1
      (kappa*Real.exp (-T*alpha)) (kappa*Real.exp (-T*beta))
      (mul_pos hkappa (Real.exp_pos _)) (mul_pos hkappa (Real.exp_pos _))
      hn.2.2.2.2.1 hn.2.2.2.2.2.1
    rw [noisyOutputValue_repeatedPair hN _ _ hn.1 hn.2.1 _
      (fun i => (hout i).1) (fun i => (hout i).2.2.1)]
    rw [← Finset.sum_div]
    ring
  refine ⟨?_,?_⟩
  · filter_upwards [hall] with T hT
    exact repeatedPair_exact hN p q _ _ (fun i => (hT i).1)
      (fun i => (hT i).2.1) (fun i => (hT i).2.2)
  · apply Tendsto.congr' heq.symm
    exact tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ (fun i _ => hy i))

end C149.RepeatedAllocationPaths
