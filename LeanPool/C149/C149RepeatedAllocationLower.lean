/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149RepeatedAllocationPaths
public import LeanPool.C149.C149QubitFaithfulHPath

/-! Physical achievability of every finite equal-weight allocation at the
fixed source controls. The component paths are actually constructed; the
input is exactly the common requested path after finite averaging. -/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Topology

namespace C149.RepeatedAllocationLower
open C149.RepeatedDirectSum C149.RepeatedPhysicalAllocation C149.RepeatedAllocationPaths
open C149.DRE44.PhysicalProfileSupremum C149.DRE44.NoisyProfileIndexTransport
open C149.DRE41.NoisyOutputOrder C149.DRE41.FixedOutputUmegaki C149.PhysicalHS
open C149.TwoEigenvalueGeometricWrapper C149.DRE44.FixedAnchorSupport
open C149.DRE44.QubitFaithfulHPath C149.DRE44.QubitPhysicalProfileLower

/-- Every fixed finite nonnegative allocation with positive average has an
actual repeated-helper exact-input witness path attaining its averaged H. -/
theorem exists_allocation_path {N : ℕ} (hN : 0 < N)
    (v : Fin N → ℝ) (hv : ∀ i, 0 ≤ v i) (xi : ℝ) (hxi : 0 < xi)
    (hmean : (N : ℝ)⁻¹ * ∑ i, v i = xi)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 xi)) :
    ∃ Q : ℝ → PSDPair (Fin N ⊕ Fin N),
      (∀ᶠ T : ℝ in atTop,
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
  obtain ⟨hq,hl⟩ := repeatedPair_path hN (4/5) (1/5)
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

/-- The repeated helper is normalized exactly, including the 1/N weight. -/
theorem repeatedHelper_trace_one {N : ℕ} (hN : 0 < N) :
    Matrix.trace (repeatedHelper N (4/5) (1/5))=1 := by
  have hn : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
  simp only [repeatedHelper, Matrix.trace_diagonal, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp
  ring

/-- Actual allocation witnesses lower-bound both exact and budget profiles.
Boundedness of the true output set is derived from the same native noise. -/
theorem allocation_profile_lower {N : ℕ} (hN : 0 < N)
    (v : Fin N → ℝ) (hv : ∀ i, 0 ≤ v i) (xi : ℝ) (hxi : 0 < xi)
    (hmean : (N : ℝ)⁻¹ * ∑ i, v i = xi)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 xi))
    (mode : InputMode) (eps : ℝ) (heps : 0<eps) :
    ∀ᶠ T : ℝ in atTop,
      (N:ℝ)⁻¹ * ∑ i, H (v i)-eps ≤
        noisyProfile (sigma0 T) (sigma1 T)
          (repeatedHelper N (4/5) (1/5)) mode (x T)/T := by
  let : NeZero N := ⟨hN.ne'⟩
  obtain ⟨Q,hQ,hl⟩ := exists_allocation_path hN v hv xi hxi hmean
    sigma0 sigma1 hkappa hK hnoise x hx
  have htau := repeatedHelper_posDef N hN (4/5) (1/5) (by norm_num) (by norm_num)
  have ht := repeatedHelper_trace_one hN
  have hlower := (tendsto_order.mp hl).1
    ((N:ℝ)⁻¹ * ∑ i, H (v i)-eps) (sub_lt_self _ heps)
  filter_upwards [hQ,hnoise,hlower,eventually_gt_atTop (0:ℝ)] with T hQT hn hlT hT
  have hmode : Q T ∈ admissiblePairs (repeatedHelper N (4/5) (1/5)) mode (x T) := by
    refine ⟨hQT.1,hQT.2.1,?_⟩
    cases mode with
    | exact => exact hQT.2.2
    | budget => exact hQT.2.2.le
  have hb := noisyOutputValues_bddAbove (repeatedHelper N (4/5) (1/5)) htau ht
    mode (x T) (sigma0 T) (sigma1 T) hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1
    (kappa*Real.exp (-T*1)) (kappa*Real.exp (-T*2))
    (mul_pos hkappa (Real.exp_pos _)) (mul_pos hkappa (Real.exp_pos _))
    hn.2.2.2.2.1 hn.2.2.2.2.2.1
  have hsup := le_csSup hb
    (show noisyOutputValue (sigma0 T) (sigma1 T) (Q T) ∈
      noisyOutputValues (sigma0 T) (sigma1 T) (repeatedHelper N (4/5) (1/5)) mode (x T)
      from ⟨Q T,hmode,rfl⟩)
  exact hlT.le.trans (div_le_div_of_nonneg_right hsup hT.le)

end C149.RepeatedAllocationLower
