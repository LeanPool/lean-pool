/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149RepeatedAllocationLower

/-! Explicit integer-rank candidates as actual finite allocations. The active
qubit input is nonnegative, and the remaining blocks have input exactly 2.
The finite physical lower is inherited from the actual direct-sum family. -/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Topology

namespace C149.RepeatedAllocationCandidates
open C149.RepeatedAllocationLower C149.DRE44.FixedAnchorSupport
open C149.DRE44.PhysicalProfileSupremum C149.DRE41.FixedOutputUmegaki
open C149.TwoEigenvalueGeometricWrapper C149DRE43AnchorRounding

theorem constant_allocation_mean {N : ℕ} (hN : 0 < N) (z : ℝ) :
    (N:ℝ)⁻¹ * ∑ _i : Fin N, z=z := by
  have hn : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
  simp [hn]

/-- Finite rank counts are implemented by an actual high-low block list.
No equality between a matrix optimum and a rank count is a premise. -/
theorem exists_rank_allocation {N m : ℕ} (hN : 0 < N)
    (hm : 1 ≤ m) (hmN : m ≤ N) (xi : ℝ)
    (hy : 0 ≤ activeInput N m 2 xi) :
    ∃ v : Fin N → ℝ, (∀ i,0≤v i) ∧
      (N:ℝ)⁻¹ * ∑ i, v i=xi ∧
      (N:ℝ)⁻¹ * ∑ i, H (v i)=rankValue H N m (3/4) 2 xi := by
  classical
  let e : (Fin m ⊕ Fin (N-m)) ≃ Fin N :=
    (finSumFinEquiv (m:=m) (n:=N-m)).trans (finCongr (Nat.add_sub_of_le hmN))
  let z := activeInput N m 2 xi
  let v : Fin N → ℝ := fun i => Sum.elim (fun _ => z) (fun _ => 2) (e.symm i)
  have hv (i : Fin N) : 0≤v i := by
    dsimp [v]
    cases e.symm i <;> simp only [Sum.elim_inl,Sum.elim_inr]
    · exact hy
    · norm_num
  have hsum (f : ℝ → ℝ) : ∑ i, f (v i)=(m:ℝ)*f z+((N-m:ℕ):ℝ)*f 2 := by
    calc
      ∑ i, f (v i)=∑ i : Fin m ⊕ Fin (N-m), f (v (e i)) :=
        (Equiv.sum_comp e (fun i => f (v i))).symm
      _ = _ := by simp [v,Fintype.sum_sum_type]
  have hn : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
  have hm0 : (m:ℝ)≠0 := by exact_mod_cast (show m≠0 by omega)
  refine ⟨v,hv,?_,?_⟩
  · rw [show (∑ i, v i)=(m:ℝ)*z+((N-m:ℕ):ℝ)*2 from hsum id,
      Nat.cast_sub hmN]
    dsimp [z,activeInput]
    field_simp [hn,hm0]
    ring
  · rw [hsum H,C149.QubitPhysicalComplete.H_at_two,Nat.cast_sub hmN]
    dsimp [rankValue,z]
    field_simp [hn]
    ring

theorem product_profile_lower {N : ℕ} (hN : 0 < N)
    (xi : ℝ) (hxi : 0 < xi) (hxi2 : xi ≤ 2)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 xi))
    (mode : InputMode) (eps : ℝ) (heps : 0<eps) :
    ∀ᶠ T : ℝ in atTop,
      (3/4:ℝ)*xi-eps ≤ noisyProfile (sigma0 T) (sigma1 T)
        (repeatedHelper N (4/5) (1/5)) mode (x T)/T := by
  have h := allocation_profile_lower hN (fun _ => xi) (fun _ => hxi.le)
    xi hxi (constant_allocation_mean hN xi)
    sigma0 sigma1 hkappa hK hnoise x hx mode eps heps
  have hp : (3/4:ℝ)*xi≤H xi := by
    unfold H
    simpa only [min_eq_left hxi2] using
      (le_max_left ((3/4:ℝ)*min xi 2)
        (C149.DRE44.QubitPhysicalProfileLower.angleMaximum (4/5) (1/5) (1/2) 1 2 xi))
  filter_upwards [h] with T hT
  rw [constant_allocation_mean hN (H xi)] at hT
  exact (sub_le_sub_right hp eps).trans hT

theorem rank_profile_lower {N m : ℕ} (hN : 0 < N)
    (hm : 1 ≤ m) (hmN : m ≤ N) (xi : ℝ) (hxi : 0 < xi)
    (hy : 0 ≤ activeInput N m 2 xi)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 xi))
    (mode : InputMode) (eps : ℝ) (heps : 0<eps) :
    ∀ᶠ T : ℝ in atTop,
      rankValue H N m (3/4) 2 xi-eps ≤ noisyProfile (sigma0 T) (sigma1 T)
        (repeatedHelper N (4/5) (1/5)) mode (x T)/T := by
  obtain ⟨v,hv,hmean,hvalue⟩ := exists_rank_allocation hN hm hmN xi hy
  have h := allocation_profile_lower hN v hv xi hxi hmean
    sigma0 sigma1 hkappa hK hnoise x hx mode eps heps
  simpa only [hvalue] using h

end C149.RepeatedAllocationCandidates
