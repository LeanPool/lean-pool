/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanLorentzInvariance at commit
d57b98dc2b62998b4b7b140c95c5940babd85f2a.
The upstream MIT notice is included in LeanPool/C19FreeWaveLorentz.lean.
-/

module

public import LeanPool.C19FreeWaveLorentz.PacketBand

/-! # Exact native spatial action on the prepared packet components -/

@[expose] public section

namespace LeanLorentz
noncomputable section
open BigOperators

/-- The linear local stencil from the diagonal quadratic V3.7 action,
written on an infinite grid to avoid a boost of a periodic boundary. -/
def nativeBranchOperator (branch : PropagatingBranch)
    (q : LeanDirac.InfiniteCubicSite → ℂ) (i : LeanDirac.InfiniteCubicSite) : ℂ :=
  (branchMassSq branch : ℂ) * q i +
    2 * ∑ n : LeanDirac.C19Neighbor, (LeanDirac.c19Weight n : ℂ) *
      (q i - q (LeanDirac.infiniteC19Neighbor i n))

/-- A spatial plane wave on the infinite lattice with an overall phase offset and amplitude. -/
def nativePlane (k : LeanDirac.LatticeMomentum) (offset : ℝ) (a : ℂ)
    (i : LeanDirac.InfiniteCubicSite) : ℂ :=
  a * wavePhase (LeanDirac.latticePhase k i + offset)

theorem native_plane_is_eigenmode (branch : PropagatingBranch)
    (k : LeanDirac.LatticeMomentum) (offset : ℝ) (a : ℂ) (i : LeanDirac.InfiniteCubicSite) :
    nativeBranchOperator branch (nativePlane k offset a) i =
      (branchNativeSq branch k : ℂ) * nativePlane k offset a i := by
  let q := nativePlane k offset a i
  have hn (n : LeanDirac.C19Neighbor) :
      nativePlane k offset a (LeanDirac.infiniteC19Neighbor i n) =
        q * LeanDirac.c19Character k n := by
    unfold nativePlane q
    rw [LeanDirac.lattice_phase_neighbor, show
      (LeanDirac.latticePhase k i + LeanDirac.c19PhaseAngle k n) + offset =
        (LeanDirac.latticePhase k i + offset) + LeanDirac.c19PhaseAngle k n by ring,
      wave_phase_add]
    rw [show LeanDirac.c19Character k n =
      wavePhase (LeanDirac.c19PhaseAngle k n) from rfl]
    simp only [nativePlane]
    ring
  unfold nativeBranchOperator
  simp_rw [hn]
  change (branchMassSq branch : ℂ) * q + 2 * (∑ n : LeanDirac.C19Neighbor,
    (LeanDirac.c19Weight n : ℂ) * (q - q * LeanDirac.c19Character k n)) = _
  have hs : (∑ n : LeanDirac.C19Neighbor,
      (LeanDirac.c19Weight n : ℂ) * (q - q * LeanDirac.c19Character k n)) =
      (∑ n : LeanDirac.C19Neighbor,
        (LeanDirac.c19Weight n : ℂ) * (1 - LeanDirac.c19Character k n)) * q := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [hs]
  rw [← mul_assoc, LeanDirac.c19_complex_difference_is_transport_symbol]
  simp [branchNativeSq, q]
  ring

theorem native_operator_commutes_sum {I : Type*} [Fintype I] (branch : PropagatingBranch)
    (q : I → LeanDirac.InfiniteCubicSite → ℂ) (x : LeanDirac.InfiniteCubicSite) :
    nativeBranchOperator branch (fun i => ∑ j, q j i) x =
      ∑ j, nativeBranchOperator branch (q j) x := by
  unfold nativeBranchOperator
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_comm

/-- A prepared mode, independently sampled on the actual centered grid. -/
def nativeModeHistory (k : LeanDirac.LatticeMomentum) (theta : ℝ) (a : ℂ)
    (n : ℤ) (i : LeanDirac.InfiniteCubicSite) : ℂ :=
  nativePlane k (-(n : ℝ) * theta) a i

theorem native_mode_history_step (branch : PropagatingBranch) (k : LeanDirac.LatticeMomentum)
    (dt theta : ℝ) (a : ℂ) (n : ℤ) (i : LeanDirac.InfiniteCubicSite)
    (hphase : 2 * (1 - Real.cos theta) = dt ^ 2 * branchNativeSq branch k) :
    nativeModeHistory k theta a (n + 1) i =
      2 * nativeModeHistory k theta a n i - nativeModeHistory k theta a (n - 1) i -
        (dt ^ 2 : ℝ) * nativeBranchOperator branch (nativeModeHistory k theta a n) i := by
  have h := centered_wave_phase_step dt (-theta) (branchNativeSq branch k)
    (LeanDirac.latticePhase k i - (n : ℝ) * theta) a (by simpa using hphase)
  rw [show nativeModeHistory k theta a n = nativePlane k (-(n : ℝ) * theta) a from rfl,
    native_plane_is_eigenmode]
  simp only [nativeModeHistory, nativePlane]
  push_cast
  rw [show LeanDirac.latticePhase k i + (-(↑n + 1) * theta) =
    LeanDirac.latticePhase k i - ↑n * theta + (-theta) by ring,
    show LeanDirac.latticePhase k i + (-(↑n - 1) * theta) =
      LeanDirac.latticePhase k i - ↑n * theta - (-theta) by ring,
    show LeanDirac.latticePhase k i + (-↑n * theta) =
      LeanDirac.latticePhase k i - ↑n * theta by ring]
  push_cast at h
  linear_combination h

theorem native_packet_history_step {I : Type*} [Fintype I] (branch : PropagatingBranch)
    (k : I → LeanDirac.LatticeMomentum) (dt : ℝ) (theta : I → ℝ) (a : I → ℂ)
    (n : ℤ) (i : LeanDirac.InfiniteCubicSite)
    (hphase : ∀ j, 2 * (1 - Real.cos (theta j)) = dt ^ 2 * branchNativeSq branch (k j)) :
    (∑ j, nativeModeHistory (k j) (theta j) (a j) (n + 1) i) =
      2 * (∑ j, nativeModeHistory (k j) (theta j) (a j) n i) -
      (∑ j, nativeModeHistory (k j) (theta j) (a j) (n - 1) i) -
      (dt ^ 2 : ℝ) * nativeBranchOperator branch
        (fun x => ∑ j, nativeModeHistory (k j) (theta j) (a j) n x) i := by
  rw [native_operator_commutes_sum]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun j _ => native_mode_history_step branch (k j) dt (theta j)
    (a j) n i (hphase j))

end
end LeanLorentz
