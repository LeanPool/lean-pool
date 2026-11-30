/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.LinearAlgebra.Matrix.Gershgorin
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Analysis.Normed.Group.Continuity

/-!
# Eventual row dominance under convergence to the identity

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3,
proof of `lem:melnikov`, lines 249–251; DAG node `G08_EventualRowDominance`.
This isolates the finite-matrix argument, including arbitrary nonzero signed row factors.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Hilbert16

/-- Entrywise convergence to the identity gives eventual strict row diagonal dominance,
uniformly over all nonzero real row factors, and hence nonzero determinant and a matrix unit.

Source: §2.3, proof of `lem:melnikov`, lines 249–251; `G08_EventualRowDominance`.
For each row the finite off-diagonal absolute sum tends to zero and its diagonal absolute
value tends to one. Their strict inequality holds eventually. Intersect over the finite
row set, multiply each inequality by the positive absolute row factor, and apply Gershgorin
and the determinant criterion for a matrix unit. The index type may be empty.
-/
theorem eventually_row_scaled_diagonal_dominant
    {ι α : Type*} [Fintype ι] [DecidableEq ι] {l : Filter α}
    (N : α → Matrix ι ι ℝ)
    (hN : ∀ i j, Tendsto (fun t ↦ N t i j) l (𝓝 (if i = j then 1 else 0))) :
    ∀ᶠ t in l, ∀ r : ι → ℝ, (∀ i, r i ≠ 0) →
      (∀ i, ∑ j ∈ Finset.univ.erase i, |r i * N t i j| < |r i * N t i i|) ∧
      Matrix.det (fun i j ↦ r i * N t i j) ≠ 0 ∧
      IsUnit (M := Matrix ι ι ℝ) (fun i j ↦ r i * N t i j) := by
  have hrows : ∀ i, ∀ᶠ t in l,
      ∑ j ∈ Finset.univ.erase i, |N t i j| < |N t i i| := by
    intro i
    have hoff : Tendsto (fun t ↦ ∑ j ∈ Finset.univ.erase i, |N t i j|) l (𝓝 0) := by
      have hentry : ∀ j ∈ Finset.univ.erase i,
          Tendsto (fun t ↦ |N t i j|) l (𝓝 (0 : ℝ)) := by
        intro j hj
        have hji := (Finset.mem_erase.mp hj).1
        simpa [Real.norm_eq_abs, Ne.symm hji] using (hN i j).norm
      simpa using tendsto_finsetSum (Finset.univ.erase i) hentry
    have hdiag : Tendsto (fun t ↦ |N t i i|) l (𝓝 1) := by
      simpa [Real.norm_eq_abs] using (hN i i).norm
    exact hoff.eventually_lt hdiag zero_lt_one
  filter_upwards [Filter.eventually_all.mpr hrows] with t ht
  intro r hr
  have hdom : ∀ i, ∑ j ∈ Finset.univ.erase i, |r i * N t i j| <
      |r i * N t i i| := by
    intro i
    simp_rw [abs_mul, ← Finset.mul_sum]
    exact mul_lt_mul_of_pos_left (ht i) (abs_pos.mpr (hr i))
  have hdet : Matrix.det (fun i j ↦ r i * N t i j) ≠ 0 :=
    det_ne_zero_of_sum_row_lt_diag (by simpa only [Real.norm_eq_abs] using hdom)
  exact ⟨hdom, hdet, (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)⟩

end Hilbert16
