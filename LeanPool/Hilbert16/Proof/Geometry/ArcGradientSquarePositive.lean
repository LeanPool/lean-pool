/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.ConnectionData

/-! Analytic detail of the Melnikov density, source §2.3, lines 243–249 of
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`. -/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Melnikov.ConnectionData
variable {I : Type*} [Fintype I]

/-- A nonzero covector on the plane has strictly positive sum of squared coordinates. -/
theorem gradientSquare_pos (D : ConnectionData I) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    0 < ∑ j : Fin 2, (fderiv ℝ D.F (D.curve s) (Pi.single j 1)) ^ 2 := by
  have hex : ∃ j : Fin 2, fderiv ℝ D.F (D.curve s) (Pi.single j 1) ≠ 0 := by
    by_contra! h
    apply D.F_regular s hs
    ext v
    have hv : v = ∑ j : Fin 2, v j • Pi.single j (1 : ℝ) := by
      ext k
      simp [Pi.smul_apply, Pi.single_apply]
    rw [hv, map_sum]
    simp [h]
  obtain ⟨j, hj⟩ := hex
  exact Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨j, Finset.mem_univ _, sq_pos_of_ne_zero hj⟩

end Hilbert16.Melnikov.ConnectionData
