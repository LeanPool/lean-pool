/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Topology.Order.Compact
public import Mathlib.Order.Interval.Set.OrdConnected

/-! # Linear Variation Zero -/

@[expose] public section

open Set
open scoped NNReal

namespace Hilbert16

/-- A solution of a continuous homogeneous linear ODE that vanishes at one time
vanishes at every time in its order-connected domain.

Source: expansion of the variational argument in source §2.4, lines 265–280.
On the compact segment joining the two times, the norm of the coefficient is bounded.
Its bound is a common Lipschitz constant. Apply ODE uniqueness to the given solution
and the zero solution, using forward or backward uniqueness according to the order
of the two times. No global bound and no sign restriction on either time is needed. -/
theorem linearVariationZero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : Set ℝ) (hJ : OrdConnected J) (A : ℝ → E →L[ℝ] E)
    (hA : ContinuousOn A J) (y : ℝ → E)
    (hy : ∀ t ∈ J, HasDerivAt y (A t (y t)) t)
    {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) (hz : y a = 0) : y b = 0 := by
  have hseg : uIcc a b ⊆ J := hJ.uIcc_subset ha hb
  obtain ⟨M, hM⟩ := isCompact_uIcc.bddAbove_image (hA.norm.mono hseg)
  let K : ℝ≥0 := ⟨max M 0, le_max_right _ _⟩
  have hbound : ∀ t ∈ uIcc a b, ‖A t‖₊ ≤ K := by
    intro t ht
    exact_mod_cast (hM (mem_image_of_mem _ ht)).trans (le_max_left M 0)
  have hcont : ContinuousOn y (uIcc a b) :=
    fun t ht ↦ (hy t (hseg ht)).continuousAt.continuousWithinAt
  have hlip : ∀ t ∈ uIcc a b, LipschitzOnWith K (A t) univ :=
    fun t ht ↦ ((A t).lipschitzWith.weaken (hbound t ht)).lipschitzOnWith
  rcases le_total a b with hab | hba
  · rw [uIcc_of_le hab] at hseg hcont hlip
    exact ODE_solution_unique_of_mem_Icc_right
      (fun t ht ↦ hlip t ⟨ht.1, ht.2.le⟩) hcont
      (fun t ht ↦ (hy t (hseg ⟨ht.1, ht.2.le⟩)).hasDerivWithinAt)
      (fun _ _ ↦ mem_univ _) continuousOn_const
      (fun t _ ↦ by simpa using (hasDerivWithinAt_const t (Ici t) (0 : E)))
      (fun _ _ ↦ mem_univ _) hz (right_mem_Icc.mpr hab)
  · rw [uIcc_of_ge hba] at hseg hcont hlip
    exact ODE_solution_unique_of_mem_Icc_left
      (fun t ht ↦ hlip t ⟨ht.1.le, ht.2⟩) hcont
      (fun t ht ↦ (hy t (hseg ⟨ht.1.le, ht.2⟩)).hasDerivWithinAt)
      (fun _ _ ↦ mem_univ _) continuousOn_const
      (fun t _ ↦ by simpa using (hasDerivWithinAt_const t (Iic t) (0 : E)))
      (fun _ _ ↦ mem_univ _) hz (left_mem_Icc.mpr hba)

end Hilbert16
