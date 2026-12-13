/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import LeanPool.EastinKnill.PiKron
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Analysis.CStarAlgebra.Matrix

-- Modified by Lean Pool contributors for this port.

/-!
# The groups of transversal and logical gates

The transversal gates form the compact group `Π i, U(Xᵢ)`. The logical ones form a closed, hence
compact, subgroup, and those acting on the code as a scalar form a subgroup of that.
-/

@[expose] public section

open Matrix

namespace EastinKnill

/-- The unitary group of a finite-dimensional space is compact. Scoped to this namespace, so it
does not leak into other developments. -/
scoped instance compactSpace_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n] :
    CompactSpace (Matrix.unitaryGroup n ℂ) := by
  refine isCompact_iff_compactSpace.mp ?_
  refine IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) 1)
    isClosed_unitary fun U hU i _ j _ => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  exact entry_norm_bound_of_unitary hU i j

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)]

/-- The transversal gates: one unitary on each site. -/
abbrev Gates (X : ι → Type*) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] :=
  (i : ι) → Matrix.unitaryGroup (X i) ℂ

omit [DecidableEq ι] in
lemma continuous_transversal : Continuous (transversal : Gates X → _) := by
  refine continuous_pi fun x => continuous_pi fun y => ?_
  change Continuous fun g : Gates X => ∏ i, ((g i : Matrix (X i) (X i) ℂ)) (x i) (y i)
  refine continuous_finsetProd _ fun i _ => ?_
  have hi : Continuous fun g : Gates X => g i := continuous_apply i
  have hv : Continuous fun g : Gates X => ((g i : Matrix (X i) (X i) ℂ)) :=
    continuous_subtype_val.comp hi
  exact hv.matrix_elem (x i) (y i)

/-- The **logical** transversal gates of a code: a subgroup of the transversal gates. -/
def logicalGroup {P : Matrix ((i : ι) → X i) ((i : ι) → X i) ℂ} (hP : IsSelfAdjoint P) :
    Subgroup (Gates X) where
  carrier := {g | IsLogical P g}
  mul_mem' {g h} hg hh := by
    change transversal (g * h) * P = P * transversal (g * h)
    rw [transversal_mul, mul_assoc, hh, ← mul_assoc, hg, mul_assoc]
  one_mem' := by
    change transversal 1 * P = P * transversal 1
    rw [transversal_one, one_mul, mul_one]
  inv_mem' {g} hg := by
    change transversal g⁻¹ * P = P * transversal g⁻¹
    have := congrArg conjTranspose hg
    rwa [conjTranspose_mul, conjTranspose_mul, transversal_conjTranspose, show Pᴴ = P from hP,
      eq_comm] at this

lemma isClosed_logicalGroup {P : Matrix ((i : ι) → X i) ((i : ι) → X i) ℂ}
    (hP : IsSelfAdjoint P) : IsClosed ((logicalGroup hP : Subgroup (Gates X)) : Set (Gates X)) :=
  isClosed_eq (continuous_transversal.mul continuous_const)
    (continuous_const.mul continuous_transversal)

instance {P : Matrix ((i : ι) → X i) ((i : ι) → X i) ℂ} (hP : IsSelfAdjoint P) :
    CompactSpace (logicalGroup hP) :=
  isCompact_iff_compactSpace.mp (isClosed_logicalGroup hP).isCompact

/-- The logical gates that act on the code as a scalar. -/
def phaseGroup {P : Matrix ((i : ι) → X i) ((i : ι) → X i) ℂ} (hP : IsCodeProjector P) :
    Subgroup (logicalGroup hP.isSelfAdjoint) where
  carrier := {g | ∃ z : ℂ, transversal (g : Gates X) * P = z • P}
  mul_mem' {g h} := by
    rintro ⟨z, hz⟩ ⟨w, hw⟩
    refine ⟨w * z, ?_⟩
    change transversal ((g : Gates X) * (h : Gates X)) * P = _
    rw [transversal_mul, mul_assoc, hw, mul_smul_comm, hz, smul_smul]
  one_mem' := ⟨1, by
    change transversal (1 : Gates X) * P = _
    rw [transversal_one, one_mul, one_smul]⟩
  inv_mem' {g} := by
    rintro ⟨z, hz⟩
    change ∃ w : ℂ, transversal ((g : Gates X)⁻¹) * P = w • P
    have key : P = z • (transversal ((g : Gates X)⁻¹) * P) := by
      rw [← mul_smul_comm, ← hz, ← mul_assoc, ← transversal_mul, inv_mul_cancel,
        transversal_one, one_mul]
    generalize transversal ((g : Gates X)⁻¹) = T at key ⊢
    by_cases hz0 : z = 0
    · refine ⟨0, ?_⟩
      rw [hz0, zero_smul] at key
      rw [key, mul_zero, zero_smul]
    · refine ⟨z⁻¹, ?_⟩
      calc T * P
          = z⁻¹ • (z • (T * P)) := by
            rw [smul_smul, inv_mul_cancel₀ hz0, one_smul]
        _ = z⁻¹ • P := by rw [← key]

end EastinKnill
