/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Weight.Scale

/-! # Continuous rescaling of filtered operators down to radius zero -/

@[expose] public section

open Set Filter Topology
open scoped ContDiff
namespace LiYau.Horizontal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {U : ℕ → Submodule ℝ E}
variable [FiniteDimensional ℝ E]
namespace Weights
variable (W : Weights U) {r s : ℝ} {n : ℕ} {v : E}
local notation "κ" => Fin (Module.finrank ℝ E)

variable {A : E →L[ℝ] E} {k : ℕ}

/-- The operator increases filtration levels by at most the specified amount. -/
def Raises (U : ℕ → Submodule ℝ E) (A : E →L[ℝ] E) (k : ℕ) :=
  ∀ n, ∀ v ∈ U n, A v ∈ U (n+k)

/-- Rescale an operator in the basis adapted to the filtration. -/
def rescale (A : E →L[ℝ] E) (k : ℕ) (r : ℝ) : E →L[ℝ] E :=
  ∑ i, (W.B.coord i).toContinuousLinearMap.smulRight
    (W.normalized (W.level i+k) r (A (W.B i)))

theorem rescale_continuous (A : E →L[ℝ] E) (k : ℕ) : Continuous (W.rescale A k) := by
  unfold rescale
  apply continuous_finsetSum
  intro i _
  have j := W.normalized_continuous (W.level i + k)
  fun_prop

theorem rescale_basis (A : E →L[ℝ] E) (k : ℕ) (r : ℝ) (i : κ) :
    W.rescale A k r (W.B i) = W.normalized (W.level i+k) r (A (W.B i)) := by
  simp [rescale,Module.Basis.coord_apply,Finsupp.single_apply,ite_smul]

theorem rescale_eq (h : Raises U A k) (p : r ≠ 0) :
    W.rescale A k r = (r^k) • ((W.scale r⁻¹).comp (A.comp (W.scale r))) := by
  apply ContinuousLinearMap.coe_injective
  apply W.B.ext
  intro i
  change W.rescale A k r (W.B i) = r^k • W.scale r⁻¹ (A (W.scale r (W.B i)))
  rw [rescale_basis,W.normalized_eq (h _ _ (W.mem i)) p,scale_basis,
    map_smul,map_smul,map_smul,smul_smul,← pow_add]
  rw [show W.level i + k + 1 = k + (W.level i+1) by omega]

theorem rescale_apply (h : Raises U A k) (p : r ≠ 0) (v : E) :
    W.rescale A k r v = r^k • W.scale r⁻¹ (A (W.scale r v)) := by
  rw [rescale_eq _ h p]
  rfl

theorem rescale_normalized (h : Raises U A k) (j : v ∈ U n) (r : ℝ) :
    W.rescale A k r (W.normalized n r v) = W.normalized (n+k) r (A v) := by
  have a : Continuous (fun t => W.rescale A k t (W.normalized n t v)) :=
    (W.rescale_continuous A k).clm_apply ((W.normalized_continuous n).clm_apply continuous_const)
  have b : Continuous (fun t => W.normalized (n+k) t (A v)) :=
    (W.normalized_continuous _).clm_apply continuous_const
  have : (𝓝[{(0:ℝ)}ᶜ] r).NeBot := by
    by_cases q : r = 0
    · subst r; infer_instance
    exact mem_closure_iff_nhdsWithin_neBot.mp (subset_closure q)
  refine tendsto_nhds_unique_of_eventuallyEq
    ((a.tendsto r).mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ)))
    ((b.tendsto r).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have p : t ≠ 0 := ht
  rw [rescale_apply _ h p,W.normalized_eq j p,W.cancel p,W.normalized_eq (h _ _ j) p,
    map_smul,map_smul,map_smul,smul_smul,← pow_add]
  rw [show n + k + 1 = k + (n+1) by omega]

end Weights
end
end LiYau.Horizontal
