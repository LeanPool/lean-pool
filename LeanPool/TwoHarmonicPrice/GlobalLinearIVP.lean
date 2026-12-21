/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.GlobalWeightedPicard
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-! # The native forced linear initial-value problem on a compact interval -/

@[expose] public section

noncomputable section

open Function Set
open scoped NNReal Topology

namespace C201.AppendixB.GlobalIVP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {L : ℝ} (A : ℝ → E →L[ℝ] E) (b : ℝ → E)

/-- A solution with its actual one-sided endpoint derivatives. -/
def Solves (L : ℝ) (z : E) (u : ℝ → E) : Prop :=
  u 0 = z ∧ ∀ t ∈ Icc 0 L, HasDerivWithinAt u (A t (u t) + b t) (Icc 0 L) t

omit [CompleteSpace E] in
private theorem field_lipschitz {K : ℝ≥0} {t : ℝ} (ht : ‖A t‖ ≤ K) :
    LipschitzWith K (fun x ↦ A t x + b t) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := (ContinuousLinearMap.lipschitzWith_of_opNorm_le ht).dist_le_mul x y
  simpa only [dist_eq_norm, add_sub_add_right_eq_sub] using h

private theorem compact_bound (hA : ∀ x, ContinuousOn (fun t ↦ A t x) (Icc 0 L)) :
    ∃ K : ℝ≥0, ∀ t ∈ Icc 0 L, ‖A t‖ ≤ K := by
  have hpt (x : E) : ∃ B, ∀ t : Icc (0 : ℝ) L, ‖A t x‖ ≤ B := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hA x)
    exact ⟨B, fun t ↦ hB t t.property⟩
  obtain ⟨B, hB⟩ := banach_steinhaus (g := fun t : Icc (0 : ℝ) L ↦ A t) hpt
  exact ⟨⟨max B 0, le_max_right _ _⟩, fun t ht ↦ (hB ⟨t, ht⟩).trans (le_max_left _ _)⟩

/-- Strong operator continuity and continuous forcing on the given closed interval
suffice for existence. The Banach–Steinhaus theorem supplies the uniform operator bound. -/
theorem exists_global_linear_ivp (hL : 0 ≤ L)
    (hA : ∀ x, ContinuousOn (fun t ↦ A t x) (Icc 0 L)) (hb : ContinuousOn b (Icc 0 L))
    (z : E) :
    ∃ u : ℝ → E, Solves A b L z u ∧ ∀ t ∈ Icc 0 L, HasDerivAt u (A t (u t) + b t) t := by
  obtain ⟨K, hK⟩ := compact_bound A hA
  let G := fun (t : ℝ) (x : E) ↦ A t x + b t
  have hG : ContinuousOn (uncurry G) (Icc 0 L ×ˢ univ) := by
    apply continuousOn_prod_of_continuousOn_lipschitzOnWith' _ K
    · exact fun t ht ↦ (field_lipschitz A b (hK t ht)).lipschitzOnWith
    · exact fun x _ ↦ (hA x).add hb
  let p := projIcc 0 L hL
  let F := fun t x ↦ G (p t) x
  have hF : Continuous (uncurry F) := by
    apply hG.comp_continuous (f := fun v : ℝ × E ↦ ((p v.1 : ℝ), v.2))
    · exact
        ((continuous_subtypeVal.comp (continuous_projIcc.comp continuous_fst)).prodMk
          continuous_snd)
    · exact fun v ↦ ⟨(p v.1).property, trivial⟩
  have hLip (t : ℝ) : LipschitzWith K (F t) := field_lipschitz A b (hK _ (p t).property)
  obtain ⟨u, h0, hu⟩ := exists_solution_of_uniform_lipschitz hL F hF K hLip z
  have hder (t : ℝ) (ht : t ∈ Icc 0 L) : HasDerivAt u (A t (u t) + b t) t := by
    simpa only [F, G, p, projIcc_of_mem _ ht] using hu t ht
  exact ⟨u, ⟨h0, fun t ht ↦ (hder t ht).hasDerivWithinAt⟩, hder⟩

/-- Uniqueness compares every actual solution with the same initial datum,
including solutions given only with one-sided derivatives at the endpoints. -/
theorem global_linear_ivp_unique (hA : ∀ x, ContinuousOn (fun t ↦ A t x) (Icc 0 L)) {z : E}
    {u v : ℝ → E} (hu : Solves A b L z u) (hv : Solves A b L z v) : EqOn u v (Icc 0 L) := by
  obtain ⟨K, hK⟩ := compact_bound A hA
  have hright (t : ℝ) (ht : t ∈ Ico 0 L) : Icc 0 L ∈ 𝓝[≥] t :=
    Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)
  apply
    ODE_solution_unique_of_mem_Icc_right (K := K) (v := fun t x ↦ A t x + b t) (s := fun _ ↦
      univ)
  · exact fun t ht ↦ (field_lipschitz A b (hK t (Ico_subset_Icc_self ht))).lipschitzOnWith
  · exact HasDerivWithinAt.continuousOn hu.2
  · exact fun t ht ↦ (hu.2 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (hright t ht)
  · exact fun _ _ ↦ trivial
  · exact HasDerivWithinAt.continuousOn hv.2
  · exact fun t ht ↦ (hv.2 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (hright t ht)
  · exact fun _ _ ↦ trivial
  · exact hu.1.trans hv.1.symm

/-- The forced solution is the sum of the zero-initial forced solution and
the homogeneous solution with the given initial datum. -/
theorem global_linear_ivp_affine (hA : ∀ x, ContinuousOn (fun t ↦ A t x) (Icc 0 L)) {z : E}
    {u w v : ℝ → E} (hu : Solves A b L z u) (hw : Solves A b L 0 w)
    (hv : Solves A (fun _ ↦ 0) L z v) : EqOn u (fun t ↦ w t + v t) (Icc 0 L) := by
  apply global_linear_ivp_unique A b hA hu
  refine ⟨by simp [hw.1, hv.1], fun t ht ↦ ?_⟩
  simpa only [map_add, add_zero, add_right_comm] using (hw.2 t ht).fun_add (hv.2 t ht)

end C201.AppendixB.GlobalIVP
