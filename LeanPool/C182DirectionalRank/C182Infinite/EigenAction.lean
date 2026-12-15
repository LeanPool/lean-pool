/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182Infinite.Spectral
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Tactic.FunProp

/-! # Eigen Action -/

@[expose] public section
noncomputable section

open ContinuousLinearMap Set Filter
open scoped Topology InnerProductSpace InnerProduct CStarAlgebra ContinuousFunctionalCalculus

namespace C182Infinite

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "EndH" => H →L[ℂ] H

omit [CompleteSpace H] in
theorem eigenvalue_mem_real_spectrum {B : EndH} {ev : ℝ} {v : H}
    (hv : v ≠ 0) (he : B v = ev • v) : ev ∈ spectrum ℝ B := by
  rw [spectrum.mem_iff]
  rintro ⟨u,hu⟩
  have hz : (u : EndH) v = 0 := by
    rw [hu]
    change (algebraMap ℝ EndH ev - B) v = _
    rw [sub_apply,he,Algebra.algebraMap_eq_smul_one,smul_apply,one_apply_eq_self,sub_self]
  have hh := congrArg (fun P : EndH => P v) u.inv_mul
  change (↑u⁻¹ : EndH) ((↑u : EndH) v) = v at hh
  rw [hz,map_zero] at hh
  exact hv hh.symm

/-- Point evaluation of the ordinary real continuous functional calculus on
an actual real eigenvector; proved by Stone–Weierstrass induction. -/
theorem cfc_apply_eigenvector (B : EndH) (hB : IsSelfAdjoint B)
    {ev : ℝ} {v : H} (hv : v ≠ 0) (he : B v = ev • v) {f : ℝ → ℝ}
    (hf : ContinuousOn f (spectrum ℝ B)) : (cfc f B) v = f ev • v := by
  let μ : spectrum ℝ B := ⟨ev,eigenvalue_mem_real_spectrum hv he⟩
  have hc (g : C(spectrum ℝ B,ℝ)) : (cfcHom hB g) v = g μ • v := by
    induction g using ContinuousMap.induction_on_of_compact with
    | const r =>
      change (cfcHom hB (algebraMap ℝ C(spectrum ℝ B,ℝ) r)) v = r • v
      rw [AlgHomClass.commutes,Algebra.algebraMap_eq_smul_one,smul_apply,one_apply_eq_self]
    | id =>
      rw [cfcHom_id hB]
      exact he
    | star_id =>
      rw [map_star,cfcHom_id hB,hB.star_eq]
      change B v = ((starRingEnd ℝ) ev) • v
      simpa only [starRingEnd_apply,star_trivial] using he
    | add g k hg hk =>
      rw [map_add,add_apply,hg,hk]
      exact (add_smul (g μ) (k μ) v).symm
    | mul g k hg hk =>
      rw [map_mul]
      change (cfcHom hB g) ((cfcHom hB k) v) = (g μ*k μ) • v
      rw [hk,map_smul_of_tower,hg,smul_smul,mul_comm]
    | frequently g hg =>
      have h₁ : Continuous (fun u : C(spectrum ℝ B,ℝ) => (cfcHom hB u) v) :=
        (ContinuousLinearMap.apply ℂ H v).continuous.comp (cfcHom_continuous hB)
      have h₂ : Continuous (fun u : C(spectrum ℝ B,ℝ) => u μ • v) :=
        (continuous_eval_const μ).smul
          (show Continuous (fun _ : C(spectrum ℝ B,ℝ) => v) from continuous_const)
      exact (isClosed_eq h₁ h₂).mem_of_frequently_of_tendsto hg tendsto_id
  rw [cfc_apply f B hB hf]
  exact hc ⟨_,hf.domRestrict⟩

end C182Infinite
