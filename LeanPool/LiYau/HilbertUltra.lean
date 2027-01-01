/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.InnerProductSpace.Dual

/-! # Weak limits of bounded families along an ultrafilter -/

@[expose] public section

open Filter Set Topology
namespace LiYau
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {a : ι → E} {C : ℝ}

theorem weak_ultralimit (U : Ultrafilter ι) (b : ∀ v : E, ∀ᶠ r in U.toFilter,
    |inner ℝ v (a r)| ≤ C * ‖v‖) :
    ∃ w : E, ∀ v, Tendsto (fun r => inner ℝ v (a r)) U.toFilter (𝓝 (inner ℝ v w)) := by
  let L (v : E) := limUnder U.toFilter (fun r => inner ℝ v (a r))
  have t (v : E) : Tendsto (fun r => inner ℝ v (a r)) U.toFilter (𝓝 (L v)) := by
    have k : (U.map (fun r => inner ℝ v (a r))).toFilter ≤ 𝓟 (Icc (-(C*‖v‖)) (C*‖v‖)) := by
      rw [Ultrafilter.coe_map,le_principal_iff,mem_map]
      exact (b v).mono fun r h => abs_le.mp h
    obtain ⟨x,_,hx⟩ := isCompact_Icc.ultrafilter_le_nhds _ k
    exact tendsto_nhds_limUnder ⟨x,hx⟩
  let f : E →ₗ[ℝ] ℝ := {
    toFun := L
    map_add' := fun v w => tendsto_nhds_unique (t (v+w))
      (((t v).add (t w)).congr' (Eventually.of_forall fun _ => (inner_add_left _ _ _).symm))
    map_smul' := fun c v => tendsto_nhds_unique (t (c • v))
      (((t v).const_mul c).congr' (Eventually.of_forall fun _ => (real_inner_smul_left _ _
        _).symm)) }
  let g := f.mkContinuous C (fun v => by
    rw [Real.norm_eq_abs]
    exact le_of_tendsto (t v).abs (b v))
  refine ⟨(InnerProductSpace.toDual ℝ E).symm g,fun v => ?_⟩
  rw [real_inner_comm,InnerProductSpace.toDual_symm_apply]
  exact t v

end LiYau
