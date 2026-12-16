/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.PatchBall
public import LeanPool.EffectiveBGT.RankTorsion

/-! A development with all its torsion at radius zero gives
a torsion-free quotient of its unit-ball subgroup. -/

@[expose] public noncomputable section
namespace BGT.Layers.Patch
open Finset Subgroup Local Local.Paths

variable {G H : Type} [Group H] {L : Local G} {K : Local.Budget} {A : Finset G}
  {R : Regular L A K} {ρ : ℝ} (P : Patch R ρ H)

open Classical in
theorem separated (exactly : ∀ z : H, IsOfFinOrder z → z ∈ P.img 0) : Aperiodic P.W := by
  let : Finite P.kernel := (P.img 0).finite_toSet.to_subtype
  apply Isolated.quotient
  intro x n pn e
  have v : IsOfFinOrder (x.val ^ n) := finite_order P.kernel (by
    rw [← Subgroup.coe_pow]
    exact e)
  exact exactly _ (v.of_pow pn.ne')

end BGT.Layers.Patch
