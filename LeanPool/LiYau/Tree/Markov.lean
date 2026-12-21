/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Tree.GraphCore
public import LeanPool.LiYau.Tree.Lower

/-! # The Markov property for the closed arclength graph -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal
namespace LiYau
noncomputable section
namespace Tree
variable {X : Type*} [MetricSpace X] {x y z u v : X} {r s : ℝ}

namespace Atlas
variable {T : Atlas X} [MeasurableSpace X] [BorelSpace X]
  {f g : X → ℝ} {K L : ℝ≥0}
local notation "ℓ" => (μH[1] : Measure X)
variable [IsFiniteMeasureOnCompacts (μH[1] : Measure X)]

theorem core_contract (a : T.Space) (m : a.val ∈ T.core) :
    ∃ b : T.Space, (∀ᵐ x ∂ℓ, T.form.j b x = min 1 (max 0 (T.form.j a x))) ∧
      T.form.energy b b ≤ T.form.energy a a := by
  obtain ⟨f,⟨K,c⟩,k,(j : ⇑(T.form.j a) =ᵐ[ℓ] f),(w : ⇑(T.slopeL a) =ᵐ[ℓ] T.grad f)⟩ := m
  let P (x : ℝ) := min 1 (max 0 x)
  have p : LipschitzWith 1 P := (LipschitzWith.id.const_max 0).const_min 1
  have t : HasCompactSupport (P ∘ f) := by
    refine HasCompactSupport.of_support_subset_isCompact k.isCompact fun x h =>
      subset_tsupport f (fun e => h ?_)
    simp [P,e]
  obtain ⟨b,i,q⟩ := T.lip_mem (p.comp c) t
  refine ⟨b,?_,?_⟩
  · filter_upwards [i,j] with x u v
    rw [u,v];rfl
  rw [energy_self,energy_self]
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [q,w,T.contract c p] with x u v l
  simpa only [u,v,Real.norm_eq_abs] using l
theorem markov (a : T.Space) :
    ∃ b : T.Space, (∀ᵐ x ∂ℓ, T.form.j b x = min 1 (max 0 (T.form.j a x))) ∧
      T.form.energy b b ≤ T.form.energy a a := by
  obtain ⟨u, inCore, tends⟩ := seq a
  exact T.form.markov_of_core graph_norm tends (fun n => core_contract (u n) (inCore n))

end Atlas
end Tree
end
end LiYau
