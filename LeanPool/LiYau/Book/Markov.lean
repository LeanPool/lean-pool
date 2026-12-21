/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Book.Lower
public import LeanPool.LiYau.Book.Core

/-! # Markov property of the closed book form -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped ENNReal NNReal
namespace LiYau.Book
noncomputable section
variable {N d : ℕ} {r s t v D A δ : ℝ} {same : Bool}
open WithLp
variable {u v w : Flat d}
variable {i j : Fin N}
variable {x y : Point N d}
variable {f g : Point N d → ℝ} {K L : ℝ≥0}
open scoped ContDiff
theorem core_contract (a : Space N d) (m : a.val ∈ core N d) :
    ∃ b : Space N d, (∀ᵐ x ∂μ N d, (form N d).j b x = min 1 (max 0 ((form N d).j a x))) ∧
      (form N d).energy b b ≤ (form N d).energy a a := by
  obtain ⟨f, ⟨K, c⟩, k, (j : ⇑((form N d).j a) =ᵐ[μ N d] f),
    (w : ⇑(slopeL N d a) =ᵐ[μ N d] grad f)⟩ := m
  let P (x : ℝ) := min 1 (max 0 x)
  have p : LipschitzWith 1 P := (LipschitzWith.id.const_max 0).const_min 1
  have t : HasCompactSupport (P ∘ f) := by
    refine HasCompactSupport.of_support_subset_isCompact k.isCompact fun x h =>
      subset_tsupport f (fun e => h ?_)
    simp [P,e]
  obtain ⟨b,i,q⟩ := lip_mem (p.comp c) t
  refine ⟨b,?_,?_⟩
  · filter_upwards [i,j] with x u v
    rw [u,v];rfl
  rw [energy_self,energy_self]
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [q,w] with x u v
  rw [u,v]
  exact clamp_grad (c.continuous.comp (fold_cont x.idx)) x.flat

theorem markov (a : Space N d) :
    ∃ b : Space N d, (∀ᵐ x ∂μ N d, (form N d).j b x = min 1 (max 0 ((form N d).j a x))) ∧
      (form N d).energy b b ≤ (form N d).energy a a := by
  obtain ⟨u, inCore, tends⟩ := seq a
  exact (form N d).markov_of_core graph_norm tends (fun n => core_contract (u n) (inCore n))

end
end LiYau.Book
