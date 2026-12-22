/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Interval.AC

/-! # The Neumann form is a strongly local regular Dirichlet form -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace LiYau.Interval

lemma contraction_deriv {T f : ℝ → ℝ} (hl : LipschitzWith 1 T) {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ (T ∘ f) x) :
    ‖deriv (T ∘ f) x‖ ≤ ‖deriv f x‖ := by
  apply le_of_tendsto_of_tendsto hg.hasDerivAt.tendsto_slope_zero.norm
    hf.hasDerivAt.tendsto_slope_zero.norm
  apply Eventually.of_forall
  intro t
  dsimp only
  rw [norm_smul,norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa only [Function.comp_apply,← dist_eq_norm,one_mul,NNReal.coe_one] using
    hl.dist_le_mul (f (x+t)) (f x)

theorem contraction (u : F) {T : ℝ → ℝ} (hl : LipschitzWith 1 T) :
    ∃ v : F, (∀ᵐ x ∂(volume : Measure X), form.j v x = T (form.j u x)) ∧
      form.energy v v ≤ form.energy u u := by
  obtain ⟨f,hf,he,hd⟩ := representative u
  have hg := hl.comp_absolutelyContinuousOnInterval hf
  let d := fun x : X => deriv (T ∘ f) x
  have hb : ∀ᵐ x ∂volume, ‖d x‖ ≤ ‖grad u x‖ := by
    filter_upwards [ac_deriv_ae hf,ac_deriv_ae hg,hd] with x hx hy hz
    rw [← hz]
    exact contraction_deriv hl hx hy
  have hm : MemLp d 2 volume := (Lp.memLp (grad u)).mono
    (((measurable_deriv _).comp measurable_subtype_coe).aestronglyMeasurable) hb
  obtain ⟨v,hv,heq⟩ := of_ac hg (w := hm.toLp d) hm.coeFn_toLp.symm
  refine ⟨v,?_,?_⟩
  · filter_upwards [he,hv] with x hx hy
    rw [hx,hy]
    rfl
  rw [energy_self,energy_self,heq]
  refine pow_le_pow_left₀ (norm_nonneg _) (Lp.norm_le_norm_of_ae_le ?_) 2
  filter_upwards [hm.coeFn_toLp,hb] with x hx hx'
  rwa [hx]

theorem dirichlet : form.IsDirichlet where
  injective := injective
  dense := dense
  symm := fun u v => by rw [energy_eq,energy_eq,real_inner_comm]
  nonneg := fun u => by rw [energy_self]; positivity
  graph := graph_norm
  markov := fun u => contraction u (T := fun t => min 1 (max 0 t)) (by
    simpa using (LipschitzWith.const (1:ℝ)).min
      ((LipschitzWith.const (0:ℝ)).max (LipschitzWith.id (α := ℝ))))
  core := fun u => by
    obtain ⟨f,hf,he,_⟩ := representative u
    exact subset_closure ⟨_,acContinuous hf,HasCompactSupport.of_compactSpace _,he⟩
  uniform := fun g hg _ ε hε => uniform g hg ε hε
  stronglyLocal := stronglyLocal

end LiYau.Interval
