/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.UnitCutoff

/-! # Local uniform closure of the admissible class -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)


variable {f : X → ℝ}

/-- The approximants may depend on the compact set. -/
theorem admissible_of_approx (c : Continuous f)
    (approx : ∀ K : Set X, IsCompact K → ∃ M : ℝ, ∀ ε : ℝ, 0 < ε →
      ∃ g, h.Admissible d g ∧ (∀ x, |g x| ≤ M) ∧ ∀ x ∈ K, |g x - f x| ≤ ε) :
    h.Admissible d f := by
  have p (x : X) : ∃ V, IsOpen V ∧ x ∈ V ∧ ∃ u ∈ h.unitOn d V,
      ∀ᵐ y ∂μ, y ∈ V → D.j u y = f y := by
    obtain ⟨V,o,m,j⟩ := exists_isOpen_superset_and_isCompact_closure (isCompact_singleton (x := x))
    obtain ⟨a,ψ,cp,k,e,_,i,_⟩ := h.cutoff j isOpen_univ (subset_univ _)
    obtain ⟨M,A⟩ := approx _ k.isCompact
    obtain ⟨ε,_,he,l⟩ := exists_seq_strictAnti_tendsto_nhdsWithin (0:ℝ)
    choose g t b r using fun n => A (ε n) (he n)
    choose w u v z using fun n => h.unit_cutoff d (t n) (b n) cp k e o
      (fun _ hx => i (subset_closure hx))
    have s : MemLp (fun y => ψ y * f y) 2 μ :=
      (cp.mul c).memLp_of_hasCompactSupport k.mul_right
    let W := s.toLp _
    have q : Tendsto (fun n => D.j (w n)) atTop (𝓝 W) := by
      have l' : Tendsto (fun n => ε n * ‖D.j a‖) atTop (𝓝 0) := by
        simpa using (tendsto_nhds_of_tendsto_nhdsWithin l).mul_const ‖D.j a‖
      apply Metric.tendsto_nhds.mpr
      intro δ hd
      filter_upwards [l'.eventually (gt_mem_nhds hd)] with n hn
      rw [dist_eq_norm]
      refine lt_of_le_of_lt (Lp.norm_le_mul_norm_of_ae_le_mul ?_) hn
      filter_upwards [v n,e,s.coeFn_toLp,Lp.coeFn_sub (D.j (w n)) W] with y hy ha hw hs
      unfold W at *
      rw [hs,Pi.sub_apply,hy,hw,ha,← mul_sub,norm_mul,mul_comm]
      by_cases h' : y ∈ tsupport ψ
      · exact mul_le_mul_of_nonneg_right (r n y h') (norm_nonneg _)
      rw [image_eq_zero_of_notMem_tsupport h',norm_zero,mul_zero,mul_zero]
    obtain ⟨y,hy,ey⟩ := h.unitOn_limit d q ⟨_,Eventually.of_forall z⟩ u
    refine ⟨V,o,m (mem_singleton x),y,hy,?_⟩
    rw [ey]
    filter_upwards [s.coeFn_toLp] with a' ha hi
    exact ha.trans (by rw [show ψ a' = 1 from i (subset_closure hi),one_mul])
  refine ⟨c,?_,?_⟩
  · intro x _
    obtain ⟨V,o,m,u,_,e⟩ := p x
    exact ⟨V,o,m,u,e⟩
  suffices q : ∀ᵐ y ∂μ.restrict univ, h.localGamma d f y ≤ 1 by simpa using q
  apply patch_ae
  intro x _
  obtain ⟨V,o,m,u,t,e⟩ := p x
  refine ⟨V,o,m,?_⟩
  change ∀ᵐ y ∂μ.restrict V, h.formGamma d u y ≤ 1 at t
  filter_upwards [h.localGamma_rep d o e,t] with y hy he
  rwa [hy]

end
end LiYau.FormData.IsDirichlet
