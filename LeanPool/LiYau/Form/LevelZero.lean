/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.UnitApprox

/-! # Vanishing on level sets of continuous local functions -/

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


/-- Subtract the clamp onto the interval from minus ε to ε. -/
def shrink (ε x : ℝ) := x - min ε (max (-ε) x)

theorem shrink_lip (ε : ℝ) : LipschitzWith 1 (shrink ε) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [shrink,Real.dist_eq,NNReal.coe_one,one_mul,abs_eq_max_neg]
  grind

omit [SigmaFinite μ] in
include h in
theorem shrink_seq (u : F) : ∃ ε : ℕ → ℝ, ∃ a : ℕ → F, (∀ n, 0 < ε n) ∧
    Tendsto a atTop (𝓝 u) ∧ ∀ n, ∀ᵐ x ∂μ, D.j (a n) x = shrink (ε n) (D.j u x) := by
  obtain ⟨ε,_,p,l⟩ := exists_seq_strictAnti_tendsto_nhdsWithin (0:ℝ)
  have z (n) : shrink (ε n) 0 = 0 := by
    simp [shrink,max_eq_right (neg_nonpos.mpr (p n).le),min_eq_right (p n).le]
  choose a e b using fun n => h.normal_contraction _ (z n) (shrink_lip (ε n)) u
  refine ⟨ε,a,p,h.graph_limit ?_ (tendsto_const_nhds (x := u)) b,e⟩
  let f := fun (n : ℕ) (x : X) => (D.j (a n) x - D.j u x)^2
  have t (n : ℕ) := sq_L2 (D.j (a n) - D.j u) (Lp.coeFn_sub _ _)
  have q : Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 (∫ _ : X, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => 4*(D.j u x)^2)
      (fun n => (t n).1.1) (((sq_L2 (D.j u) EventuallyEq.rfl).1).const_mul _) ?_ ?_
    · intro n
      filter_upwards [e n] with x hx
      have j : |D.j (a n) x| ≤ |D.j u x| := by
        simpa [Real.dist_eq,z,hx] using (shrink_lip (ε n)).dist_le_mul (D.j u x) 0
      have i := pow_le_pow_left₀ (abs_nonneg _) j 2
      rw [sq_abs,sq_abs] at i
      unfold f
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg (D.j (a n) x + D.j u x)]
    filter_upwards [ae_all_iff.mpr e] with x hx
    have r := tendsto_nhds_of_tendsto_nhdsWithin l
    have s := r.min (r.neg.max (tendsto_const_nhds (x := D.j u x)))
    have m : (0:ℝ) ⊓ max (-0) (D.j u x) = 0 := by simp
    rw [show min (0:ℝ) (max (-0) (D.j u x)) = 0 from m] at s
    simpa only [f,hx,Function.comp_apply,shrink,sub_sub_cancel_left,neg_zero,
      zero_pow (by decide : 2 ≠ 0)] using s.neg.pow 2
  rw [integral_zero] at q
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have r := q.sqrt
  rw [Real.sqrt_zero] at r
  exact r.congr' (Eventually.of_forall fun n =>
    (congrArg Real.sqrt (t n).2).trans (Real.sqrt_sq (norm_nonneg _)))

theorem localGamma_level_zero {f : X → ℝ} {U : Set X} (o : IsOpen U)
    (c : ContinuousOn f U) (hf : D.LocalDomain U f) :
    ∀ᵐ x ∂μ.restrict U, f x = 0 → h.localGamma d f x = 0 := by
  apply patch_ae
  intro x hx
  obtain ⟨V,p,m,u,e⟩ := hf x hx
  obtain ⟨ε,a,hε,l,b⟩ := h.shrink_seq u
  obtain ⟨s,_,j⟩ := h.formGamma_subseq d l
  have z (n) : ∀ᵐ y ∂μ, y ∈ V ∩ U → f y = 0 → h.formGamma d (a n) y = 0 := by
    let W := V ∩ (U ∩ f ⁻¹' Ioo (-ε n) (ε n))
    have op : IsOpen W := p.inter (c.isOpen_inter_preimage o isOpen_Ioo)
    have k : ∀ᵐ y ∂μ, y ∈ W → D.j (a n) y = 0 := by
      filter_upwards [e,b n] with y he hb hy
      have t : f y ∈ Ioo (-ε n) (ε n) := hy.2.2
      rw [hb,he hy.1,shrink,max_eq_right t.1.le,min_eq_right t.2.le,sub_self]
    filter_upwards [(ae_restrict_iff' op.measurableSet).mp (h.formGamma_const d op k)]
      with y he hy hi
    exact he ⟨hy.1,hy.2,show f y ∈ Ioo (-ε n) (ε n) by simp [hi,hε n]⟩
  refine ⟨V ∩ U,p.inter o,⟨m,hx⟩,?_⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left (h.localGamma_rep d p e),
    ae_restrict_mem (p.inter o).measurableSet,ae_restrict_of_ae j,ae_restrict_of_ae
      (ae_all_iff.mpr z)] with y hy hm hj hz hi
  rw [hy]
  exact tendsto_nhds_unique_of_eventuallyEq hj tendsto_const_nhds
    (Eventually.of_forall fun n => hz (s n) hm hi)

end
end LiYau.FormData.IsDirichlet
