/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.PartExtension

/-! # Uniform approximation on an open subspace with fixed support control -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData
noncomputable section
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {U V : Set X} {f g : X → ℝ}
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
    {a b : F}
namespace IsDirichlet
variable [CompleteSpace F] (h : D.IsDirichlet)
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X] [μ.Regular]

include h in
theorem part_uniform_bound (o : IsOpen U) {v : U → ℝ} (c : Continuous v)
    (k : HasCompactSupport v) :
    ∃ w : D.partSpace U, ∃ χ : U → ℝ, ⇑((D.part o.measurableSet).j w) =ᵐ[subMeasure μ U] χ ∧
      (∀ x, |χ x| ≤ 1) ∧ ∀ ε > (0:ℝ), ∃ a : D.partSpace U, ∃ g : U → ℝ,
      Continuous g ∧ HasCompactSupport g ∧ ⇑((D.part o.measurableSet).j a) =ᵐ[subMeasure μ U] g ∧
      (∀ x, |g x - v x| ≤ ε * |χ x|) ∧ (∀ x, |g x - v x| < ε) := by
  obtain ⟨t,l⟩ := compact_extendZero k
  obtain ⟨b,ψ,q,r,e,j,m,n⟩ := h.cutoff t.isCompact o l
  have b' : b ∈ D.partCore U :=
    ⟨ψ,q,e,tsupport ψ,r.isCompact,n,fun _ hx => image_eq_zero_of_notMem_tsupport hx⟩
  let w : D.partSpace U := ⟨b,partCore_le D U b'⟩
  have bound (x) : |ψ x| ≤ 1 := by rw [abs_of_nonneg (j x).1]; exact (j x).2
  refine ⟨w,ψ ∘ Subtype.val,(part_ae _ w).trans ?_,fun x => bound _,?_⟩
  · exact (ae_restrict_iff_subtype o.measurableSet).mp (ae_restrict_of_ae e)
  intro ε hε
  obtain ⟨a,g,cg,kg,i,u⟩ := h.uniform _ (continuous_extendZero o c k) t ε hε
  obtain ⟨M,p⟩ := kg.exists_bound_of_continuous cg
  obtain ⟨z,hz⟩ := h.bounded_product b a (M := 1) (N := M)
    (e.mono fun x hx => hx.symm ▸ bound x) (i.mono fun x hx => hx.symm ▸ p x)
  have f : ⇑(D.j z) =ᵐ[μ] ψ * g := by
    filter_upwards [hz,e,i] with x hx hy he
    rw [hx,hy,he,Pi.mul_apply]
  have z' : z ∈ D.partCore U := by
    refine ⟨_,q.mul cg,f,tsupport ψ,r.isCompact,n,fun x hx => ?_⟩
    rw [Pi.mul_apply,image_eq_zero_of_notMem_tsupport hx,zero_mul]
  let y : D.partSpace U := ⟨z,partCore_le D U z'⟩
  have error (x : U) : |(ψ * g) x.val - v x| = |g x.val - extendZero U v x.val| * |ψ x.val| := by
    have a : ψ x.val * extendZero U v x.val = extendZero U v x.val := by
      by_cases h' : x.val ∈ tsupport (extendZero U v)
      · rw [m h',Pi.one_apply,one_mul]
      rw [image_eq_zero_of_notMem_tsupport h',mul_zero]
    rw [← abs_mul,mul_comm _ (ψ x.val), mul_sub,a,extendZero_val,Pi.mul_apply]
  refine ⟨y,(ψ*g) ∘ Subtype.val,(q.mul cg).comp continuous_subtype_val,?_,
    (part_ae _ y).trans ?_,?_,?_⟩
  · have s : IsCompact ((Subtype.val : U → X) ⁻¹' tsupport ψ) := by
      rw [IsEmbedding.subtypeVal.isCompact_iff,image_preimage_eq_of_subset]
      · exact r.isCompact
      rwa [Subtype.range_coe]
    refine HasCompactSupport.of_support_subset_isCompact s fun x hx => ?_
    by_contra he
    exact hx (by simp [image_eq_zero_of_notMem_tsupport (show x.val ∉ tsupport ψ from he)])
  · exact (ae_restrict_iff_subtype o.measurableSet).mp (ae_restrict_of_ae f)
  · intro x
    exact (error x).le.trans (mul_le_mul_of_nonneg_right (u _).le (abs_nonneg _))
  intro x
  exact (error x).trans_lt ((mul_le_of_le_one_right (abs_nonneg _) (bound _)).trans_lt (u _))

end IsDirichlet
end
end LiYau.FormData
