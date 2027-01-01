/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.LocalDomain
public import LeanPool.LiYau.Form.Product

/-! # Gluing bounded local representatives on compact sets -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData
noncomputable section

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}

private def Patch (D : FormData μ F) (f : X → ℝ) (S : Set X) : Prop :=
  ∃ a b : F, ∀ᵐ y ∂μ, D.j b y ∈ Icc (0:ℝ) 1 ∧ (y ∈ S → D.j b y = 1) ∧
    D.j a y = f y * D.j b y

namespace IsDirichlet
variable [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)

variable {f : X → ℝ} {M : ℝ} {S T U : Set X}
include h

private theorem patch_union (b : ∀ y, |f y| ≤ M) (p : D.Patch f S) (q : D.Patch f T) :
    D.Patch f (S ∪ T) := by
  obtain ⟨a,r,e⟩ := p
  obtain ⟨c,s,k⟩ := q
  have br : ∀ᵐ y ∂μ, |D.j r y| ≤ 1 :=
    e.mono fun _ hy => by rw [abs_of_nonneg hy.1.1]; exact hy.1.2
  have bs : ∀ᵐ y ∂μ, |D.j s y| ≤ 1 :=
    k.mono fun _ hy => by rw [abs_of_nonneg hy.1.1]; exact hy.1.2
  have ba : ∀ᵐ y ∂μ, |D.j a y| ≤ M := by
    filter_upwards [e,br] with y he hr
    rw [he.2.2,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hr).trans (b y)
  obtain ⟨u,hu⟩ := h.bounded_product r s br bs
  obtain ⟨v,hv⟩ := h.bounded_product a s ba bs
  refine ⟨a+c-v,r+s-u,?_⟩
  rw [map_sub,map_sub,map_add,map_add]
  filter_upwards [e,k,hu,hv,Lp.coeFn_add (D.j a) (D.j c),Lp.coeFn_add (D.j r) (D.j s),
    Lp.coeFn_sub (D.j a + D.j c) (D.j v),Lp.coeFn_sub (D.j r + D.j s) (D.j u)]
    with y he hk h1 h2 h3 h4 h5 h6
  rw [h5,h6,Pi.sub_apply,Pi.sub_apply,h3,h4,Pi.add_apply,Pi.add_apply,h1,h2,he.2.2,hk.2.2]
  obtain ⟨⟨l,r'⟩,j,_⟩ := he
  obtain ⟨⟨m,s'⟩,i,_⟩ := hk
  refine ⟨⟨?_,?_⟩,?_,by ring⟩
  · nlinarith
  · nlinarith
  · rintro (hy|hy)
    · rw [j hy]; ring
    rw [i hy]; ring

private theorem local_patch (hf : D.LocalDomain U f) (b : ∀ y, |f y| ≤ M)
    {x : X} (hx : x ∈ U) : ∃ V ∈ 𝓝 x, D.Patch f V := by
  obtain ⟨W,o,m,a,ba,e⟩ := h.local_clip hf ((abs_nonneg _).trans (b x)) b hx
  obtain ⟨V,hv,hxv,hvw,hk⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := x)) o (singleton_subset_iff.mpr m)
  obtain ⟨r,ψ,_,_,er,bψ,kψ,sψ⟩ := h.cutoff hk o hvw
  have br : ∀ᵐ y ∂μ, |D.j r y| ≤ 1 := by
    filter_upwards [er] with y he
    rw [he,abs_of_nonneg (bψ y).1]
    exact (bψ y).2
  obtain ⟨c,ec⟩ := h.bounded_product a r ba br
  refine ⟨V,hv.mem_nhds (hxv (mem_singleton x)),c,r,?_⟩
  filter_upwards [er,ec,e] with y hr hc ha
  rw [hc,hr]
  refine ⟨bψ y,fun hy => kψ (subset_closure hy),?_⟩
  by_cases hy : y ∈ W
  · rw [ha hy]
  rw [image_eq_zero_of_notMem_tsupport (mt (@sψ y) hy),mul_zero,mul_zero]

private theorem patch_compact (hf : D.LocalDomain U f) (b : ∀ y, |f y| ≤ M)
    {K : Set X} (hk : IsCompact K) (hi : K ⊆ U) :
    D.Patch f K := by
    apply hk.induction_on (p := D.Patch f)
    · refine ⟨0,0,?_⟩
      rw [map_zero]
      filter_upwards [Lp.coeFn_zero ℝ 2 μ] with y he
      rw [he]; simp
    · rintro S T i ⟨a,r,e⟩
      exact ⟨a,r,e.mono fun _ he => ⟨he.1,fun hy => he.2.1 (i hy),he.2.2⟩⟩
    · exact fun _ _ => h.patch_union b
    intro x hx
    obtain ⟨V,hv,p⟩ := h.local_patch hf b (hi hx)
    exact ⟨V,mem_nhdsWithin_of_mem_nhds hv,p⟩

theorem lift_compact (hf : D.LocalDomain U f) (b : ∀ y, |f y| ≤ M)
    {K : Set X} (hk : IsCompact K) (hi : K ⊆ U) :
    ∃ a : F, ∀ᵐ y ∂μ, y ∈ K → D.j a y = f y := by
  have p := h.patch_compact hf b hk hi
  obtain ⟨a,r,e⟩ := p
  refine ⟨a,?_⟩
  filter_upwards [e] with y he hy
  rw [he.2.2,he.2.1 hy,mul_one]


theorem compact_support_lift (hf : D.LocalDomain U f) (c : Continuous f)
    (k : HasCompactSupport f) (i : tsupport f ⊆ U) :
    ∃ a : F, ⇑(D.j a) =ᵐ[μ] f := by
  obtain ⟨M,b⟩ := (show IsCompact (tsupport f) from k).exists_bound_of_continuousOn c.continuousOn
  have B : ∀ y, |f y| ≤ |M| := by
    intro y
    by_cases hy : y ∈ tsupport f
    · exact (b y hy).trans (le_abs_self _)
    rw [image_eq_zero_of_notMem_tsupport hy,abs_zero]
    exact abs_nonneg _
  obtain ⟨a,r,e⟩ := h.patch_compact hf B k i
  refine ⟨a,?_⟩
  filter_upwards [e] with y he
  rw [he.2.2]
  by_cases hy : y ∈ tsupport f
  · rw [he.2.1 hy,mul_one]
  rw [image_eq_zero_of_notMem_tsupport hy,zero_mul]

end IsDirichlet

variable {G : EnergyStructure X} [CompleteSpace F] [LocallyCompactSpace X]
  [SecondCountableTopology X] [BorelSpace X] [G.μ.Regular] {D' : FormData G.μ F}

/-- Compatibility reduces to the local-domain identification and energy-density
identity. Compactly supported local functions lift by the form axioms. -/
theorem compatible_of_local (h : D'.IsDirichlet)
    (local_eq : ∀ f, G.Floc univ f ↔ D'.LocalDomain univ f)
    (energy : ∀ a f, ⇑(D'.j a) =ᵐ[G.μ] f →
      Integrable (G.Γ f) G.μ ∧ D'.energy a a = ∫ x, G.Γ f x ∂G.μ) :
    Compatible G D' :=
  ⟨fun a f e => ⟨(local_eq f).mpr (.of_global e),energy a f e⟩,
    fun f c k hf => h.compact_support_lift ((local_eq f).mp hf) c k (subset_univ _)⟩

end
end LiYau.FormData
