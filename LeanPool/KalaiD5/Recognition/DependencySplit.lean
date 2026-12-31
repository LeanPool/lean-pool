/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import LeanPool.KalaiD5.LocalGeometry.FacetLevels

/-!
# Two group dependencies split off a product

In the setting (S), with the facets indexed by `e : α ⊕ β ≃ {G // G.rank = finrank ℝ W}`,
`ν k = facetNormal F (e k)`, `X = ⨅ j, ker (ν (inr j))` and `Y = ⨅ i, ker (ν (inl i))`, suppose
that `|α| + |β| = finrank W + 2` and that `depBody ν` contains a point `z₁` vanishing on the `inl`
group and a point `z₂` vanishing on the `inr` group. Then:

* `isCompl_iInf_ker_of_mem_depBody` (a): `X` and `Y` are complementary, of dimensions `|α| - 1`
  and `|β| - 1`;
* `eq_inter_add_inter_of_mem_depBody` (b): `F = (F ∩ X) + (F ∩ Y)`;
* `exists_inter_eq_vadd_segment_of_mem_depBody` (c): if `|β| = 2` (and `W ≠ 0`), then `F ∩ Y` is a
  segment `m +ᵥ [-v, v]` with `m, v ∈ Y` and `v ≠ 0`.

Part (a) is a count: `z₁` gives a nonzero dependency of the `inr` normals and `z₂` one
of the `inl` normals, the spans `U₂`, `U₁` of the two groups add up to the dual space
(`span_range_facetNormal`), and `X`, `Y` are their dual coannihilators. The linear algebra is the
private generic statement `isCompl_iInf_ker_aux`, for any family of functionals spanning the dual.
In (c), `F ∩ Y` is described through a point `y₀ ∈ Y` with `ν₁ y₀ = 1`: every `y ∈ Y` is
`ν₁ y • y₀`, because all normals vanish on `y - ν₁ y • y₀`.
-/

@[expose] public section

open Set Module Pointwise

namespace KalaiD5

section LinearAlgebra

/-- A finite family with a dependency `∑ c i • f i = 0` whose coefficients do not sum to zero
spans a space of dimension less than the size of the family. -/
private theorem finrank_range_lt_card_of_sum_smul_eq_zero {V ι : Type*} [AddCommGroup V]
    [Module ℝ V] [Fintype ι] {f : ι → V} {c : ι → ℝ} (hc : ∑ i, c i • f i = 0)
    (hne : ∑ i, c i ≠ 0) : (Set.range f).finrank ℝ < Fintype.card ι := by
  refine lt_of_le_of_ne (finrank_range_le_card f) fun h ↦ hne ?_
  have hli := linearIndependent_iff_card_eq_finrank_span.2 h.symm
  simp [Fintype.linearIndependent_iff.1 hli c hc]

/-- The common kernel of a family of functionals is the dual coannihilator of their span. -/
private theorem iInf_ker_eq_dualCoannihilator_span {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    (f : ι → Module.Dual ℝ V) :
    ⨅ i, LinearMap.ker (f i) = (Submodule.span ℝ (Set.range f)).dualCoannihilator := by
  ext x
  rw [← SetLike.mem_coe (p := Submodule.dualCoannihilator _), Submodule.coe_dualCoannihilator_span]
  simp [Submodule.mem_iInf]

variable {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]

/-- The linear algebra of part (a): for a family of functionals spanning
the dual, indexed by `ι₁ ⊕ ι₂` with `|ι₁| + |ι₂| = finrank W + 2`, if neither group is linearly
independent, the common kernels of the two groups are complementary, of dimensions `|ι₁| - 1` and
`|ι₂| - 1`. -/
private theorem isCompl_iInf_ker_aux {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (f : ι₁ ⊕ ι₂ → Module.Dual ℝ W) (hspan : Submodule.span ℝ (Set.range f) = ⊤)
    (hcard : Fintype.card ι₁ + Fintype.card ι₂ = finrank ℝ W + 2)
    (h₁ : (Set.range fun i ↦ f (Sum.inl i)).finrank ℝ < Fintype.card ι₁)
    (h₂ : (Set.range fun j ↦ f (Sum.inr j)).finrank ℝ < Fintype.card ι₂) :
    IsCompl (⨅ j, LinearMap.ker (f (Sum.inr j))) (⨅ i, LinearMap.ker (f (Sum.inl i))) ∧
      finrank ℝ (⨅ j, LinearMap.ker (f (Sum.inr j)) : Submodule ℝ W) + 1 = Fintype.card ι₁ ∧
      finrank ℝ (⨅ i, LinearMap.ker (f (Sum.inl i)) : Submodule ℝ W) + 1 = Fintype.card ι₂ := by
  rw [iInf_ker_eq_dualCoannihilator_span (fun j ↦ f (Sum.inr j)),
    iInf_ker_eq_dualCoannihilator_span (fun i ↦ f (Sum.inl i))]
  set U₁ := Submodule.span ℝ (Set.range fun i ↦ f (Sum.inl i))
  set U₂ := Submodule.span ℝ (Set.range fun j ↦ f (Sum.inr j))
  have hU : U₁ ⊔ U₂ = ⊤ := by
    have hr : Set.range f =
        (Set.range fun i ↦ f (Sum.inl i)) ∪ Set.range fun j ↦ f (Sum.inr j) := by
      ext; simp [Sum.exists]
    rw [← Submodule.span_union, ← hr, hspan]
  have hle : finrank ℝ W ≤ finrank ℝ U₁ + finrank ℝ U₂ := by
    have := Submodule.finrank_add_le_finrank_add_finrank U₁ U₂
    rwa [hU, finrank_top, Subspace.dual_finrank_eq] at this
  have e₁ := Subspace.finrank_add_finrank_dualCoannihilator_eq U₁
  have e₂ := Subspace.finrank_add_finrank_dualCoannihilator_eq U₂
  change finrank ℝ U₁ < _ at h₁
  change finrank ℝ U₂ < _ at h₂
  refine ⟨(Submodule.isCompl_iff_disjoint _ _ (by omega)).2 ?_, by omega, by omega⟩
  rw [disjoint_iff, ← Submodule.dualCoannihilator_sup_eq, sup_comm, hU,
    Submodule.dualCoannihilator_top]

end LinearAlgebra

namespace PolytopeSet

variable {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] {F : Set W}
  {α β : Type*} [Fintype α] [Fintype β] {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A point of the dependency body vanishing on the `inl` group is a dependency of the `inr`
group with coefficient sum `1`. -/
private theorem sum_inr_of_mem_depBody {f : α ⊕ β → V} {z : α ⊕ β → ℝ} (hz : z ∈ depBody f)
    (h : ∀ i, z (Sum.inl i) = 0) :
    ∑ j, z (Sum.inr j) • f (Sum.inr j) = 0 ∧ ∑ j, z (Sum.inr j) = 1 := by
  obtain ⟨-, h1, h2⟩ := hz
  rw [Fintype.sum_sum_type] at h1 h2
  simp only [h, zero_smul, Finset.sum_const_zero, zero_add] at h1 h2
  exact ⟨h1, h2⟩

/-- A point of the dependency body vanishing on the `inr` group is a dependency of the `inl`
group with coefficient sum `1`. -/
private theorem sum_inl_of_mem_depBody {f : α ⊕ β → V} {z : α ⊕ β → ℝ} (hz : z ∈ depBody f)
    (h : ∀ j, z (Sum.inr j) = 0) :
    ∑ i, z (Sum.inl i) • f (Sum.inl i) = 0 ∧ ∑ i, z (Sum.inl i) = 1 := by
  obtain ⟨-, h1, h2⟩ := hz
  rw [Fintype.sum_sum_type] at h1 h2
  simp only [h, zero_smul, Finset.sum_const_zero, add_zero] at h1 h2
  exact ⟨h1, h2⟩

/-- **Part (a).** In the setting (S), with the facets split into two groups
`inl` and `inr` and `|α| + |β| = finrank W + 2`, suppose that the dependency body contains a point
`z₁` vanishing on the `inl` group and a point `z₂` vanishing on the `inr` group. Then the common
kernel `X` of the `inr` normals and the common kernel `Y` of the `inl` normals are complementary
subspaces, with `dim X = |α| - 1` and `dim Y = |β| - 1`. -/
theorem isCompl_iInf_ker_of_mem_depBody (hF : PolytopeSet F)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F)
    (e : α ⊕ β ≃ {G : Face F // G.rank = finrank ℝ W})
    (hcard : Fintype.card α + Fintype.card β = finrank ℝ W + 2) {z₁ z₂ : α ⊕ β → ℝ}
    (hz₁ : z₁ ∈ depBody fun k ↦ facetNormal F ((e k : Face F) : Set W))
    (h₁ : ∀ i, z₁ (Sum.inl i) = 0)
    (hz₂ : z₂ ∈ depBody fun k ↦ facetNormal F ((e k : Face F) : Set W))
    (h₂ : ∀ j, z₂ (Sum.inr j) = 0) :
    IsCompl (⨅ j, LinearMap.ker (facetNormal F ((e (Sum.inr j) : Face F) : Set W)))
        (⨅ i, LinearMap.ker (facetNormal F ((e (Sum.inl i) : Face F) : Set W))) ∧
      finrank ℝ (⨅ j, LinearMap.ker (facetNormal F ((e (Sum.inr j) : Face F) : Set W)) :
          Submodule ℝ W) + 1 = Fintype.card α ∧
      finrank ℝ (⨅ i, LinearMap.ker (facetNormal F ((e (Sum.inl i) : Face F) : Set W)) :
          Submodule ℝ W) + 1 = Fintype.card β := by
  obtain ⟨hs₁, hc₁⟩ := sum_inr_of_mem_depBody hz₁ h₁
  obtain ⟨hs₂, hc₂⟩ := sum_inl_of_mem_depBody hz₂ h₂
  exact isCompl_iInf_ker_aux (fun k ↦ facetNormal F ((e k : Face F) : Set W))
    (span_range_facetNormal e hF h0) hcard
    (finrank_range_lt_card_of_sum_smul_eq_zero hs₂ (by rw [hc₂]; exact one_ne_zero))
    (finrank_range_lt_card_of_sum_smul_eq_zero hs₁ (by rw [hc₁]; exact one_ne_zero))

/-- **Part (b).** Under the hypotheses of (a), `F` is the Minkowski sum of its
sections `F ∩ X` and `F ∩ Y` by the common kernels `X` of the `inr` normals and `Y` of the `inl`
normals. -/
theorem eq_inter_add_inter_of_mem_depBody (hF : PolytopeSet F)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F)
    (e : α ⊕ β ≃ {G : Face F // G.rank = finrank ℝ W})
    (hcard : Fintype.card α + Fintype.card β = finrank ℝ W + 2) {z₁ z₂ : α ⊕ β → ℝ}
    (hz₁ : z₁ ∈ depBody fun k ↦ facetNormal F ((e k : Face F) : Set W))
    (h₁ : ∀ i, z₁ (Sum.inl i) = 0)
    (hz₂ : z₂ ∈ depBody fun k ↦ facetNormal F ((e k : Face F) : Set W))
    (h₂ : ∀ j, z₂ (Sum.inr j) = 0) :
    F = (F ∩ ((⨅ j, LinearMap.ker (facetNormal F ((e (Sum.inr j) : Face F) : Set W)) :
        Submodule ℝ W) : Set W)) +
      (F ∩ ((⨅ i, LinearMap.ker (facetNormal F ((e (Sum.inl i) : Face F) : Set W)) :
        Submodule ℝ W) : Set W)) := by
  obtain ⟨hc, -, -⟩ := isCompl_iInf_ker_of_mem_depBody hF h0 e hcard hz₁ h₁ hz₂ h₂
  ext x
  constructor
  · intro hx
    have hx' : x ∈ (⊤ : Submodule ℝ W) := Submodule.mem_top
    rw [← hc.sup_eq_top, Submodule.mem_sup] at hx'
    obtain ⟨a, ha, b, hb, rfl⟩ := hx'
    have ha' : ∀ j, facetNormal F ((e (Sum.inr j) : Face F) : Set W) a = 0 := fun j ↦
      LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 ha j)
    have hb' : ∀ i, facetNormal F ((e (Sum.inl i) : Face F) : Set W) b = 0 := fun i ↦
      LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hb i)
    rw [mem_iff_forall_facetNormal_le e hF h0] at hx
    refine ⟨a, ⟨(mem_iff_forall_facetNormal_le e hF h0).2 ?_, ha⟩, b,
      ⟨(mem_iff_forall_facetNormal_le e hF h0).2 ?_, hb⟩, rfl⟩
    · rintro (i | j)
      · simpa [hb' i] using hx (Sum.inl i)
      · simp [ha' j]
    · rintro (i | j)
      · simp [hb' i]
      · simpa [ha' j] using hx (Sum.inr j)
  · rintro ⟨a, ⟨haF, ha⟩, b, ⟨hbF, hb⟩, rfl⟩
    have ha' : ∀ j, facetNormal F ((e (Sum.inr j) : Face F) : Set W) a = 0 := fun j ↦
      LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 ha j)
    have hb' : ∀ i, facetNormal F ((e (Sum.inl i) : Face F) : Set W) b = 0 := fun i ↦
      LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hb i)
    rw [mem_iff_forall_facetNormal_le e hF h0] at haF hbF ⊢
    rintro (i | j)
    · simpa [hb' i] using haF (Sum.inl i)
    · simpa [ha' j] using hbF (Sum.inr j)

/-- **Part (c).** Under the hypotheses of (a), if `W ≠ 0` and the `inr` group
has two facets, the section `F ∩ Y` by the common kernel `Y` of the `inl` normals is a segment
`m +ᵥ [-v, v]` with `m, v ∈ Y` and `v ≠ 0`. -/
theorem exists_inter_eq_vadd_segment_of_mem_depBody (hF : PolytopeSet F)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F)
    (e : α ⊕ β ≃ {G : Face F // G.rank = finrank ℝ W})
    (hcard : Fintype.card α + Fintype.card β = finrank ℝ W + 2) {z₁ z₂ : α ⊕ β → ℝ}
    (hz₁ : z₁ ∈ depBody fun k ↦ facetNormal F ((e k : Face F) : Set W))
    (h₁ : ∀ i, z₁ (Sum.inl i) = 0)
    (hz₂ : z₂ ∈ depBody fun k ↦ facetNormal F ((e k : Face F) : Set W))
    (h₂ : ∀ j, z₂ (Sum.inr j) = 0) (hd : 1 ≤ finrank ℝ W) (hβ : Fintype.card β = 2) :
    ∃ m ∈ (⨅ i, LinearMap.ker (facetNormal F ((e (Sum.inl i) : Face F) : Set W)) :
        Submodule ℝ W),
      ∃ v ∈ (⨅ i, LinearMap.ker (facetNormal F ((e (Sum.inl i) : Face F) : Set W)) :
        Submodule ℝ W), v ≠ 0 ∧
        F ∩ ((⨅ i, LinearMap.ker (facetNormal F ((e (Sum.inl i) : Face F) : Set W)) :
          Submodule ℝ W) : Set W) = m +ᵥ segment ℝ (-v) v := by
  classical
  obtain ⟨hc, -, -⟩ := isCompl_iInf_ker_of_mem_depBody hF h0 e hcard hz₁ h₁ hz₂ h₂
  set X : Submodule ℝ W := ⨅ j, LinearMap.ker (facetNormal F ((e (Sum.inr j) : Face F) : Set W))
  set Y : Submodule ℝ W := ⨅ i, LinearMap.ker (facetNormal F ((e (Sum.inl i) : Face F) : Set W))
  -- The two facets `G₁ = e (inr j₁)` and `G₂ = e (inr j₂)` of the `inr` group.
  obtain ⟨j₁, j₂, hj, huniv⟩ := Finset.card_eq_two.1
    (by rwa [Finset.card_univ] : (Finset.univ : Finset β).card = 2)
  have hj' : ∀ j, j = j₁ ∨ j = j₂ := fun j ↦ by
    have := Finset.mem_univ j
    rw [huniv] at this
    simpa using this
  obtain ⟨hs, hsum⟩ := sum_inr_of_mem_depBody hz₁ h₁
  rw [huniv, Finset.sum_pair hj] at hs hsum
  set a := z₁ (Sum.inr j₁)
  set b := z₁ (Sum.inr j₂)
  set ν₁ := facetNormal F ((e (Sum.inr j₁) : Face F) : Set W)
  set ν₂ := facetNormal F ((e (Sum.inr j₂) : Face F) : Set W)
  have hpt : ∀ x, a * ν₁ x + b * ν₂ x = 0 := fun x ↦ by
    simpa using congrArg (fun φ : Module.Dual ℝ W ↦ φ x) hs
  -- Both coefficients are positive, since the facet normals are nonzero.
  have hne₁ : ν₁ ≠ 0 := facetNormal_ne_zero hF h0 hd (e _).property
  have hne₂ : ν₂ ≠ 0 := facetNormal_ne_zero hF h0 hd (e _).property
  have ha : 0 < a := by
    refine (hz₁.1 _).lt_of_ne fun h ↦ hne₂ (LinearMap.ext fun x ↦ ?_)
    have ha0 : a = 0 := h.symm
    have hb1 : b = 1 := by linarith
    have := hpt x
    rw [ha0, hb1] at this
    simpa using this
  have hb : 0 < b := by
    refine (hz₁.1 _).lt_of_ne fun h ↦ hne₁ (LinearMap.ext fun x ↦ ?_)
    have hb0 : b = 0 := h.symm
    have ha1 : a = 1 := by linarith
    have := hpt x
    rw [hb0, ha1] at this
    simpa using this
  -- A point `y₀ ∈ Y` with `ν₁ y₀ = 1`: `ν₁` vanishes on `X` and not on `X ⊔ Y = W`.
  obtain ⟨w, hw⟩ : ∃ w, ν₁ w ≠ 0 := by
    by_contra! h
    exact hne₁ (LinearMap.ext h)
  have hw' : w ∈ (⊤ : Submodule ℝ W) := Submodule.mem_top
  rw [← hc.sup_eq_top, Submodule.mem_sup] at hw'
  obtain ⟨x, hx, y, hy, rfl⟩ := hw'
  have hx1 : ν₁ x = 0 := LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hx j₁)
  have hy1 : ν₁ y ≠ 0 := by simpa [hx1] using hw
  set y₀ := (ν₁ y)⁻¹ • y
  have hy₀Y : y₀ ∈ Y := Y.smul_mem _ hy
  have hy₀ : ν₁ y₀ = 1 := by simp [y₀, hy1]
  -- Every `y ∈ Y` is `ν₁ y • y₀`: all facet normals vanish on `y - ν₁ y • y₀`.
  have key : ∀ y ∈ Y, y = ν₁ y • y₀ := by
    intro y hy
    have hu1 : ν₁ (y - ν₁ y • y₀) = 0 := by simp [hy₀]
    have hu2 : ν₂ (y - ν₁ y • y₀) = 0 := by
      have := hpt (y - ν₁ y • y₀)
      rw [hu1, mul_zero, zero_add] at this
      exact (mul_eq_zero.1 this).resolve_left hb.ne'
    have huX : y - ν₁ y • y₀ ∈ X := by
      rw [Submodule.mem_iInf]
      intro j
      rw [LinearMap.mem_ker]
      rcases hj' j with rfl | rfl
      exacts [hu1, hu2]
    exact sub_eq_zero.1 (Submodule.disjoint_def.1 hc.disjoint _ huX
      (sub_mem hy (Y.smul_mem _ hy₀Y)))
  set c := ν₂ y₀
  have hc0 : c < 0 := by
    have := hpt y₀
    rw [hy₀] at this
    nlinarith
  have hc1 : c⁻¹ ≤ 1 := by linarith [inv_lt_zero.2 hc0]
  -- On `Y`, only the inequalities of `G₁` and `G₂` matter.
  have hmem : ∀ y ∈ Y, y ∈ F ↔ ν₁ y ≤ 1 ∧ ν₂ y ≤ 1 := by
    intro y hy
    rw [mem_iff_forall_facetNormal_le e hF h0]
    refine ⟨fun h ↦ ⟨h (Sum.inr j₁), h (Sum.inr j₂)⟩, fun ⟨h1, h2⟩ k ↦ ?_⟩
    rcases k with i | j
    · rw [LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hy i)]
      exact zero_le_one
    · rcases hj' j with rfl | rfl
      exacts [h1, h2]
  have hIcc : F ∩ (Y : Set W) = (fun t : ℝ ↦ t • y₀) '' Icc c⁻¹ 1 := by
    ext y
    constructor
    · rintro ⟨hyF, hy⟩
      obtain ⟨h1, h2⟩ := (hmem y hy).1 hyF
      refine ⟨ν₁ y, ⟨?_, h1⟩, (key y hy).symm⟩
      have h2' : ν₂ y = ν₁ y * c := by
        conv_lhs => rw [key y hy]
        simp [c]
      rw [inv_eq_one_div, div_le_iff_of_neg hc0, ← h2']
      exact h2
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      have htY : t • y₀ ∈ Y := Y.smul_mem _ hy₀Y
      refine ⟨(hmem _ htY).2 ⟨?_, ?_⟩, htY⟩
      · simpa [hy₀] using ht2
      · rw [map_smul, smul_eq_mul]
        rwa [inv_eq_one_div, div_le_iff_of_neg hc0] at ht1
  have hy₀0 : y₀ ≠ 0 := fun h ↦ by simp [h] at hy₀
  refine ⟨((1 + c⁻¹) / 2) • y₀, Y.smul_mem _ hy₀Y, ((1 - c⁻¹) / 2) • y₀, Y.smul_mem _ hy₀Y,
    smul_ne_zero (by linarith [inv_lt_zero.2 hc0]) hy₀0, ?_⟩
  have e1 : ((1 + c⁻¹) / 2) • y₀ + -(((1 - c⁻¹) / 2) • y₀) = c⁻¹ • y₀ := by module
  have e2 : ((1 + c⁻¹) / 2) • y₀ + ((1 - c⁻¹) / 2) • y₀ = (1 : ℝ) • y₀ := by module
  rw [hIcc, vadd_segment, vadd_eq_add, vadd_eq_add, e1, e2, ← segment_eq_Icc hc1]
  exact image_segment ℝ (LinearMap.toSpanSingleton ℝ W y₀).toAffineMap c⁻¹ 1

end PolytopeSet

end KalaiD5
