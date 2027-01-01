/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.Algebra.Order.Group.Indicator
public import LeanPool.KalaiD5.Geometry.AffineTransport
public import LeanPool.KalaiD5.Geometry.PolarPolytope

/-!
# The dependency body

For a finite family `ν : ι → V` in a real vector space:
* `depBody ν` is the dependency body `K = {z ≥ 0 | ∑ z i • ν i = 0, ∑ z i = 1}`;
* `depMap ν` is the augmented normal map `μ ↦ (∑ μ i • ν i, ∑ μ i)` and `depDir ν` its kernel, the
  direction space `K₀`;
* `depCoord ν i` is the coordinate normal `γ_i ∈ K₀*`, the `i`-th coordinate restricted to `K₀`.

`facetNormal F G` is a functional `φ` with `φ ≤ 1` on `F` and `G = {y ∈ F | φ y = 1}`, chosen when
one exists (`facetNormal_spec`), and `0` otherwise.

Given a strictly positive point `p ∈ K`, differences of points of `K` lie in `K₀`
(`sub_mem_depDir`), every direction of `K₀` can be followed from `p` inside `K`
(`exists_add_smul_mem_depBody`), so `vectorSpan ℝ K = K₀` (`vectorSpan_depBody`), and `K` is a
polytope (`polytopeSet_depBody`): its translate by `-p` is cut out in `K₀` by the functionals
`β_i = -γ_i / p_i ≤ 1`, which is a polytope by `polytopeSet_setOf_le_one` applied in `K₀*`
through `Module.evalEquiv`. Nothing here uses the setting (S); the facts that need it are separate
results.

Faces: for a realized exact zero set `Z`, the
set `K_Z = {z ∈ K | z i = 0 for i ∈ Z}` is a face (`isFaceOf_depBody_zeroFace`), every nonempty
face `L` has a point whose exact zero set is `z(L) = {i | z i = 0 on L}`
(`exists_mem_zeroSet_eq_of_face`), and `L ↦ z(L)` is an inclusion-reversing bijection onto the
realized exact zero sets with inverse `Z ↦ K_Z` (`depBodyFaceEquiv`,
`depBodyFaceEquiv_subset_iff`). The order statement `depBodyFaceEquiv_le_iff` is stated with set
inclusion.
-/

@[expose] public section

open Module Set

namespace KalaiD5

section Defs

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [Fintype ι]

/-- Part (b): the dependency body of a finite family `ν`, the set of nonnegative
`z` with `∑ i, z i • ν i = 0` and coordinate sum `1`. -/
def depBody (ν : ι → V) : Set (ι → ℝ) :=
  {z | (∀ i, 0 ≤ z i) ∧ ∑ i, z i • ν i = 0 ∧ ∑ i, z i = 1}

/-- Part (e): the augmented normal map `μ ↦ (∑ i, μ i • ν i, ∑ i, μ i)`. -/
def depMap (ν : ι → V) : (ι → ℝ) →ₗ[ℝ] V × ℝ where
  toFun μ := (∑ i, μ i • ν i, ∑ i, μ i)
  map_add' μ μ' := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Prod.mk_add_mk]
  map_smul' c μ := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, ← Finset.mul_sum,
      RingHom.id_apply, Prod.smul_mk]

/-- Part (e): the direction space `K₀`, the kernel of the augmented normal map. -/
def depDir (ν : ι → V) : Submodule ℝ (ι → ℝ) :=
  LinearMap.ker (depMap ν)

/-- Part (e): the coordinate normal `γ_i`, the `i`-th coordinate functional
restricted to the direction space. -/
def depCoord (ν : ι → V) (i : ι) : Module.Dual ℝ (depDir ν) :=
  (LinearMap.proj i).comp (depDir ν).subtype

@[simp]
theorem depMap_apply (ν : ι → V) (μ : ι → ℝ) : depMap ν μ = (∑ i, μ i • ν i, ∑ i, μ i) :=
  rfl

theorem mem_depDir_iff {ν : ι → V} {μ : ι → ℝ} :
    μ ∈ depDir ν ↔ ∑ i, μ i • ν i = 0 ∧ ∑ i, μ i = 0 := by
  simp [depDir, Prod.ext_iff]

@[simp]
theorem depCoord_apply (ν : ι → V) (i : ι) (μ : depDir ν) : depCoord ν i μ = (μ : ι → ℝ) i :=
  rfl

end Defs

section FacetNormal

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

open Classical in
/-- Part (a): the facet normal of `G` in `F`, some functional `φ` with `φ ≤ 1` on
`F` and `G = {y ∈ F | φ y = 1}` if one exists, and `0` otherwise. Its existence and uniqueness for
facets of a polytope with core point `0` are the dependency facet normals lemma (a). -/
noncomputable def facetNormal (F G : Set W) : Module.Dual ℝ W :=
  if h : ∃ φ : Module.Dual ℝ W, (∀ y ∈ F, φ y ≤ 1) ∧ G = {y ∈ F | φ y = 1} then h.choose else 0

/-- If some functional is `≤ 1` on `F` and exposes `G` at level `1`, so does `facetNormal F G`. -/
theorem facetNormal_spec {F G : Set W}
    (h : ∃ φ : Module.Dual ℝ W, (∀ y ∈ F, φ y ≤ 1) ∧ G = {y ∈ F | φ y = 1}) :
    (∀ y ∈ F, facetNormal F G y ≤ 1) ∧ G = {y ∈ F | facetNormal F G y = 1} := by
  simp only [facetNormal, h, ↓reduceDIte]
  exact h.choose_spec

end FacetNormal

section Basic

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [Fintype ι] {ν : ι → V}
  {z z' p μ : ι → ℝ}

/-- Part (d): differences of points of the dependency body lie in the
direction space. -/
theorem sub_mem_depDir (hz : z ∈ depBody ν) (hz' : z' ∈ depBody ν) : z - z' ∈ depDir ν := by
  rw [mem_depDir_iff]
  simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, hz.2.1, hz'.2.1, hz.2.2, hz'.2.2,
    sub_self, and_self]

/-- Part (d): from a strictly positive point of the dependency body, every
direction of the direction space can be followed for a positive time inside the body. -/
theorem exists_add_smul_mem_depBody (hp : p ∈ depBody ν) (hpos : ∀ i, 0 < p i)
    (hμ : μ ∈ depDir ν) : ∃ ε > (0 : ℝ), p + ε • μ ∈ depBody ν := by
  rw [mem_depDir_iff] at hμ
  -- `ε = (1 + M)⁻¹` with `M = ∑ i, |μ i| / p i`, so that `ε * |μ i| ≤ p i` for every `i`.
  set M : ℝ := ∑ i, |μ i| / p i
  have hterm : ∀ i, 0 ≤ |μ i| / p i := fun i ↦ div_nonneg (abs_nonneg _) (hpos i).le
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun j _ ↦ hterm j
  have hε : 0 < (1 + M)⁻¹ := inv_pos.2 (by linarith)
  refine ⟨(1 + M)⁻¹, hε, fun i ↦ ?_, ?_, ?_⟩
  · have hpi := hpos i
    have hMi : |μ i| / p i ≤ M :=
      Finset.single_le_sum (fun j _ ↦ hterm j) (Finset.mem_univ i)
    rw [div_le_iff₀ hpi] at hMi
    have h1 : (1 + M)⁻¹ * |μ i| ≤ p i := by
      rw [inv_mul_le_iff₀ (by linarith)]
      nlinarith
    have h2 : (1 + M)⁻¹ * -|μ i| ≤ (1 + M)⁻¹ * μ i :=
      mul_le_mul_of_nonneg_left (neg_abs_le _) hε.le
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
      Finset.sum_add_distrib, ← Finset.smul_sum, hp.2.1, hμ.1, smul_zero, add_zero]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hp.2.2, hμ.2, mul_zero, add_zero]

/-- Part (d): if the dependency body has a strictly positive point, the
direction space of its affine hull is `depDir ν`. -/
theorem vectorSpan_depBody (hp : p ∈ depBody ν) (hpos : ∀ i, 0 < p i) :
    vectorSpan ℝ (depBody ν) = depDir ν := by
  refine le_antisymm (Submodule.span_le.2 ?_) fun μ hμ ↦ ?_
  · rintro _ ⟨z, hz, z', hz', rfl⟩
    exact sub_mem_depDir hz hz'
  · obtain ⟨ε, hε, hmem⟩ := exists_add_smul_mem_depBody hp hpos hμ
    have h := Submodule.smul_mem _ ε⁻¹ (vsub_mem_vectorSpan ℝ hmem hp)
    rwa [vsub_eq_sub, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hε.ne', one_smul] at h

/-- Part (e): if the dependency body has a strictly positive point `p`, it
is a polytope. Its translate by `-p` is the set of `t ∈ K₀` with `β_i t ≤ 1` for all `i`, where
`β_i = -γ_i / p_i`; through `Module.evalEquiv` this is `{Ψ ∈ K₀** | Ψ β_i ≤ 1}`, a polytope by
`polytopeSet_setOf_le_one`, since a nonzero `t ∈ K₀` has a negative coordinate. -/
theorem polytopeSet_depBody (hp : p ∈ depBody ν) (hpos : ∀ i, 0 < p i) :
    PolytopeSet (depBody ν) := by
  set K₀ := depDir ν
  set β : ι → Module.Dual ℝ K₀ := fun i ↦ -(p i)⁻¹ • depCoord ν i
  have hβ : ∀ i (t : K₀), β i t = -((t : ι → ℝ) i / p i) := fun i t ↦ by
    change -(p i)⁻¹ * depCoord ν i t = _
    rw [depCoord_apply]
    ring
  set ev : K₀ ≃ₗ[ℝ] Module.Dual ℝ (Module.Dual ℝ K₀) := Module.evalEquiv ℝ K₀
  have hQ : PolytopeSet {Ψ : Module.Dual ℝ (Module.Dual ℝ K₀) | ∀ v ∈ range β, Ψ v ≤ 1} := by
    refine polytopeSet_setOf_le_one (finite_range β) fun Ψ hΨ ↦ ?_
    set t := ev.symm Ψ
    have hΨt : ∀ v, Ψ v = v t := fun v ↦ by
      rw [show Ψ = ev t from (ev.apply_symm_apply Ψ).symm]
      rfl
    have ht : (t : ι → ℝ) ≠ 0 := by
      intro h
      apply hΨ
      rw [show Ψ = ev t from (ev.apply_symm_apply Ψ).symm, show t = 0 from Subtype.ext h,
        map_zero]
    -- A nonzero `t` with coordinate sum `0` has a negative coordinate.
    obtain ⟨i, hi⟩ : ∃ i, (t : ι → ℝ) i < 0 := by
      by_contra! h
      have hsum := (mem_depDir_iff.1 t.property).2
      exact ht (funext fun i ↦ le_antisymm
        ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ h j).1 hsum i (Finset.mem_univ i) ▸ le_rfl)
        (h i))
    refine ⟨β i, mem_range_self i, ?_⟩
    rw [hΨt, hβ, neg_pos]
    exact div_neg_of_neg_of_pos hi (hpos i)
  -- The affine map `Ψ ↦ p + ev⁻¹ Ψ` carries the polytope above onto the dependency body.
  set f : Module.Dual ℝ (Module.Dual ℝ K₀) →ᵃ[ℝ] (ι → ℝ) :=
    (K₀.subtype ∘ₗ ev.symm.toLinearMap).toAffineMap + AffineMap.const ℝ _ p
  have hf : ∀ Ψ, f Ψ = (ev.symm Ψ : ι → ℝ) + p := fun Ψ ↦ rfl
  convert hQ.image f
  ext z
  simp only [mem_image, mem_ofPred_eq, forall_mem_range, hf]
  constructor
  · intro hz
    refine ⟨ev ⟨z - p, sub_mem_depDir hz hp⟩, fun i ↦ ?_, by simp⟩
    change β i ⟨z - p, _⟩ ≤ 1
    rw [hβ]
    have := hz.1 i
    have hpi := hpos i
    simp only [Pi.sub_apply, sub_div, div_self hpi.ne']
    have : 0 ≤ z i / p i := div_nonneg this hpi.le
    linarith
  · rintro ⟨Ψ, hΨ, rfl⟩
    set t := ev.symm Ψ
    have ht : ∀ i, 0 ≤ (t : ι → ℝ) i + p i := fun i ↦ by
      have h := hΨ i
      rw [show Ψ = ev t from (ev.apply_symm_apply Ψ).symm] at h
      change β i t ≤ 1 at h
      rw [hβ, neg_le, le_div_iff₀ (hpos i)] at h
      linarith
    have htK := mem_depDir_iff.1 t.property
    refine ⟨fun i ↦ by simpa using ht i, ?_, ?_⟩
    · simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, htK.1, hp.2.1, add_zero]
    · simp only [Pi.add_apply, Finset.sum_add_distrib, htK.2, hp.2.2, zero_add]

end Basic

section Faces

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [Fintype ι] (ν : ι → V)

/-- The dependency body is convex. -/
private theorem convex_depBody : Convex ℝ (depBody ν) := by
  rintro z ⟨hz0, hzν, hz1⟩ z' ⟨hz0', hzν', hz1'⟩ a b ha hb hab
  refine ⟨fun i ↦ ?_, ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hz0 i)) (mul_nonneg hb (hz0' i))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
      Finset.sum_add_distrib, ← Finset.smul_sum, hzν, hzν', smul_zero, add_zero]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hz1, hz1', mul_one, hab]

/-- The coordinates of a point of the dependency body are at most `1`. -/
private theorem le_one_of_mem_depBody {z : ι → ℝ} (hz : z ∈ depBody ν) (i : ι) : z i ≤ 1 :=
  hz.2.2 ▸ Finset.single_le_sum (fun j _ ↦ hz.1 j) (Finset.mem_univ i)

/-- Part (a): for a realized exact zero set `Z`, the set
`K_Z = {z ∈ K | z i = 0 for i ∈ Z}` is a face of the dependency body `K`. It is the support set of
`f = -∑_{i ∈ Z} z i`, which is `≤ 0` on `K` and vanishes at a point of `K` with exact zero set
`Z`. -/
theorem isFaceOf_depBody_zeroFace (Z : Set ι) (hZ : ∃ z ∈ depBody ν, {i | z i = 0} = Z) :
    IsFaceOf {z ∈ depBody ν | ∀ i ∈ Z, z i = 0} (depBody ν) := by
  classical
  obtain ⟨z₀, hz₀, hz₀Z⟩ := hZ
  set f : Module.Dual ℝ (ι → ℝ) := -∑ i, Z.indicator (1 : ι → ℝ) i • LinearMap.proj i with hf
  have hfz : ∀ z : ι → ℝ, f z = -∑ i, Z.indicator 1 i * z i := fun z ↦ by simp [hf]
  have hterm : ∀ z ∈ depBody ν, ∀ i, 0 ≤ Z.indicator 1 i * z i := fun z hz i ↦
    mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) i) (hz.1 i)
  have hzero : ∀ z ∈ depBody ν, (f z = 0 ↔ ∀ i ∈ Z, z i = 0) := fun z hz ↦ by
    rw [hfz, neg_eq_zero, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hterm z hz i]
    refine ⟨fun h i hi ↦ by simpa [hi] using h i (Finset.mem_univ i), fun h i _ ↦ ?_⟩
    by_cases hi : i ∈ Z <;> simp [hi, h]
  have hle : ∀ z ∈ depBody ν, f z ≤ 0 := fun z hz ↦ by
    rw [hfz, neg_nonpos]
    exact Finset.sum_nonneg fun i _ ↦ hterm z hz i
  have hf₀ : f z₀ = 0 := (hzero z₀ hz₀).2 fun i hi ↦ (Set.ext_iff.1 hz₀Z i).2 hi
  convert isFaceOf_argmax (convex_depBody ν) f using 1
  ext z
  constructor
  · rintro ⟨hz, hzZ⟩
    exact ⟨hz, fun y hy ↦ ((hzero z hz).2 hzZ).symm ▸ hle y hy⟩
  · rintro ⟨hz, hmax⟩
    exact ⟨hz, (hzero z hz).1 (le_antisymm (hle z hz) (hf₀ ▸ hmax z₀ hz₀))⟩

/-- Part (a): a nonempty face `L` of the dependency body contains a point
whose exact zero set is `z(L)`, the set of coordinates vanishing on all of `L`. The point is the
average of a point of `L` and, for each `i`, a point of `L` that is nonzero at `i` if there is
one. -/
theorem exists_mem_zeroSet_eq_of_face (L : Face (depBody ν)) (hL : (L : Set (ι → ℝ)).Nonempty) :
    ∃ z ∈ (L : Set (ι → ℝ)), {i | z i = 0} = {i | ∀ z' ∈ (L : Set (ι → ℝ)), z' i = 0} := by
  classical
  obtain ⟨z₀, hz₀⟩ := hL
  have hLK : (L : Set (ι → ℝ)) ⊆ depBody ν := L.isFaceOf.isExtreme.subset
  -- for each `i`, a point of `L` that is nonzero at `i` if there is one, and `z₀` otherwise
  let p : Option ι → ι → ℝ := fun o ↦ o.elim z₀ fun i ↦
    if h : ∃ z ∈ (L : Set (ι → ℝ)), z i ≠ 0 then h.choose else z₀
  have hpL : ∀ o, p o ∈ (L : Set (ι → ℝ)) := by
    rintro (_ | i)
    · exact hz₀
    · simp only [p, Option.elim]
      split_ifs with h
      · exact h.choose_spec.1
      · exact hz₀
  set n : ℝ := (Fintype.card (Option ι) : ℝ)
  have hn : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  refine ⟨∑ o, n⁻¹ • p o, L.isFaceOf.convex.sum_mem (fun _ _ ↦ inv_nonneg.2 hn.le) ?_
    fun o _ ↦ hpL o, ?_⟩
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hn.ne']
  · ext i
    simp only [mem_ofPred_eq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
      mul_eq_zero, inv_eq_zero, hn.ne', false_or]
    rw [Finset.sum_eq_zero_iff_of_nonneg fun o _ ↦ (hLK (hpL o)).1 i]
    refine ⟨fun h z hz ↦ ?_, fun h o _ ↦ h _ (hpL o)⟩
    by_contra hzi
    have hex : ∃ z ∈ (L : Set (ι → ℝ)), z i ≠ 0 := ⟨z, hz, hzi⟩
    have := h (some i) (Finset.mem_univ _)
    simp only [p, Option.elim, hex, ↓reduceDIte] at this
    exact hex.choose_spec.2 this

/-- Part (b): a nonempty face `L` of the dependency body is `K_{z(L)}`.
With `z ∈ L` of exact zero set `z(L)` and `μ ∈ K_{z(L)}`, the point `z' = (1 + ε) z - ε μ` lies in
`K` for small `ε > 0` (using `μ i ≤ 1`), and `z` lies in the open segment from `z'` to `μ`. -/
theorem coe_eq_setOf_forall_zero (L : Face (depBody ν))
    (hL : (L : Set (ι → ℝ)).Nonempty) :
    (L : Set (ι → ℝ)) =
      {z ∈ depBody ν | ∀ i ∈ {i | ∀ z' ∈ (L : Set (ι → ℝ)), z' i = 0}, z i = 0} := by
  have hLK : (L : Set (ι → ℝ)) ⊆ depBody ν := L.isFaceOf.isExtreme.subset
  obtain ⟨z, hzL, hzZ⟩ := exists_mem_zeroSet_eq_of_face ν L hL
  refine Subset.antisymm (fun y hy ↦ ⟨hLK hy, fun i hi ↦ hi y hy⟩) ?_
  rintro μ ⟨hμ, hμZ⟩
  have hz := hLK hzL
  -- `ε = (1 + ∑ i, (z i)⁻¹)⁻¹` is at most every nonzero coordinate of `z`
  set ε : ℝ := (1 + ∑ i, (z i)⁻¹)⁻¹
  have hM : 0 ≤ ∑ i, (z i)⁻¹ := Finset.sum_nonneg fun i _ ↦ inv_nonneg.2 (hz.1 i)
  have hε : 0 < ε := inv_pos.2 (by linarith)
  have hεz : ∀ i, z i ≠ 0 → ε ≤ z i := fun i hi ↦ by
    have hpos : 0 < z i := (hz.1 i).lt_of_ne' hi
    have hle : (z i)⁻¹ ≤ 1 + ∑ j, (z j)⁻¹ := by
      have := Finset.single_le_sum (f := fun j ↦ (z j)⁻¹) (fun j _ ↦ inv_nonneg.2 (hz.1 j))
        (Finset.mem_univ i)
      linarith
    calc ε ≤ ((z i)⁻¹)⁻¹ := inv_anti₀ (inv_pos.2 hpos) hle
      _ = z i := inv_inv _
  -- `z' = (1 + ε) z - ε μ` lies in the dependency body
  set z' : ι → ℝ := (1 + ε) • z - ε • μ with hz'def
  have hz' : z' ∈ depBody ν := by
    refine ⟨fun i ↦ ?_, ?_, ?_⟩
    · simp only [hz'def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hi : z i = 0
      · have : μ i = 0 := hμZ i ((Set.ext_iff.1 hzZ i).1 hi)
        simp [hi, this]
      · have h1 := hεz i hi
        have h2 := le_one_of_mem_depBody ν hμ i
        nlinarith [hz.1 i, hμ.1 i]
    · simp only [hz'def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_smul, mul_smul,
        Finset.sum_sub_distrib, ← Finset.smul_sum, hz.2.1, hμ.2.1, smul_zero, sub_zero]
    · simp only [hz'def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hz.2.2, hμ.2.2]
      ring
  -- `z` lies in the open segment from `z'` to `μ`
  have hseg : z ∈ openSegment ℝ z' μ := by
    have h1ε : (1 + ε) ≠ 0 := by positivity
    refine ⟨(1 + ε)⁻¹, ε / (1 + ε), inv_pos.2 (by linarith), div_pos hε (by linarith), ?_, ?_⟩
    · field_simp
    · ext i
      simp only [hz'def, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
  exact L.isFaceOf.isExtreme.right_mem_of_mem_openSegment hz' hμ hzL hseg

/-- Part (b): `L ↦ z(L)` is a bijection from the nonempty faces of the
dependency body `K` onto the realized exact zero sets, with inverse `Z ↦ K_Z`. Here
`z(L) = {i | z i = 0 for all z ∈ L}` (`coe_depBodyFaceEquiv`) and
`K_Z = {z ∈ K | z i = 0 for i ∈ Z}` (`coe_depBodyFaceEquiv_symm`). -/
noncomputable def depBodyFaceEquiv :
    {L : Face (depBody ν) // (L : Set (ι → ℝ)).Nonempty} ≃
      {Z : Set ι // ∃ z ∈ depBody ν, {i | z i = 0} = Z} where
  toFun L := ⟨{i | ∀ z ∈ (L.val : Set (ι → ℝ)), z i = 0}, by
    obtain ⟨z, hz, hzZ⟩ := exists_mem_zeroSet_eq_of_face ν L.val L.property
    exact ⟨z, L.val.isFaceOf.isExtreme.subset hz, hzZ⟩⟩
  invFun Z := ⟨⟨_, isFaceOf_depBody_zeroFace ν Z.val Z.property⟩, by
    obtain ⟨z, hz, hzZ⟩ := Z.property
    exact ⟨z, hz, fun i hi ↦ (Set.ext_iff.1 hzZ i).2 hi⟩⟩
  left_inv L := Subtype.ext (SetLike.coe_injective
      (coe_eq_setOf_forall_zero ν L.val L.property).symm)
  right_inv := by
    rintro ⟨_, z, hz, rfl⟩
    refine Subtype.ext (Set.ext fun i ↦ ⟨fun h ↦ h z ⟨hz, fun j hj ↦ hj⟩, fun hi y hy ↦ hy.2 i hi⟩)

/-- Part (b): the exact zero set `z(L)` attached to a nonempty face `L`. -/
theorem coe_depBodyFaceEquiv (L : {L : Face (depBody ν) // (L : Set (ι → ℝ)).Nonempty}) :
    (depBodyFaceEquiv ν L : Set ι) =
      {i | ∀ z ∈ ((L : Face (depBody ν)) : Set (ι → ℝ)), z i = 0} :=
  rfl

/-- Part (b): the face `K_Z` attached to a realized exact zero set `Z`. -/
theorem coe_depBodyFaceEquiv_symm (Z : {Z : Set ι // ∃ z ∈ depBody ν, {i | z i = 0} = Z}) :
    (((depBodyFaceEquiv ν).symm Z : Face (depBody ν)) : Set (ι → ℝ)) =
      {z ∈ depBody ν | ∀ i ∈ (Z : Set ι), z i = 0} :=
  rfl

/-- Part (b): `L ↦ z(L)` reverses inclusion, `L ⊆ L'` iff
`z(L') ⊆ z(L)`. It is stated with set inclusion. -/
theorem depBodyFaceEquiv_subset_iff (L L' : {L : Face (depBody ν) // (L : Set (ι → ℝ)).Nonempty}) :
    ((L : Face (depBody ν)) : Set (ι → ℝ)) ⊆ ((L' : Face (depBody ν)) : Set (ι → ℝ)) ↔
      (depBodyFaceEquiv ν L' : Set ι) ⊆ (depBodyFaceEquiv ν L : Set ι) := by
  rw [coe_depBodyFaceEquiv, coe_depBodyFaceEquiv]
  refine ⟨fun h i hi z hz ↦ hi z (h hz), fun h z hz ↦ ?_⟩
  rw [coe_eq_setOf_forall_zero ν L'.val L'.property]
  rw [coe_eq_setOf_forall_zero ν L.val L.property] at hz
  exact ⟨hz.1, fun i hi ↦ hz.2 i (h hi)⟩

end Faces

end KalaiD5
