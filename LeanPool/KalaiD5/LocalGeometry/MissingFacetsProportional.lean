/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.FacetNormals
public import LeanPool.KalaiD5.LocalGeometry.MissingFacets
public import LeanPool.KalaiD5.LocalGeometry.MissingFacetsSpan

/-!
# Two labels on one facet of the dependency body

Setting (S): `F` is a polytope with core point `0` in a finite-dimensional real vector space `W`,
`e : ι ≃ {G : Face F // G.rank = finrank ℝ W}` indexes its facets by a finite type, and
`ν i = facetNormal F (e i)`. A facet `L` of the dependency body `K = depBody ν` is a face with
`L.rank = finrank ℝ (vectorSpan ℝ K)`. With `q ≥ d + 2` (`hq`):

* `depCoord_eq_smul_of_facet` (part (a)): if two labels `i`, `j` vanish on a facet `L` of `K`, then
  `γ_j = (p j / p i) • γ_i` for every strictly positive `p ∈ K`.
* `mem_or_mem_of_facet` (part (b)): if moreover `i ≠ j`, every vertex of `F` lies in `G i ∪ G j`.
* `exists_zeroSet_eq_singleton_of_facet`: if every `γ_i` is nonzero
  and `γ` satisfies the matching hypotheses `hm`, `hu` of `eq_of_eq_smul_of_pos`, the zero set
  `z(L)` of each facet is a singleton.

Proofs. (a) Both `γ_i` and `γ_j` vanish on the direction space `U` of `L`, a subspace of `K₀` of
codimension one, and `γ_i ≠ 0`; so `ker γ_i = U ≤ ker γ_j`, and the factor is read off at a point
`z - p` with `z ∈ L`, where `γ_i = -p i` and `γ_j = -p j`. (b): the
dependency `μ = (p j / p i) e_i - e_j` of the `γ`'s is `c + ν_k h` by
`sum_smul_depCoord_eq_zero_iff`;
if a vertex `v` missed `G i` and `G j`, then `h + c v` lies in the direction space `ker ν_k` of
every
facet through `v`, so it is `0` (`PolytopeSet.eq_zero_of_forall_facet`), and the values `μ_i > 0`,
`μ_j < 0` would both have the sign of `c`. (c) is `eq_of_eq_smul_of_pos` applied to (a).

Remarks. (1) Part (a) is proved directly from `L = K_{i}` and the
codimension of `L`, with no passage to `K' = K - p` and no appeal to the uniqueness of the facet
normal of `L - p`: the two outputs are the same proportionality, and the translation lemmas of
`MissingFacetsSpan.lean` are private there. (2) `hq` is used in (a) (hence in (b) and (c)) only
to make `L` nonempty and `γ_i` nonzero, through `depCoord_ne_zero_of_facet` and
`finrank_depDir_add`.
-/

@[expose] public section

open Module Set

namespace KalaiD5

section Generic

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- A set on which the coordinate `k` vanishes has its direction space inside `ker (proj k)`. -/
private theorem vectorSpan_le_ker_proj {S : Set (ι → ℝ)} {k : ι} (h : ∀ z ∈ S, z k = 0) :
    vectorSpan ℝ S ≤ LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) k) := by
  rw [vectorSpan_def, Submodule.span_le]
  rintro _ ⟨a, ha, b, hb, rfl⟩
  simp [h a ha, h b hb]

/-- Generic form of `depCoord_eq_smul_of_facet`, for a nonempty facet `L` of `K` and a nonzero
`γ_i`: `L` is codimension one in `K`, so `ker γ_i` is the direction space of `L`, which lies in
`ker γ_j`. -/
private theorem depCoord_eq_smul_of_pos {V : Type*} [AddCommGroup V] [Module ℝ V] {ν : ι → V}
    {p : ι → ℝ} (hp : p ∈ depBody ν) (hpos : ∀ i, 0 < p i) (L : Face (depBody ν))
    (hL : L.rank = finrank ℝ (vectorSpan ℝ (depBody ν))) (hne : (L : Set (ι → ℝ)).Nonempty)
    {i j : ι} (hi : ∀ z ∈ (L : Set (ι → ℝ)), z i = 0) (hj : ∀ z ∈ (L : Set (ι → ℝ)), z j = 0)
    (hγ : depCoord ν i ≠ 0) : depCoord ν j = (p j / p i) • depCoord ν i := by
  obtain ⟨z0, hz0⟩ := hne
  have hz0K : z0 ∈ depBody ν := L.isFaceOf.isExtreme.subset hz0
  have hrk := Face.rank_eq_finrank_vectorSpan_add_one L ⟨z0, hz0⟩
  rw [hL, vectorSpan_depBody hp hpos] at hrk
  set U := vectorSpan ℝ (L : Set (ι → ℝ))
  have hUK : U ≤ depDir ν := by
    change vectorSpan ℝ (L : Set (ι → ℝ)) ≤ _
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact sub_mem_depDir (L.isFaceOf.isExtreme.subset ha) (L.isFaceOf.isExtreme.subset hb)
  set N := (LinearMap.ker (depCoord ν i)).map (depDir ν).subtype
  have hUN : U ≤ N := fun t ht ↦ by
    refine ⟨⟨t, hUK ht⟩, ?_, rfl⟩
    have := vectorSpan_le_ker_proj hi ht
    simpa [depCoord_apply] using this
  have hfN : finrank ℝ N + 1 = finrank ℝ (depDir ν) := by
    rw [Submodule.finrank_map_subtype_eq]
    exact Module.Dual.finrank_ker_add_one_of_ne_zero hγ
  have hUeq : U = N := Submodule.eq_of_le_of_finrank_le hUN (by omega)
  -- `ker γ_i ≤ ker γ_j`
  have hker : ∀ t : depDir ν, depCoord ν i t = 0 → depCoord ν j t = 0 := fun t ht ↦ by
    have hmem : (t : ι → ℝ) ∈ U := by
      rw [hUeq]
      exact ⟨t, LinearMap.mem_ker.2 ht, rfl⟩
    have := vectorSpan_le_ker_proj hj hmem
    simpa [depCoord_apply] using this
  -- read off the factor at `t0 = z0 - p`
  set t0 : depDir ν := ⟨z0 - p, sub_mem_depDir hz0K hp⟩
  have h0i : depCoord ν i t0 = -p i := by simp [t0, depCoord_apply, hi z0 hz0]
  have h0j : depCoord ν j t0 = -p j := by simp [t0, depCoord_apply, hj z0 hz0]
  have hpi := (hpos i).ne'
  refine LinearMap.ext fun t ↦ ?_
  have hs : depCoord ν i (t - (depCoord ν i t / depCoord ν i t0) • t0) = 0 := by
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ (by rw [h0i]; exact neg_ne_zero.2 hpi),
      sub_self]
  have h := hker _ hs
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero, h0i, h0j] at h
  rw [LinearMap.smul_apply, smul_eq_mul, h0i] at *
  rw [h]
  field_simp

end Generic

namespace PolytopeSet

variable {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] {F : Set W}
  {ι : Type*} [Fintype ι] (e : ι ≃ {G : Face F // G.rank = finrank ℝ W})

/-- If `q ≥ d + 2`, a facet `L` of the dependency body of the facet normals is nonempty: its rank
`dim K₀ = q - d - 1` is positive. -/
private theorem nonempty_of_facet (hF : PolytopeSet F) (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F)
    (hq : finrank ℝ W + 2 ≤ Fintype.card ι)
    (L : Face (depBody fun i ↦ facetNormal F ((e i : Face F) : Set W)))
    (hL : L.rank =
      finrank ℝ (vectorSpan ℝ (depBody fun i ↦ facetNormal F ((e i : Face F) : Set W)))) :
    (L : Set (ι → ℝ)).Nonempty := by
  obtain ⟨p, hp, hpos⟩ := exists_pos_mem_depBody e hF h0
  have hdim := finrank_depDir_add e hF h0
  rw [vectorSpan_depBody hp hpos] at hL
  rw [← ne_empty_iff_nonempty]
  intro hemp
  have := (Face.rank_eq_zero_iff L).2 hemp
  omega

/-- The direction space of a nonempty facet `G` of a polytope `F` with core point `0` is the
kernel of its facet normal: it lies in the kernel since the normal is constant on `G`, and both
have dimension `d - 1`. -/
private theorem vectorSpan_facet_eq_ker (hF : PolytopeSet F)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F) {G : Face F} (hG : G.rank = finrank ℝ W)
    (hne : (G : Set W).Nonempty) :
    vectorSpan ℝ (G : Set W) = LinearMap.ker (facetNormal F (G : Set W)) := by
  have hlev := coe_eq_setOf_facetNormal hF h0 hG
  have hle : vectorSpan ℝ (G : Set W) ≤ LinearMap.ker (facetNormal F (G : Set W)) := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have ha' := (hlev ▸ ha : a ∈ {y ∈ F | facetNormal F (G : Set W) y = 1}).2
    have hb' := (hlev ▸ hb : b ∈ {y ∈ F | facetNormal F (G : Set W) y = 1}).2
    change facetNormal F (G : Set W) (a - b) = 0
    rw [map_sub, ha', hb', sub_self]
  obtain ⟨g, hg⟩ := hne
  have hν0 : facetNormal F (G : Set W) ≠ 0 := fun h ↦ by
    have := (hlev ▸ hg : g ∈ {y ∈ F | facetNormal F (G : Set W) y = 1}).2
    simp [h] at this
  have h1 := Module.Dual.finrank_ker_add_one_of_ne_zero hν0
  have h2 := Face.rank_eq_finrank_vectorSpan_add_one G ⟨g, hg⟩
  exact Submodule.eq_of_le_of_finrank_le hle (by omega)

/-- Part (a): if two labels `i`, `j` vanish on a facet `L` of the
dependency body `K` of the facet normals, then `γ_j = (p j / p i) • γ_i` for every strictly
positive `p ∈ K`. Here `q ≥ d + 2` makes `L` nonempty and `γ_i` nonzero
(`depCoord_ne_zero_of_facet`). -/
theorem depCoord_eq_smul_of_facet (hF : PolytopeSet F)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F) (hq : finrank ℝ W + 2 ≤ Fintype.card ι)
    (L : Face (depBody fun i ↦ facetNormal F ((e i : Face F) : Set W)))
    (hL : L.rank =
      finrank ℝ (vectorSpan ℝ (depBody fun i ↦ facetNormal F ((e i : Face F) : Set W))))
    {i j : ι} (hi : ∀ z ∈ (L : Set (ι → ℝ)), z i = 0) (hj : ∀ z ∈ (L : Set (ι → ℝ)), z j = 0)
    {p : ι → ℝ} (hp : p ∈ depBody fun i ↦ facetNormal F ((e i : Face F) : Set W))
    (hpos : ∀ k, 0 < p k) :
    depCoord (fun i ↦ facetNormal F ((e i : Face F) : Set W)) j =
      (p j / p i) • depCoord (fun i ↦ facetNormal F ((e i : Face F) : Set W)) i :=
  depCoord_eq_smul_of_pos hp hpos L hL (nonempty_of_facet e hF h0 hq L hL) hi hj
    (depCoord_ne_zero_of_facet e hF h0 hq L hL hi)

/-- The facet normal of the facet `G i`, written `ν i`. -/
private noncomputable abbrev nu (i : ι) : Module.Dual ℝ W := facetNormal F ((e i : Face F) : Set W)

/-- Part (b): if two distinct labels `i ≠ j` vanish on a facet `L` of
the dependency body of the facet normals, every vertex of `F` lies in `G i ∪ G j`. Otherwise a
vertex `v` misses both; the dependency `μ = (p j / p i) e_i - e_j` of the coordinate normals is
`c + ν_k h`, `h + c v` lies in the direction space `ker ν_k` of every facet through `v`, hence
vanishes, and `μ_i > 0 > μ_j` have the sign of `c`. -/
theorem mem_or_mem_of_facet (hF : PolytopeSet F)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F) (hq : finrank ℝ W + 2 ≤ Fintype.card ι)
    (L : Face (depBody fun i ↦ facetNormal F ((e i : Face F) : Set W)))
    (hL : L.rank =
      finrank ℝ (vectorSpan ℝ (depBody fun i ↦ facetNormal F ((e i : Face F) : Set W))))
    {i j : ι} (hi : ∀ z ∈ (L : Set (ι → ℝ)), z i = 0) (hj : ∀ z ∈ (L : Set (ι → ℝ)), z j = 0)
    (hij : i ≠ j) {v : W} (hv : v ∈ extremePoints ℝ F) :
    v ∈ ((e i : Face F) : Set W) ∨ v ∈ ((e j : Face F) : Set W) := by
  classical
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hvi, hvj⟩ := hcon
  obtain ⟨p, hp, hpos⟩ := exists_pos_mem_depBody e hF h0
  have hprop := depCoord_eq_smul_of_facet e hF h0 hq L hL hi hj hp hpos
  -- the dependency `μ`
  set a : ℝ := p j / p i with ha
  set μ : ι → ℝ := Pi.single i a - Pi.single j 1 with hμ
  have hμi : μ i = a := by simp [hμ, hij]
  have hμj : μ j = -1 := by simp [hμ, hij.symm]
  have hdep : ∑ k, μ k • depCoord (nu e) k = 0 := by
    simp only [hμ, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, Pi.single_apply, ite_smul,
      zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, one_smul]
    rw [hprop, sub_self]
  obtain ⟨h, c, hc⟩ := (sum_smul_depCoord_eq_zero_iff (nu e) μ).1 hdep
  -- the level sets of the facets through `v`
  have hlev : ∀ m, v ∈ ((e m : Face F) : Set W) → nu e m v = 1 := fun m hm ↦
    (coe_eq_setOf_facetNormal hF h0 (e m).property ▸ hm : v ∈ {y ∈ F | nu e m y = 1}).2
  -- `h + c v = 0`
  have hk : h + c • v = 0 := by
    refine hF.eq_zero_of_forall_facet hv (by rw [vectorSpan_eq_top_of_core h0]; trivial) ?_
    intro H hH hvH
    rw [vectorSpan_eq_top_of_core h0, finrank_top] at hH
    set m : ι := e.symm ⟨H, hH⟩
    have hmH : (e m : Face F) = H := congrArg Subtype.val (e.apply_symm_apply ⟨H, hH⟩)
    have hvm : v ∈ ((e m : Face F) : Set W) := by rw [hmH]; exact hvH
    have hmi : m ≠ i := fun h ↦ hvi (h ▸ hvm)
    have hmj : m ≠ j := fun h ↦ hvj (h ▸ hvm)
    have hμm : μ m = 0 := by simp [hμ, hmi, hmj]
    have h1 : c + nu e m h = 0 := by rw [← hc m, hμm]
    rw [← hmH, vectorSpan_facet_eq_ker hF h0 (e m).property ⟨v, hvm⟩]
    change nu e m (h + c • v) = 0
    rw [map_add, map_smul, hlev m hvm, smul_eq_mul, mul_one, add_comm]
    exact h1
  have hh : h = -(c • v) := eq_neg_of_add_eq_zero_left hk
  have hμ' : ∀ m, μ m = c * (1 - nu e m v) := fun m ↦ by
    rw [hc m, hh, map_neg, map_smul, smul_eq_mul]
    ring
  -- `ν i v < 1` and `ν j v < 1`, as `v ∉ G i`, `v ∉ G j`
  have hlt : ∀ m, v ∉ ((e m : Face F) : Set W) → 0 < 1 - nu e m v := fun m hm ↦ by
    have hle := facetNormal_le_one hF h0 (e m).property v hv.1
    refine sub_pos.2 (lt_of_le_of_ne hle fun h1 ↦ hm ?_)
    rw [coe_eq_setOf_facetNormal hF h0 (e m).property]
    exact ⟨hv.1, h1⟩
  have h1 := hlt i hvi
  have h2 := hlt j hvj
  have hapos : 0 < a := div_pos (hpos j) (hpos i)
  have hci : 0 < c := by
    have := hμ' i
    rw [hμi] at this
    exact pos_of_mul_pos_left (this ▸ hapos) h1.le
  have := hμ' j
  rw [hμj] at this
  nlinarith [mul_pos hci h2]

/-- Part (c): in the setting (S) with `q ≥ d + 2`, suppose every coordinate
normal `γ_i = depCoord ν i` is nonzero and the family satisfies the matching hypotheses `hm`, `hu`
of `eq_of_eq_smul_of_pos`. Then every facet `L` of the dependency body has exactly one label in its
zero set `z(L)`. Existence is `exists_mem_zeroSet_of_facet`; two labels of `z(L)` have positively
proportional `γ`'s by `depCoord_eq_smul_of_facet`, so they are equal by `eq_of_eq_smul_of_pos`. -/
theorem exists_zeroSet_eq_singleton_of_facet (hF : PolytopeSet F)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F) (hq : finrank ℝ W + 2 ≤ Fintype.card ι)
    (hγ : ∀ i, depCoord (fun i ↦ facetNormal F ((e i : Face F) : Set W)) i ≠ 0)
    (hm : ∀ i k k',
      Minimal (IsPosCircuit (depCoord (fun i ↦ facetNormal F ((e i : Face F) : Set W)))) {i, k} →
      Minimal (IsPosCircuit (depCoord (fun i ↦ facetNormal F ((e i : Face F) : Set W)))) {i, k'} →
      k ≠ i → k' ≠ i → k = k')
    (hu : ∀ i j, i ≠ j →
      (∀ k, ¬ Minimal (IsPosCircuit (depCoord (fun i ↦ facetNormal F ((e i : Face F) : Set W))))
        {i, k}) →
      (∀ k, ¬ Minimal (IsPosCircuit (depCoord (fun i ↦ facetNormal F ((e i : Face F) : Set W))))
        {j, k}) →
      ∃ S, Minimal (IsPosCircuit (depCoord (fun i ↦ facetNormal F ((e i : Face F) : Set W)))) S ∧
        i ∈ S ∧ j ∈ S)
    (L : Face (depBody fun i ↦ facetNormal F ((e i : Face F) : Set W)))
    (hL : L.rank =
      finrank ℝ (vectorSpan ℝ (depBody fun i ↦ facetNormal F ((e i : Face F) : Set W)))) :
    ∃ i, {j | ∀ z ∈ (L : Set (ι → ℝ)), z j = 0} = {i} := by
  obtain ⟨i, hi⟩ := exists_mem_zeroSet_of_facet e hF h0 L hL
  refine ⟨i, Set.eq_singleton_iff_unique_mem.2 ⟨hi, fun j hj ↦ ?_⟩⟩
  obtain ⟨p, hp, hpos⟩ := exists_pos_mem_depBody e hF h0
  have h := depCoord_eq_smul_of_facet e hF h0 hq L hL hi hj hp hpos
  exact (eq_of_eq_smul_of_pos hγ hm hu (div_pos (hpos j) (hpos i)) h).symm

end PolytopeSet

end KalaiD5
