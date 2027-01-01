/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.DependencyBodyFacets
public import LeanPool.KalaiD5.LocalGeometry.PositiveCircuits

/-!
# Minimal positive circuits of the coordinate normals

* `sum_smul_depCoord_eq_zero_iff` (part (a)): for any finite family `ν` of functionals on a
  finite-dimensional space, `∑ μ i • depCoord ν i = 0` iff `μ i = c + ν i h` for some `h` and `c`
  (the annihilator of `ker (depMap ν)` is the range of the dual map).

In the setting (S), with the facets `G i = e i` of a polytope `F` with core point `0` and
`ν i = facetNormal F (G i)`:

* `exists_eq_mul_one_sub_of_dependency`: a nonzero nonnegative dependency of `depCoord ν` is
  `μ i = c * (1 - ν i x)` with `c > 0` and `x ∈ F` (part (b)).
* `exists_extremePoint_forall_mem`: the smallest face through `x ∈ F` supplies a vertex `v` lying
  in every facet through `x` (part (b)).
* `minimal_isPosCircuit_depCoord_iff` (part (c)): the minimal positive circuits are exactly the
  missing sets `{i | v ∉ G i}` of the vertices `v`.
* `depCoord_eq_zero_iff` (part (d)): `depCoord ν i = 0` iff some vertex lies in every facet except
  `G i`.
* `injOn_missing`: `v ↦ {i | v ∉ G i}` is injective on the vertices.

The proof of (c) stays on the side of `F`
(no facet/vertex correspondence for `F°`). The step "`w` lies in every facet through `v`, so
`w = v`" is `IsFaceOf.eq_setOf_facetNormal` for the face `{v}`.
-/

@[expose] public section

open Module Set

namespace KalaiD5

section Generic

variable {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
  {ι : Type*} [Fintype ι]

/-- Part (a): for any finite family `ν` of functionals, `μ` is a dependency
of the coordinate normals `depCoord ν i` iff `μ i = c + ν i h` for some `h : W` and `c : ℝ`. The
annihilator of `ker (depMap ν)` is the range of the dual map, and `(Dual W × ℝ)*` is `W × ℝ`. -/
theorem sum_smul_depCoord_eq_zero_iff (ν : ι → Module.Dual ℝ W) (μ : ι → ℝ) :
    ∑ i, μ i • depCoord ν i = 0 ↔ ∃ (h : W) (c : ℝ), ∀ i, μ i = c + ν i h := by
  classical
  set Φ : Module.Dual ℝ (ι → ℝ) := ∑ i, μ i • LinearMap.proj i with hΦdef
  have hΦ : ∀ t, Φ t = ∑ i, μ i * t i := fun t ↦ by simp [hΦdef]
  have key : ∑ i, μ i • depCoord ν i = 0 ↔ Φ ∈ (depDir ν).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    constructor
    · intro h t ht
      have := congrArg (fun f : Module.Dual ℝ (depDir ν) ↦ f ⟨t, ht⟩) h
      simpa [hΦ] using this
    · intro h
      ext t
      simpa [hΦ] using h t t.property
  rw [key, depDir, ← LinearMap.range_dualMap_eq_dualAnnihilator_ker]
  constructor
  · rintro ⟨ψ, hψ⟩
    obtain ⟨h, hh⟩ := (Module.evalEquiv ℝ W).surjective (ψ.comp (LinearMap.inl ℝ _ ℝ))
    refine ⟨h, ψ (0, 1), fun i ↦ ?_⟩
    have h1 := congrArg (fun f : Module.Dual ℝ (ι → ℝ) ↦ f (Pi.single i 1)) hψ
    have h2 := congrArg (fun f : Module.Dual ℝ (Module.Dual ℝ W) ↦ f (ν i)) hh
    simp only [LinearMap.dualMap_apply, depMap_apply, hΦ] at h1
    simp only [Module.evalEquiv_apply, LinearMap.comp_apply, LinearMap.inl_apply,
      Module.Dual.eval_apply] at h2
    have h3 : ((∑ j, (Pi.single i (1 : ℝ) : ι → ℝ) j • ν j, ∑ j, (Pi.single i (1 : ℝ) : ι → ℝ) j) :
        Module.Dual ℝ W × ℝ) = (ν i, 0) + (0, 1) := by
      simp
    rw [h3, map_add] at h1
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] at h1
    linarith
  · rintro ⟨h, c, hμ⟩
    refine ⟨(Module.Dual.eval ℝ W h).comp (LinearMap.fst ℝ _ ℝ) + c • LinearMap.snd ℝ _ ℝ, ?_⟩
    ext i
    simp [hΦ, hμ, Pi.single_apply, add_comm]

end Generic

namespace PolytopeSet

section Setting

variable {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] {F : Set W}
  {ι : Type*} [Fintype ι] (e : ι ≃ {G : Face F // G.rank = finrank ℝ W})

omit [Fintype ι] in
/-- A point `x ∈ F` lies in the facet `G i` iff `ν i x = 1`. -/
private theorem mem_facet_iff (hF : PolytopeSet F) (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F)
    {x : W} (hx : x ∈ F) (i : ι) :
    x ∈ ((e i : Face F) : Set W) ↔ facetNormal F ((e i : Face F) : Set W) x = 1 := by
  have hG := coe_eq_setOf_facetNormal hF h0 (e i).property
  exact ⟨fun h ↦ (hG.subset h).2, fun h ↦ hG.superset ⟨hx, h⟩⟩

/-- Part (b), first half: a nonzero nonnegative dependency of the
coordinate normals is `μ i = c * (1 - ν i x)` with `c > 0` and `x ∈ F`. -/
theorem exists_eq_mul_one_sub_of_dependency (hF : PolytopeSet F)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F) {μ : ι → ℝ} (hμ0 : ∀ i, 0 ≤ μ i)
    (hne : ∃ i, μ i ≠ 0)
    (hdep : ∑ i, μ i • depCoord (fun i ↦ facetNormal F ((e i : Face F) : Set W)) i = 0) :
    ∃ c > (0 : ℝ), ∃ x ∈ F, ∀ i, μ i = c * (1 - facetNormal F ((e i : Face F) : Set W) x) := by
  set ν : ι → Module.Dual ℝ W := fun i ↦ facetNormal F ((e i : Face F) : Set W) with hν
  obtain ⟨h, c, hc⟩ := (sum_smul_depCoord_eq_zero_iff ν μ).1 hdep
  obtain ⟨p, hp, hppos⟩ := exists_pos_mem_depBody e hF h0
  have hpsum : ∑ i, p i * ν i h = 0 := by
    have := congrArg (fun φ : Module.Dual ℝ W ↦ φ h) hp.2.1
    simpa using this
  have hc0 : 0 < c := by
    by_contra hcn
    rw [not_lt] at hcn
    have hnn : ∀ i, 0 ≤ ν i h := fun i ↦ by
      have := hμ0 i
      rw [hc i] at this
      linarith
    have hz : ∀ i, ν i h = 0 := fun i ↦ by
      have := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ ↦ mul_nonneg (hppos j).le (hnn j))).1 hpsum i (Finset.mem_univ i)
      rcases mul_eq_zero.1 this with h' | h'
      · exact absurd h' (hppos i).ne'
      · exact h'
    obtain ⟨i, hi⟩ := hne
    have h1 : μ i = c := by rw [hc i, hz i, add_zero]
    have h2 := hμ0 i
    exact hi (by linarith)
  have hx : ∀ i, ν i (-(c⁻¹) • h) = 1 - μ i / c := fun i ↦ by
    rw [map_smul, smul_eq_mul, hc i]
    field_simp
    ring
  refine ⟨c, hc0, -(c⁻¹) • h, ?_, fun i ↦ ?_⟩
  · rw [mem_iff_forall_facetNormal_le e hF h0]
    intro i
    have := div_nonneg (hμ0 i) hc0.le
    have := hx i
    simp only [hν] at this ⊢
    linarith
  · rw [hx i]
    field_simp
    ring

omit [FiniteDimensional ℝ W] [Fintype ι] in
/-- Part (b), second half: the smallest face through `x ∈ F` supplies a
vertex `v` of `F` lying in every facet through `x`, so `Z_v ⊆ Z_x`. -/
theorem exists_extremePoint_forall_mem (hF : PolytopeSet F) {x : W} (hx : x ∈ F) :
    ∃ v ∈ Set.extremePoints ℝ F, ∀ i, x ∈ ((e i : Face F) : Set W) → v ∈ ((e i : Face F) : Set
      W) := by
  set A : Set W := {y | y ∈ F ∧ ∀ i, x ∈ ((e i : Face F) : Set W) → y ∈ ((e i : Face F) : Set W)}
    with hA
  have hAface : IsFaceOf A F := by
    constructor
    · intro y hy z hz a b ha hb hab
      exact ⟨hF.convex hy.1 hz.1 ha hb hab, fun i hi ↦
        (e i : Face F).isFaceOf.convex (hy.2 i hi) (hz.2 i hi) ha hb hab⟩
    · exact ⟨fun y hy ↦ hy.1, fun x₁ hx₁ x₂ hx₂ y hy hseg ↦ ⟨hx₁, fun i hi ↦
        (e i : Face F).isFaceOf.isExtreme.left_mem_of_mem_openSegment hx₁ hx₂ (hy.2 i hi) hseg⟩⟩
  obtain ⟨v, hv⟩ := (hAface.polytopeSet hF).extremePoints_nonempty ⟨x, hx, fun i hi ↦ hi⟩
  exact ⟨v, hAface.isExtreme.extremePoints_subset_extremePoints hv, fun i hi ↦ hv.1.2 i hi⟩

/-- The facet normals' dependency `1 - ν i v` of a vertex `v` is nonnegative with support the
missing set `{i | v ∉ G i}`, which is nonempty. -/
private theorem isPosCircuit_missing (hF : PolytopeSet F)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F) {v : W} (hv : v ∈ Set.extremePoints ℝ F) :
    IsPosCircuit (depCoord fun i ↦ facetNormal F ((e i : Face F) : Set W))
      {i | v ∉ ((e i : Face F) : Set W)} := by
  have hvF : v ∈ F := extremePoints_subset hv
  refine ⟨fun i ↦ 1 - facetNormal F ((e i : Face F) : Set W) v, fun i ↦ ?_, ?_, ?_, ?_⟩
  · linarith [facetNormal_le_one hF h0 (e i).property v hvF]
  · ext i
    simp only [mem_ofPred_eq, ne_eq, sub_eq_zero, mem_facet_iff e hF h0 hvF i]
    exact ⟨fun h h' ↦ h h'.symm, fun h h' ↦ h h'.symm⟩
  · obtain ⟨R, hR, hvR⟩ := hF.exists_facet_notMem hv
    rw [vectorSpan_eq_top_of_core h0, finrank_top] at hR
    obtain ⟨i, hi⟩ := e.surjective ⟨R, hR⟩
    refine ⟨i, ?_⟩
    have : ((e i : Face F) : Set W) = R := congrArg (fun G : {G : Face F // _} ↦ (G.val : Set W)) hi
    change v ∉ ((e i : Face F) : Set W)
    rw [this]
    exact hvR
  · refine (sum_smul_depCoord_eq_zero_iff _ _).2 ⟨-v, 1, fun i ↦ ?_⟩
    simp [sub_eq_add_neg]

/-- The support of the dependency of a point `x ∈ F` is the missing set `{i | x ∉ G i}`. -/
private theorem exists_point_of_isPosCircuit (hF : PolytopeSet F)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F) {T : Set ι}
    (hT : IsPosCircuit (depCoord fun i ↦ facetNormal F ((e i : Face F) : Set W)) T) :
    ∃ x ∈ F, T = {i | x ∉ ((e i : Face F) : Set W)} := by
  obtain ⟨μ, hμ0, hsupp, hne, hdep⟩ := hT
  obtain ⟨i₀, hi₀⟩ := hne
  have hi₀' : i₀ ∈ {i | μ i ≠ 0} := hsupp ▸ hi₀
  obtain ⟨c, hc, x, hxF, hμ⟩ := exists_eq_mul_one_sub_of_dependency e hF h0 hμ0 ⟨i₀, hi₀'⟩ hdep
  refine ⟨x, hxF, ?_⟩
  rw [← hsupp]
  ext i
  simp only [mem_ofPred_eq, hμ i, mem_facet_iff e hF h0 hxF i, mul_ne_zero_iff, sub_ne_zero]
  exact ⟨fun h h' ↦ h.2 h'.symm, fun h ↦ ⟨hc.ne', fun h' ↦ h h'.symm⟩⟩

omit [Fintype ι] in
/-- If every facet through `v` contains the vertex `w`, then `w = v`: `{v}` is a face, hence the
intersection of the facets through it (`IsFaceOf.eq_setOf_facetNormal`). -/
private theorem eq_of_forall_mem (hF : PolytopeSet F)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F) {v w : W} (hv : v ∈ Set.extremePoints ℝ F)
    (hw : w ∈ F)
    (h : ∀ i, v ∈ ((e i : Face F) : Set W) → w ∈ ((e i : Face F) : Set W)) : w = v := by
  have hface : IsFaceOf {v} F := ⟨convex_singleton v, isExtreme_singleton.2 hv⟩
  have := hface.eq_setOf_facetNormal e hF h0
  have hw' : w ∈ ({v} : Set W) := by
    rw [this]
    exact ⟨hw, fun i hi ↦
      (mem_facet_iff e hF h0 hw i).1 (h i (singleton_subset_iff.1 hi))⟩
  exact hw'

/-- Part (c): the minimal positive circuits of the coordinate normals are
exactly the missing sets `Z_v = {i | v ∉ G i}` of the vertices `v` of `F`. -/
theorem minimal_isPosCircuit_depCoord_iff (hF : PolytopeSet F)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F) (S : Set ι) :
    Minimal (IsPosCircuit (depCoord fun i ↦ facetNormal F ((e i : Face F) : Set W))) S ↔
      ∃ v ∈ Set.extremePoints ℝ F, S = {i | v ∉ ((e i : Face F) : Set W)} := by
  -- every positive circuit contains the missing set of some vertex
  have hcontains : ∀ T, IsPosCircuit (depCoord fun i ↦ facetNormal F ((e i : Face F) : Set W)) T →
      ∃ w ∈ Set.extremePoints ℝ F, {i | w ∉ ((e i : Face F) : Set W)} ⊆ T := by
    intro T hT
    obtain ⟨x, hx, rfl⟩ := exists_point_of_isPosCircuit e hF h0 hT
    obtain ⟨w, hw, hwx⟩ := exists_extremePoint_forall_mem e hF hx
    exact ⟨w, hw, fun i hi h ↦ hi (hwx i h)⟩
  constructor
  · intro hS
    obtain ⟨w, hw, hwS⟩ := hcontains S hS.prop
    exact ⟨w, hw, (hS.eq_of_le (isPosCircuit_missing e hF h0 hw) hwS).symm⟩
  · rintro ⟨v, hv, rfl⟩
    refine ⟨isPosCircuit_missing e hF h0 hv, fun T hT hTv ↦ ?_⟩
    obtain ⟨w, hw, hwT⟩ := hcontains T hT
    have hwv : w = v := eq_of_forall_mem e hF h0 hv (extremePoints_subset hw) fun i hi ↦ by
      by_contra hwi
      exact (hTv (hwT hwi)) hi
    subst hwv
    exact hwT

/-- Part (d): the coordinate normal `γ_i` vanishes iff `{G i}` is the
missing set of some vertex, that is, iff some vertex lies in every facet except `G i`. -/
theorem depCoord_eq_zero_iff (hF : PolytopeSet F) (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F)
    (i : ι) :
    depCoord (fun i ↦ facetNormal F ((e i : Face F) : Set W)) i = 0 ↔
      ∃ v ∈ Set.extremePoints ℝ F, {j | v ∉ ((e j : Face F) : Set W)} = {i} := by
  classical
  constructor
  · intro h
    have hcirc : IsPosCircuit (depCoord fun i ↦ facetNormal F ((e i : Face F) : Set W)) {i} := by
      refine ⟨Pi.single i 1, fun j ↦ ?_, ?_, singleton_nonempty i, ?_⟩
      · by_cases hj : j = i <;> simp [hj]
      · ext j
        by_cases hj : j = i <;> simp [Pi.single_apply, hj]
      · simp [Pi.single_apply, h]
    have hmin : Minimal (IsPosCircuit (depCoord fun i ↦ facetNormal F ((e i : Face F) : Set W)))
        {i} := by
      refine ⟨hcirc, fun T hT hTi ↦ ?_⟩
      obtain ⟨j, hj⟩ := hT.nonempty
      rw [mem_singleton_iff.1 (hTi hj)] at hj
      exact singleton_subset_iff.2 hj
    obtain ⟨v, hv, hvS⟩ := (minimal_isPosCircuit_depCoord_iff e hF h0 {i}).1 hmin
    exact ⟨v, hv, hvS.symm⟩
  · rintro ⟨v, hv, hvi⟩
    obtain ⟨μ, -, hsupp, -, hdep⟩ := isPosCircuit_missing e hF h0 hv
    rw [hvi] at hsupp
    have hμi : μ i ≠ 0 := by
      have : i ∈ {j | μ j ≠ 0} := by rw [hsupp]; exact mem_singleton i
      exact this
    have hzero : ∀ j, j ≠ i → μ j = 0 := fun j hj ↦ by
      by_contra h'
      have : j ∈ {j | μ j ≠ 0} := h'
      rw [hsupp] at this
      exact hj this
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hzero j hj]) (fun h ↦ absurd
      (Finset.mem_univ i) h)]
      at hdep
    exact (smul_eq_zero.1 hdep).resolve_left hμi

omit [Fintype ι] in
/-- Part (c): the map `v ↦ Z_v = {i | v ∉ G i}` is injective on the
vertices of `F`. -/
theorem injOn_missing (hF : PolytopeSet F) (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F) :
    Set.InjOn (fun v ↦ {i | v ∉ ((e i : Face F) : Set W)}) (Set.extremePoints ℝ F) := by
  intro v hv w hw h
  have hvF : IsFaceOf {v} F := ⟨convex_singleton v, isExtreme_singleton.2 hv⟩
  have hwF : IsFaceOf {w} F := ⟨convex_singleton w, isExtreme_singleton.2 hw⟩
  simpa using eq_of_missing_eq e hF h0 hvF hwF (by simpa using h)

end Setting

end PolytopeSet

end KalaiD5
