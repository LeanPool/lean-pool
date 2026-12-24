/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.Analysis.LocallyConvex.Polar
public import LeanPool.KalaiD5.Geometry.Exposed
public import LeanPool.KalaiD5.Geometry.FaceInputs
public import LeanPool.KalaiD5.Geometry.Facet
public import LeanPool.KalaiD5.Geometry.CentralFaces
public import LeanPool.KalaiD5.Geometry.Central

/-!
# The polar, core points and the bipolar theorem

* The one-sided polar `X° = {ℓ | ℓ ≤ 1 on X}` (`polar`), the polar face
  `G^◇ = {ℓ ∈ X° | ℓ = 1 on G}` (`polarFace`) and the dual face `H^◆ = {x ∈ X | ℓ x = 1 for ℓ ∈ H}`
  (`copolarFace`). The polar lives in `Module.Dual ℝ E`: no basis and no inner product is chosen.
* Elementary facts; for a symmetric set `polar` is mathlib's absolute polar
  (`polar_eq_linearMap_polar`); transport along linear equivalences.
* Core points. A full-dimensional polytope has one (`PolytopeSet.exists_core`, the barycentre
  of its vertices); `0` is one for a centred centrally symmetric polytope (`CentralAt.core_zero`);
  a face containing the core point `0` is everything; `0` is a core point of the polar of a
  polytope, which is therefore full-dimensional.
* The bipolar theorem for polytopes containing `0`. A point `y ∉ X` is strictly separated
  from `X` by exposing the new vertex `y` of `conv (X ∪ {y})` with `IsFaceOf.exists_eq_argmax`;
  no topology and no Hahn–Banach.

The core point hypothesis is written out as `∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ X`.
Everything here is general: no reference to the dimension-five ambient space.
-/

@[expose] public section

open Set Module

namespace KalaiD5

section Defs

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The one-sided polar `X° = {ℓ ∈ E* | ℓ x ≤ 1 for all x ∈ X}` of `X`. -/
def polar (X : Set E) : Set (Module.Dual ℝ E) :=
  {ℓ | ∀ x ∈ X, ℓ x ≤ 1}

/-- The polar face `G^◇ = {ℓ ∈ X° | ℓ x = 1 for all x ∈ G}` of a subset `G` of `X`. -/
def polarFace (X G : Set E) : Set (Module.Dual ℝ E) :=
  {ℓ ∈ polar X | ∀ x ∈ G, ℓ x = 1}

/-- The dual face `H^◆ = {x ∈ X | ℓ x = 1 for all ℓ ∈ H}` of a set `H` of functionals. -/
def copolarFace (X : Set E) (H : Set (Module.Dual ℝ E)) : Set E :=
  {x ∈ X | ∀ ℓ ∈ H, ℓ x = 1}

end Defs

/-! ### Elementary facts -/

section Basic

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-- The polar is convex. -/
theorem convex_polar (X : Set E) : Convex ℝ (polar X) := by
  intro ℓ hℓ ℓ' hℓ' a b ha hb hab x hx
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  nlinarith [hℓ x hx, hℓ' x hx]

/-- The zero functional lies in every polar. -/
theorem zero_mem_polar (X : Set E) : (0 : Module.Dual ℝ E) ∈ polar X := fun x _ ↦ by simp

/-- The polar of a convex hull is the polar of the set. -/
theorem polar_convexHull (S : Set E) : polar (convexHull ℝ S) = polar S := by
  ext ℓ
  refine ⟨fun h x hx ↦ h x (subset_convexHull ℝ S hx), fun h x hx ↦ ?_⟩
  exact convexHull_min (t := {y | ℓ y ≤ 1}) h (convex_halfSpace_le ℓ.isLinear 1) hx

/-- The polar of a polytope is the polar of its vertex set. -/
theorem PolytopeSet.polar_eq (hX : PolytopeSet X) : polar X = polar (Set.extremePoints ℝ X) := by
  conv_lhs => rw [← hX.convexHull_extremePoints]
  exact polar_convexHull _

/-- For a symmetric set the one-sided polar is mathlib's absolute polar for the
evaluation pairing. -/
theorem polar_eq_linearMap_polar (hX : ∀ x ∈ X, -x ∈ X) :
    polar X = (Module.Dual.eval ℝ E).polar X := by
  ext ℓ
  rw [LinearMap.polar_mem_iff]
  simp only [Module.Dual.eval_apply, Real.norm_eq_abs]
  refine ⟨fun h x hx ↦ abs_le.2 ⟨?_, h x hx⟩, fun h x hx ↦ (le_abs_self _).trans (h x hx)⟩
  have := h (-x) (hX x hx)
  rw [map_neg] at this
  linarith

/-- Transport of the polar along a linear equivalence `e`: `(e X)° = (e*)⁻¹ X°`. -/
theorem polar_image_linearEquiv {E' : Type*} [AddCommGroup E'] [Module ℝ E'] (e : E ≃ₗ[ℝ] E')
    (X : Set E) : polar (e '' X) = e.dualMap ⁻¹' polar X := by
  ext ℓ
  simp [polar, LinearEquiv.dualMap_apply]

end Basic

/-! ### Core points -/

section Core

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-- A core point lies in the set. -/
theorem zero_mem_of_core (h0 : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ X) : (0 : E) ∈ X := by
  obtain ⟨t, -, h⟩ := h0 0
  simpa using h

/-- A face of `X` containing the core point `0` of `X` is `X`: `0` lies in the open segment from
`y` to `-t y`. -/
theorem eq_of_isFaceOf_of_zero_mem {F : Set E} (hF : IsFaceOf F X)
    (h0 : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ X) (hF0 : (0 : E) ∈ F) : F = X := by
  refine Subset.antisymm hF.isExtreme.subset fun y hy ↦ ?_
  obtain ⟨t, ht, hty⟩ := h0 (-y)
  have hseg : (0 : E) ∈ openSegment ℝ y (t • -y) := by
    refine ⟨t / (1 + t), 1 / (1 + t), by positivity, by positivity, ?_, ?_⟩
    · rw [← add_div, add_comm t 1, div_self (by positivity)]
    · module
  exact hF.isExtreme.left_mem_of_mem_openSegment hy hty hF0 hseg

/-- A set with core point `0` spans the whole space affinely. -/
theorem vectorSpan_eq_top_of_core (h0 : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ X) :
    vectorSpan ℝ X = ⊤ := by
  have hX0 := zero_mem_of_core h0
  refine eq_top_iff.2 fun x _ ↦ ?_
  obtain ⟨t, ht, htx⟩ := h0 x
  have h := vsub_mem_vectorSpan ℝ htx hX0
  rw [vsub_eq_sub, sub_zero] at h
  have := Submodule.smul_mem _ t⁻¹ h
  rwa [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at this

/-- A point of a full-dimensional polytope whose only face containing it is the polytope itself
is a core point: otherwise it lies in a facet, whose rank is too
small for it to be the whole polytope. -/
private theorem PolytopeSet.core_of_forall_face_eq (hX : PolytopeSet X) (hfull : FullDim X)
    {c : E} (hc : c ∈ X) (hF : ∀ F : Face X, c ∈ (F : Set E) → (F : Set E) = X) :
    ∀ x : E, ∃ t : ℝ, 0 < t ∧ c + t • x ∈ X := by
  have hV : vectorSpan ℝ X = ⊤ :=
    (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ E E hfull.nonempty).1
      hfull
  by_contra hcore
  push Not at hcore
  obtain ⟨x, hx⟩ := hcore
  obtain ⟨F, hcF, hrank⟩ := hX.exists_facet_mem_of_not_core hc fun h ↦ by
    obtain ⟨t, ht, htx⟩ := h x (by rw [hV]; exact Submodule.mem_top)
    exact hx t ht htx
  have h := Face.rank_eq_finrank_vectorSpan_add_one F ⟨c, hcF⟩
  rw [hF F hcF] at h
  omega

/-- A full-dimensional polytope has a core point, namely the barycentre
of its vertices. A face `X^ψ` containing it contains every vertex, since the
average of `ψ` over the vertices is its maximum; so that face is `X`. -/
theorem PolytopeSet.exists_core (hX : PolytopeSet X) (hfull : FullDim X) :
    ∃ c ∈ X, ∀ x : E, ∃ t : ℝ, 0 < t ∧ c + t • x ∈ X := by
  classical
  have hne := hfull.nonempty
  set V := hX.extremePoints_finite.toFinset
  have hVne : V.Nonempty := by
    obtain ⟨v, hv⟩ := hX.extremePoints_nonempty hne
    exact ⟨v, by simpa [V] using hv⟩
  have hVX : ∀ v ∈ V, v ∈ X := fun v hv ↦ extremePoints_subset (by simpa [V] using hv)
  set n : ℝ := (V.card : ℝ)
  have hn : 0 < n := by simpa [n] using hVne.card_pos
  set c := ∑ v ∈ V, n⁻¹ • v
  have hcX : c ∈ X := hX.convex.sum_mem (fun _ _ ↦ by positivity)
    (by rw [Finset.sum_const, nsmul_eq_mul]; exact mul_inv_cancel₀ hn.ne') hVX
  refine ⟨c, hcX, PolytopeSet.core_of_forall_face_eq hX hfull hcX fun F hcF ↦ ?_⟩
  obtain ⟨ψ, hψ'⟩ := F.isFaceOf.exists_eq_argmax hX ⟨c, hcF⟩
  have hψ : (F : Set E) = {x ∈ X | ∀ y ∈ X, ψ y ≤ ψ x} := hψ'
  have hcmax : c ∈ {y ∈ X | ∀ z ∈ X, ψ z ≤ ψ y} := hψ ▸ hcF
  have hψc : ψ c = n⁻¹ * ∑ v ∈ V, ψ v := by
    simp only [c, map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  have hall : ∀ v ∈ V, ψ c - ψ v = 0 := by
    refine (Finset.sum_eq_zero_iff_of_nonneg fun v hv ↦ sub_nonneg.2 (hcmax.2 v (hVX v hv))).1 ?_
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hψc, ← mul_assoc,
      mul_inv_cancel₀ hn.ne', one_mul, sub_self]
  have hVF : Set.extremePoints ℝ X ⊆ F := by
    intro v hv
    have hvV : v ∈ V := by simpa [V] using hv
    rw [hψ]
    refine ⟨hVX v hvV, fun z hz ↦ ?_⟩
    linarith [hall v hvV, hcmax.2 z hz]
  exact Subset.antisymm F.isFaceOf.isExtreme.subset fun y hy ↦ by
    rw [← hX.convexHull_extremePoints] at hy
    exact convexHull_min hVF F.isFaceOf.convex hy

/-- `0` is a core point of a full-dimensional
polytope centred at `0`, since a face containing the centre is the whole polytope. -/
theorem CentralAt.core_zero (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) :
    ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ X := by
  have h0X : (0 : E) ∈ X := hc.center_mem hX.convex hfull.nonempty
  simpa using PolytopeSet.core_of_forall_face_eq hX hfull h0X fun F h0F ↦
    hc.eq_of_zero_mem F.isFaceOf h0F

/-- `0` is a core point of the polar of any polytope: `t ℓ ∈ X°` for `t = 1 / (1 + |ℓ v|)`, where
the vertex `v` maximizes `ℓ`. -/
theorem PolytopeSet.core_polar (hX : PolytopeSet X) :
    ∀ ℓ : Module.Dual ℝ E, ∃ t : ℝ, 0 < t ∧ t • ℓ ∈ polar X := by
  intro ℓ
  rcases X.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun x hx ↦ hx.elim⟩
  obtain ⟨v, -, hmax⟩ := hX.exists_mem_extremePoints_forall_le hne ℓ
  refine ⟨1 / (1 + |ℓ v|), by positivity, fun x hx ↦ ?_⟩
  simp only [LinearMap.smul_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
  have := hmax x hx
  have := le_abs_self (ℓ v)
  linarith

/-- The polar of a polytope is full-dimensional. -/
theorem PolytopeSet.fullDim_polar (hX : PolytopeSet X) : FullDim (polar X) :=
  (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _
    ⟨0, zero_mem_polar X⟩).2 (vectorSpan_eq_top_of_core (PolytopeSet.core_polar hX))

end Core

/-! ### The bipolar theorem -/

section Bipolar

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-- Strict separation of a point from a polytope. The point `y ∉ X` is a vertex of
`Y = conv (S ∪ {y})`, and the face `{y}` of `Y` is exposed by a functional `ψ`. -/
theorem PolytopeSet.exists_dual_lt_of_notMem (hX : PolytopeSet X) {y : E} (hy : y ∉ X) :
    ∃ ψ : Module.Dual ℝ E, ∀ x ∈ X, ψ x < ψ y := by
  classical
  obtain ⟨S, rfl⟩ := hX
  set Y := convexHull ℝ (insert y (S : Set E))
  have hY : PolytopeSet Y := ⟨insert y S, by rw [Finset.coe_insert]⟩
  have hyY : y ∈ Set.extremePoints ℝ Y := by
    by_contra hne
    have hsub : Set.extremePoints ℝ Y ⊆ (S : Set E) := by
      intro v hv
      rcases extremePoints_convexHull_subset hv with rfl | h
      · exact absurd hv hne
      · exact h
    have hyY : y ∈ Y := subset_convexHull ℝ _ (mem_insert y _)
    rw [← hY.convexHull_extremePoints] at hyY
    exact hy (convexHull_mono hsub hyY)
  have hface : IsFaceOf {y} Y := ⟨convex_singleton y, isExtreme_singleton.2 hyY⟩
  obtain ⟨ψ, hψ⟩ := hface.exists_eq_argmax hY (singleton_nonempty y)
  have hymax : ∀ z ∈ Y, ψ z ≤ ψ y := by
    have : y ∈ ({y} : Set E) := rfl
    rw [hψ] at this
    exact this.2
  refine ⟨ψ, fun x hx ↦ lt_of_le_of_ne (hymax x ?_) fun h ↦ hy ?_⟩
  · exact convexHull_mono (subset_insert y _) hx
  · have hxY : x ∈ Y := convexHull_mono (subset_insert y _) hx
    have : x ∈ ({y} : Set E) := by
      rw [hψ]
      exact ⟨hxY, fun z hz ↦ h ▸ hymax z hz⟩
    rwa [mem_singleton_iff.1 this] at hx

/-- The bipolar theorem, inner form: a polytope containing `0` is the set where every functional
of its polar is at most `1`. For `y ∉ X`, rescale the separating functional `ψ` to
`2 ψ / (max_X ψ + ψ y)`. -/
theorem PolytopeSet.mem_iff_forall_mem_polar (hX : PolytopeSet X) (h0 : (0 : E) ∈ X) {x : E} :
    x ∈ X ↔ ∀ ℓ ∈ polar X, ℓ x ≤ 1 := by
  refine ⟨fun hx ℓ hℓ ↦ hℓ x hx, fun h ↦ ?_⟩
  by_contra hx
  obtain ⟨ψ, hψ⟩ := hX.exists_dual_lt_of_notMem hx
  obtain ⟨v, hv, hmax⟩ := hX.exists_mem_extremePoints_forall_le ⟨0, h0⟩ ψ
  have hm0 : 0 ≤ ψ v := by simpa using hmax 0 h0
  have hmx : ψ v < ψ x := hψ v (extremePoints_subset hv)
  have hpos : 0 < ψ v + ψ x := by linarith
  have hmem : (2 / (ψ v + ψ x)) • ψ ∈ polar X := fun z hz ↦ by
    simp only [LinearMap.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_le_one hpos]
    linarith [hmax z hz]
  have h1 := h _ hmem
  simp only [LinearMap.smul_apply, smul_eq_mul] at h1
  rw [div_mul_eq_mul_div, div_le_one hpos] at h1
  linarith

/-- The bipolar theorem, bidual form: `X°° = ev(X)` for a polytope `X` containing `0`. -/
theorem PolytopeSet.polar_polar [FiniteDimensional ℝ E] (hX : PolytopeSet X) (h0 : (0 : E) ∈ X) :
    polar (polar X) = Module.evalEquiv ℝ E '' X := by
  ext Φ
  refine ⟨fun hΦ ↦ ⟨(Module.evalEquiv ℝ E).symm Φ, ?_, by simp⟩, ?_⟩
  · rw [hX.mem_iff_forall_mem_polar h0]
    intro ℓ hℓ
    have e : Φ ℓ = ℓ ((Module.evalEquiv ℝ E).symm Φ) := by
      conv_lhs => rw [← (Module.evalEquiv ℝ E).apply_symm_apply Φ]
      rw [Module.evalEquiv_apply, Module.Dual.eval_apply]
    exact e ▸ hΦ ℓ hℓ
  · rintro ⟨x, hx, rfl⟩ ℓ hℓ
    exact hℓ x hx

end Bipolar

end KalaiD5
