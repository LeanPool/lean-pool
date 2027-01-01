/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.AffineTransport
public import LeanPool.KalaiD5.Rigidity.Skeleton
public import LeanPool.KalaiD5.Rigidity.Stress

/-!
# Transport of frameworks under injective affine maps

Let `φ : E' →ᵃ[ℝ] E` be an affine map with linear part `L = φ.linear`, and let
`L_* = Finsupp.lmapDomain E ℝ φ ∘ₗ Finsupp.mapRange.linearMap L : (E' →₀ E') →ₗ[ℝ] (E →₀ E)`, so
that `(L_* f) (φ z) = L (f z)` when `φ` is injective. This is step (0) of the proof of
Whiteley's rigidity theorem, the reduction to `aff R = E`.

* (a) `barRow_map`, `rowspace_image_map`: `ρ_{φ e} = L_* ρ_e`, hence `Row(φ B) = L_* Row(B)`;
* (b) `stressSpace_image_map`: for injective `φ` the stress spaces of `B` and `φ B` are isomorphic;
* (c) `eqLoads_image`: `Eq(φ Y) = L_* Eq(Y)` for injective `φ`. Finiteness of `Y`
  and finite dimension are not needed: functionals on `E'` extend along the injective `L`
  (`LinearMap.exists_leftInverse_of_injective`);
* (d) `PolytopeSet.exists_apexChoice_twoSkeleton_image`: every apex choice on `φ '' R` comes from
  one on `R`, with `B_{φ R} = φ B_R`. The hypothesis `dim R ≥ 2` is not needed.

No finite-dimensionality is assumed and there is no topology.
-/

@[expose] public section

open Set

namespace KalaiD5

variable {E E' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']

/-! ### (a) Rows and rowspaces -/

/-- The row of the image bar is the pushforward of the row:
`ρ_{φ e} = L_* ρ_e`. -/
theorem barRow_map (φ : E' →ᵃ[ℝ] E) (e : Sym2 E') :
    barRow (e.map φ) =
      (Finsupp.lmapDomain E ℝ φ ∘ₗ Finsupp.mapRange.linearMap φ.linear) (barRow e) := by
  induction e using Sym2.ind with
  | _ x y =>
    rw [Sym2.map_mk, barRow_mk, barRow_mk]
    simp only [LinearMap.comp_apply, map_add, Finsupp.mapRange.linearMap_apply,
      Finsupp.mapRange_single, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    have h1 : φ.linear (x - y) = φ x - φ y := by simpa using φ.linear_apply_vsub x y
    have h2 : φ.linear (y - x) = φ y - φ x := by simpa using φ.linear_apply_vsub y x
    rw [h1, h2]

/-- `Row(φ B) = L_* Row(B)`. -/
theorem rowspace_image_map (φ : E' →ᵃ[ℝ] E) (B : Set (Sym2 E')) :
    rowspace (Sym2.map φ '' B) =
      (rowspace B).map (Finsupp.lmapDomain E ℝ φ ∘ₗ Finsupp.mapRange.linearMap φ.linear) := by
  rw [rowspace, rowspace, Submodule.map_span, image_image, image_image]
  simp only [barRow_map]

/-! ### Pushforward of loads -/

/-- The pushforward `L_*` is injective when `φ` is. -/
private theorem pushforward_injective (φ : E' →ᵃ[ℝ] E) (hφ : Function.Injective φ) :
    Function.Injective
      (Finsupp.lmapDomain E ℝ φ ∘ₗ Finsupp.mapRange.linearMap φ.linear) := by
  rw [LinearMap.coe_comp]
  exact (Finsupp.mapDomain_injective hφ).comp
    (Finsupp.mapRange_injective _ (map_zero _) (φ.linear_injective_iff.2 hφ))

/-! ### (b) Stress spaces -/

/-- For injective `φ`, `S(φ B) ≅ S(B)`, both identified with subspaces of
`ℝ^B ≅ ℝ^{φ B}` through `e ↦ φ e`. -/
theorem stressSpace_image_map (φ : E' →ᵃ[ℝ] E) (hφ : Function.Injective φ)
    (B : Set (Sym2 E')) : Nonempty (stressSpace (Sym2.map φ '' B) ≃ₗ[ℝ] stressSpace B) := by
  set L := Finsupp.lmapDomain E ℝ φ ∘ₗ Finsupp.mapRange.linearMap φ.linear with hL
  have hLinj : Function.Injective L := pushforward_injective φ hφ
  let σ : B ≃ Sym2.map φ '' B := Equiv.Set.image _ B (Sym2.map.injective hφ)
  let T : (B →₀ ℝ) ≃ₗ[ℝ] (Sym2.map φ '' B →₀ ℝ) := Finsupp.domLCongr σ
  have hT : ∀ ω, equilibriumMap (Sym2.map φ '' B) (T ω) = L (equilibriumMap B ω) := by
    intro ω
    induction ω using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg]
    | single e c =>
      simp only [T, Finsupp.domLCongr_single, equilibriumMap, Finsupp.linearCombination_single,
        map_smul]
      rw [← barRow_map]
      rfl
  have hmap : (stressSpace B).map (T : (B →₀ ℝ) →ₗ[ℝ] _) = stressSpace (Sym2.map φ '' B) := by
    ext ω
    simp only [Submodule.mem_map, stressSpace, LinearMap.mem_ker]
    constructor
    · rintro ⟨η, hη, rfl⟩
      change equilibriumMap (Sym2.map φ '' B) (T η) = 0
      rw [hT, hη, map_zero]
    · intro hω
      refine ⟨T.symm ω, ?_, T.apply_symm_apply ω⟩
      apply hLinj
      rw [← hT, T.apply_symm_apply, hω, map_zero]
  exact ⟨(LinearEquiv.ofSubmodules T _ _ hmap).symm⟩

/-! ### (c) Equilibrium loads -/

section Loads

variable (φ : E' →ᵃ[ℝ] E) (hφ : Function.Injective φ)

include hφ

/-- `(L_* f)(φ z) = L (f z)`. -/
private theorem pushforward_apply_map (f : E' →₀ E') (z : E') :
    (Finsupp.lmapDomain E ℝ φ ∘ₗ Finsupp.mapRange.linearMap φ.linear) f (φ z) =
      φ.linear (f z) := by
  simp only [LinearMap.comp_apply, Finsupp.lmapDomain_apply, Finsupp.mapRange.linearMap_apply]
  rw [Finsupp.mapDomain_apply_of_injective hφ]
  rfl

omit hφ in
/-- `L_* f` vanishes off the range of `φ`. -/
private theorem pushforward_apply_of_notMem (f : E' →₀ E') {y : E} (hy : y ∉ range φ) :
    (Finsupp.lmapDomain E ℝ φ ∘ₗ Finsupp.mapRange.linearMap φ.linear) f y = 0 := by
  simp only [LinearMap.comp_apply, Finsupp.lmapDomain_apply]
  exact Finsupp.mapDomain_of_notMem_range _ _ hy

/-- Sums against `L_* f` are sums against `f`. -/
private theorem pushforward_sum {M : Type*} [AddCommMonoid M] (f : E' →₀ E') (h : E → E → M)
    (h0 : ∀ y, h y 0 = 0) :
    ((Finsupp.lmapDomain E ℝ φ ∘ₗ Finsupp.mapRange.linearMap φ.linear) f).sum h =
      f.sum fun z v => h (φ z) (φ.linear v) := by
  simp only [LinearMap.comp_apply, Finsupp.lmapDomain_apply, Finsupp.mapRange.linearMap_apply]
  rw [Finsupp.sum_mapDomain_index_inj hφ, Finsupp.sum_mapRange_index (fun z ↦ h0 (φ z))]

/-- For a load of zero force, the moment of `L_* f` against `(α, γ)` is the moment of `f` against
`(α ∘ L, γ ∘ L)`. -/
private theorem pushforward_moment (f : E' →₀ E') (hf : f.sum (fun _ v => v) = 0)
    (α γ : Module.Dual ℝ E) :
    ((Finsupp.lmapDomain E ℝ φ ∘ₗ Finsupp.mapRange.linearMap φ.linear) f).sum
        (fun y v => α y * γ v - γ y * α v) =
      f.sum (fun z v => (α ∘ₗ φ.linear) z * (γ ∘ₗ φ.linear) v -
        (γ ∘ₗ φ.linear) z * (α ∘ₗ φ.linear) v) := by
  rw [pushforward_sum φ hφ f _ (fun y ↦ by simp)]
  let ψ : E' →ₗ[ℝ] ℝ := α (φ 0) • (γ ∘ₗ φ.linear) - γ (φ 0) • (α ∘ₗ φ.linear)
  have hdec : ∀ z, φ z = φ.linear z + φ 0 := fun z ↦ by
    have := φ.linear_apply_vsub z 0
    simp only [vsub_eq_sub, sub_zero] at this
    rw [this]; abel
  have hψ : f.sum (fun _ v => ψ v) = 0 := by
    rw [← map_finsuppSum ψ f (fun _ v => v), hf, map_zero]
  have h1 : ∀ z v, α (φ z) * γ (φ.linear v) - γ (φ z) * α (φ.linear v) =
      ((α ∘ₗ φ.linear) z * (γ ∘ₗ φ.linear) v - (γ ∘ₗ φ.linear) z * (α ∘ₗ φ.linear) v) +
        ψ v := fun z v ↦ by
    simp only [hdec z, map_add, LinearMap.comp_apply, ψ, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul]
    ring
  simp only [h1]
  rw [Finsupp.sum_add, hψ, add_zero]

omit hφ in
/-- `L_*` of a load is determined by `L_*` of the images under a left inverse: if `g` has values in
the range of `L` and vanishes off the range of `φ`, then `g = L_* f` for some `f`. -/
private theorem exists_pushforward_eq (hφ : Function.Injective φ) (g : E →₀ E)
    (hs : ∀ y, g y ≠ 0 → y ∈ range φ) (hv : ∀ y, g y ∈ Set.range φ.linear) :
    ∃ f : E' →₀ E', (Finsupp.lmapDomain E ℝ φ ∘ₗ Finsupp.mapRange.linearMap φ.linear) f = g := by
  obtain ⟨ℓ, hℓ⟩ := LinearMap.exists_leftInverse_of_injective φ.linear
    (LinearMap.ker_eq_bot.2 (φ.linear_injective_iff.2 hφ))
  refine ⟨Finsupp.comapDomain φ (Finsupp.mapRange.linearMap ℓ g) hφ.injOn, ?_⟩
  ext y
  by_cases hy : y ∈ range φ
  · obtain ⟨z, rfl⟩ := hy
    rw [pushforward_apply_map φ hφ]
    obtain ⟨w, hw⟩ := hv (φ z)
    have : ℓ (g (φ z)) = w := by rw [← hw]; exact LinearMap.congr_fun hℓ w
    simp [Finsupp.comapDomain_apply, this, hw]
  · rw [pushforward_apply_of_notMem φ _ hy]
    by_contra h
    exact hy (hs y (Ne.symm h))

/-- `L_*` carries `Eq(Y)` into `Eq(φ Y)` and reflects membership: `L_* f ∈ Eq(φ Y) ↔ f ∈ Eq(Y)`. -/
private theorem pushforward_mem_eqLoads_iff {Y : Set E'} (f : E' →₀ E') :
    (Finsupp.lmapDomain E ℝ φ ∘ₗ Finsupp.mapRange.linearMap φ.linear) f ∈ eqLoads (φ '' Y) ↔
      f ∈ eqLoads Y := by
  set L := Finsupp.lmapDomain E ℝ φ ∘ₗ Finsupp.mapRange.linearMap φ.linear with hL
  have hLinj : Function.Injective φ.linear := φ.linear_injective_iff.2 hφ
  have hforce : f.sum (fun _ v => v) = 0 ↔ (L f).sum (fun _ v => v) = 0 := by
    rw [hL, pushforward_sum φ hφ f (fun _ v => v) (fun _ ↦ rfl), ← map_finsuppSum, ←
      map_zero φ.linear]
    exact hLinj.eq_iff.symm
  have hsupp : ↑(L f).support ⊆ φ '' Y ↔ ↑f.support ⊆ Y := by
    constructor
    · intro h z hz
      have : φ z ∈ (L f).support := by
        rw [Finsupp.mem_support_iff, hL, pushforward_apply_map φ hφ]
        exact fun h0 ↦ (Finsupp.mem_support_iff.1 hz) (hLinj (by rw [h0, map_zero]))
      obtain ⟨z', hz', hzz⟩ := h this
      exact hφ hzz ▸ hz'
    · intro h y hy
      by_cases hyr : y ∈ range φ
      · obtain ⟨z, rfl⟩ := hyr
        refine ⟨z, h ?_, rfl⟩
        rw [Finset.mem_coe, Finsupp.mem_support_iff]
        intro h0
        rw [Finset.mem_coe, Finsupp.mem_support_iff, hL, pushforward_apply_map φ hφ, h0,
          map_zero] at hy
        exact hy rfl
      · rw [Finset.mem_coe, Finsupp.mem_support_iff, hL, pushforward_apply_of_notMem φ _ hyr] at hy
        exact absurd rfl hy
  have hspan : (∀ y, L f y ∈ vectorSpan ℝ (φ '' Y)) ↔ ∀ x, f x ∈ vectorSpan ℝ Y := by
    rw [← AffineMap.map_vectorSpan]
    constructor
    · intro h x
      have := h (φ x)
      rw [hL, pushforward_apply_map φ hφ] at this
      obtain ⟨w, hw, hwe⟩ := Submodule.mem_map.1 this
      rwa [← hLinj hwe]
    · intro h y
      by_cases hyr : y ∈ range φ
      · obtain ⟨z, rfl⟩ := hyr
        rw [hL, pushforward_apply_map φ hφ]
        exact Submodule.mem_map_of_mem (h z)
      · rw [hL, pushforward_apply_of_notMem φ _ hyr]
        exact zero_mem _
  have hmom : f.sum (fun _ v => v) = 0 →
      ((∀ α γ : Module.Dual ℝ E, (L f).sum (fun y v => α y * γ v - γ y * α v) = 0) ↔
        ∀ α γ : Module.Dual ℝ E', f.sum (fun x v => α x * γ v - γ x * α v) = 0) := by
    intro hf
    obtain ⟨ℓ, hℓ⟩ := LinearMap.exists_leftInverse_of_injective φ.linear
      (LinearMap.ker_eq_bot.2 hLinj)
    constructor
    · intro h α γ
      have := h (α ∘ₗ ℓ) (γ ∘ₗ ℓ)
      rw [hL, pushforward_moment φ hφ f hf] at this
      simpa [LinearMap.comp_assoc, hℓ] using this
    · intro h α γ
      rw [hL, pushforward_moment φ hφ f hf]
      exact h _ _
  rw [mem_eqLoads_iff, mem_eqLoads_iff, hsupp, hspan]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, hforce.2 h3, (hmom (hforce.2 h3)).1 h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, hforce.1 h3, (hmom h3).2 h4⟩

end Loads

/-- `Eq(φ Y) = L_* Eq(Y)` for an injective affine map `φ`, with no
finiteness assumption on `Y`. -/
theorem eqLoads_image (φ : E' →ᵃ[ℝ] E) (hφ : Function.Injective φ) (Y : Set E') :
    eqLoads (φ '' Y) =
      (eqLoads Y).map (Finsupp.lmapDomain E ℝ φ ∘ₗ Finsupp.mapRange.linearMap φ.linear) := by
  ext g
  constructor
  · intro hg
    obtain ⟨hs, hv, -, -⟩ := mem_eqLoads_iff.1 hg
    have hsr : ∀ y, g y ≠ 0 → y ∈ range φ := fun y hy ↦ by
      obtain ⟨z, -, rfl⟩ := hs (Finsupp.mem_support_iff.2 hy)
      exact mem_range_self z
    have hvr : ∀ y, g y ∈ Set.range φ.linear := fun y ↦ by
      have := hv y
      rw [← AffineMap.map_vectorSpan] at this
      obtain ⟨w, -, hw⟩ := Submodule.mem_map.1 this
      exact ⟨w, hw⟩
    obtain ⟨f, rfl⟩ := exists_pushforward_eq φ hφ g hsr hvr
    exact ⟨f, (pushforward_mem_eqLoads_iff φ hφ f).1 hg, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact (pushforward_mem_eqLoads_iff φ hφ f).2 hf

/-! ### (d) Apex choices -/

/-- Let `φ` be an injective affine map and `a` an apex choice on `φ '' R`.
Then there is an apex choice `a'` on `R`, `a'.apex C = φ⁻¹ (a.apex (φ '' C))`, such that
`B_{φ R} = φ B_R`. This is the form used in step (0) of Whiteley's rigidity theorem. The polytope
hypothesis `_hR` is not used (it is kept so that the statement matches its consumer). -/
theorem PolytopeSet.exists_apexChoice_twoSkeleton_image {R : Set E'} (_hR : PolytopeSet R)
    (φ : E' →ᵃ[ℝ] E) (hφ : Function.Injective φ) (a : ApexChoice (φ '' R)) :
    ∃ a' : ApexChoice R, twoSkeleton (φ '' R) a = Sym2.map φ '' twoSkeleton R a' := by
  classical
  obtain ⟨img, himg, hrank⟩ : ∃ img : Face R → Face (φ '' R),
      (∀ C, ((img C : Face (φ '' R)) : Set E) = φ '' (C : Set E')) ∧ ∀ C, (img C).rank = C.rank :=
    ⟨fun C ↦ ⟨φ '' (C : Set E'), (isFaceOf_image_iff_of_injective φ hφ).2 C.isFaceOf⟩,
      fun _ ↦ rfl, fun C ↦ Face.rank_image_of_injective φ hφ C _⟩
  have hsurj : ∀ C' : Face (φ '' R), ∃ C : Face R, img C = C' := fun C' ↦ by
    obtain ⟨h0, h1⟩ := IsFaceOf.preimage_of_injective φ hφ C'.isFaceOf
    exact ⟨⟨φ ⁻¹' (C' : Set E), h0⟩, SetLike.coe_injective ((himg _).trans h1)⟩
  have hapex : ∀ C : Face R, C.rank = 3 → φ (Function.invFun φ (a.apex (img C))) =
      a.apex (img C) ∧ Function.invFun φ (a.apex (img C)) ∈ Set.extremePoints ℝ (C : Set E') := by
    intro C hC
    have h := a.apex_mem (img C) ((hrank C).trans hC)
    rw [himg, extremePoints_image_of_injective φ hφ] at h
    obtain ⟨x0, hx0, hx0e⟩ := h
    rw [← hx0e, Function.leftInverse_invFun hφ x0]
    exact ⟨rfl, hx0⟩
  refine ⟨⟨fun C ↦ Function.invFun φ (a.apex (img C)), fun C hC ↦ (hapex C hC).2⟩, ?_⟩
  ext e
  constructor
  · rintro ⟨x, y, rfl, h | ⟨C', hC'3, rfl, hy, hyx, hne⟩⟩
    · have hmem : ∀ {p q : E}, IsEdge (φ '' R) p q → p ∈ φ '' R := fun ⟨G, _, hG⟩ ↦
        G.isFaceOf.isExtreme.subset (by
          change _ ∈ (G : Set E)
          rw [hG]; exact left_mem_segment ℝ _ _)
      obtain ⟨x0, -, rfl⟩ := hmem h
      obtain ⟨y0, -, rfl⟩ := hmem h.symm
      exact ⟨s(x0, y0), ⟨x0, y0, rfl, Or.inl ((isEdge_image_iff_of_injective φ hφ).1 h)⟩, rfl⟩
    · obtain ⟨C, rfl⟩ := hsurj C'
      have hC3 : C.rank = 3 := (hrank C).symm.trans hC'3
      obtain ⟨h1, h2⟩ := hapex C hC3
      rw [himg, extremePoints_image_of_injective φ hφ] at hy
      obtain ⟨y0, hy0, rfl⟩ := hy
      refine ⟨s(Function.invFun φ (a.apex (img C)), y0), ⟨_, y0, rfl,
        Or.inr ⟨C, hC3, rfl, hy0, fun h ↦ hyx ?_, fun h ↦ hne ?_⟩⟩, ?_⟩
      · rw [h, h1]
      · rw [← h1]; exact (isEdge_image_iff_of_injective φ hφ).2 h
      · rw [Sym2.map_mk, h1]
  · rintro ⟨_, ⟨x0, y0, rfl, h | ⟨C, hC3, rfl, hy0, hyx0, hne0⟩⟩, rfl⟩
    · exact ⟨φ x0, φ y0, rfl, Or.inl ((isEdge_image_iff_of_injective φ hφ).2 h)⟩
    · obtain ⟨h1, h2⟩ := hapex C hC3
      refine ⟨_, φ y0, (Sym2.map_mk _ _ _).trans (by rw [h1]), Or.inr ⟨img C,
        (hrank C).trans hC3, rfl, ?_, fun h ↦ hyx0 (hφ ?_), fun h ↦ hne0 ?_⟩⟩
      · rw [himg, extremePoints_image_of_injective φ hφ]
        exact mem_image_of_mem φ hy0
      · rw [h1]; exact h
      · rw [← h1] at h; exact (isEdge_image_iff_of_injective φ hφ).1 h

end KalaiD5
