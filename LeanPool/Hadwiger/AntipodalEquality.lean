/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/

/- Lean Pool moved this file from lean-hadwiger and ported it to its pinned Mathlib. -/
module

public import LeanPool.Hadwiger.AntipodalFacet
public import LeanPool.Hadwiger.Cube

/-!
# Danzer–Grünbaum equality case

At the packing bound, two opposite facets contain all the antipodal vertices.
Induction in the facet's direction space makes the hull a prism over an affine cube.
-/

open Set ConvexGeom
open scoped ENNReal Pointwise Topology

namespace Hadwiger

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem isAntipodal_vadd {S : Set E} (hS : IsAntipodal S) (z : E) :
    IsAntipodal (z +ᵥ S) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
  have hn : x ≠ y := fun h => hxy (congrArg (z +ᵥ ·) h)
  obtain ⟨ℓ, hlt, hRange⟩ := hS x hx y hy hn
  refine ⟨ℓ, ?_, ?_⟩
  · simpa only [vadd_eq_add, map_add, add_lt_add_iff_left] using hlt
  · rintro _ ⟨w, hw, rfl⟩
    simpa only [vadd_eq_add, map_add, add_le_add_iff_left] using hRange w hw

omit [InnerProductSpace ℝ E] in
private theorem neg_vadd_set (z : E) (B : Set E) : -(z +ᵥ B) = (-z) +ᵥ (-B) := by
  simp only [← Set.image_neg_eq_neg, ← Set.image_vadd, Set.image_image,
    vadd_eq_add, neg_add]

private theorem zero_mem_interior_of_neg_eq {B : Set E} (hConv : Convex ℝ B)
    (hInt : (interior B).Nonempty) (hNeg : -B = B) : (0 : E) ∈ interior B := by
  obtain ⟨x, hx⟩ := hInt
  have hImg : (fun y : E => -y) '' interior B = interior B := by
    change (Homeomorph.neg E) '' interior B = _
    rw [(Homeomorph.neg E).image_interior]
    change interior ((fun y : E => -y) '' B) = _
    rw [Set.image_neg_eq_neg, hNeg]
  have hnx : -x ∈ interior B := hImg ▸ ⟨x, hx, rfl⟩
  have hmid := hConv.interior (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) hx hnx
    (by norm_num) (by norm_num) (by norm_num)
  simpa only [smul_neg, add_neg_cancel] using hmid

private noncomputable def splitCube (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin n)) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + 1) => ℝ)).toLinearEquiv ≪≫ₗ
    LinearEquiv.piCongrLeft ℝ (fun _ : Option (Fin n) => ℝ) (finSuccEquiv n) ≪≫ₗ
    LinearEquiv.piOptionEquivProd ℝ ≪≫ₗ
    (LinearEquiv.refl ℝ ℝ).prodCongr
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toLinearEquiv

private theorem image_splitCube (n : ℕ) :
    splitCube n '' (unitCube (n + 1) : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      Icc (-1 : ℝ) 1 ×ˢ (unitCube n : Set (EuclideanSpace ℝ (Fin n))) := by
  ext z
  have hInv : z ∈ splitCube n '' (unitCube (n + 1) : Set (EuclideanSpace ℝ (Fin (n + 1)))) ↔
      (splitCube n).symm z ∈ unitCube (n + 1) := by
    nth_rw 1 [← (splitCube n).apply_symm_apply z]
    exact (splitCube n).injective.mem_set_image
  rw [hInv]
  change ((splitCube n).symm z ∈ unitCube (n + 1)) ↔
    z.1 ∈ Icc (-1 : ℝ) 1 ∧ z.2 ∈ unitCube n
  rw [mem_unitCube_iff, mem_unitCube_iff, mem_Icc]
  have hCoord (i : Fin (n + 1)) : (splitCube n).symm z i =
      Option.casesOn (finSuccEquiv n i) z.1 (fun j => z.2 j) := rfl
  simp_rw [hCoord]
  constructor
  · intro h
    exact ⟨by simpa only [finSuccEquiv_zero] using h 0,
      fun i => by simpa only [finSuccEquiv_succ] using h i.succ⟩
  · rintro ⟨h₀, h⟩ i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [finSuccEquiv_zero] using h₀
    · simpa only [finSuccEquiv_succ] using h j

private theorem neg_unitCube (n : ℕ) :
    -(unitCube n : Set (EuclideanSpace ℝ (Fin n))) = unitCube n := by
  ext x
  change -x ∈ unitCube n ↔ x ∈ unitCube n
  simp only [mem_unitCube_iff]
  constructor <;> intro hx i <;> have h := hx i <;>
    change -1 ≤ -(x i) ∧ -(x i) ≤ 1 at * <;> constructor <;> linarith

private theorem affine_cube_of_prism {n : ℕ} {B : Set E} {ℓ : E →L[ℝ] ℝ}
    {p : E} (hp : ℓ p = 1) {F : Set E}
    (hFHeight : ∀ x ∈ F, ℓ x = 1) (hHull : B = convexHull ℝ (F ∪ -F))
    (f : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] ℓ.toLinearMap.ker)
    (hf : f '' (unitCube n : Set (EuclideanSpace ℝ (Fin n))) = facetProjection ℓ p hp '' F) :
    ∃ g : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵃ[ℝ] E,
      g '' (unitCube (n + 1) : Set (EuclideanSpace ℝ (Fin (n + 1)))) = B := by
  let c := p + (f 0 : E)
  have hc : ℓ c = 1 := by
    have hz : ℓ (f 0 : E) = 0 := (f 0).property
    rw [show c = p + (f 0 : E) from rfl, map_add, hp, hz, add_zero]
  let L := heightLinearEquiv ℓ c hc
  let C := (unitCube n : Set (EuclideanSpace ℝ (Fin n)))
  let D := f.linear '' C
  have hDNeg : -D = D := by
    change -(f.linear '' C) = f.linear '' C
    rw [← Set.image_neg, neg_unitCube]
  have hP (x : E) (hx : ℓ x = 1) : p + (facetProjection ℓ p hp x : E) = x := by
    rw [facetProjection_coe, hx, one_smul]
    abel
  have hF : F = L '' (({1} : Set ℝ) ×ˢ D) := by
    ext x
    constructor
    · intro hx
      have hy : facetProjection ℓ p hp x ∈ f '' C := hf.symm ▸ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, he⟩ := hy
      refine ⟨(1, f.linear y), ⟨rfl, ⟨y, hy, rfl⟩⟩, ?_⟩
      rw [heightLinearEquiv_apply, one_smul]
      have hFy := f.map_vadd (0 : EuclideanSpace ℝ (Fin n)) y
      simp only [vadd_eq_add, add_zero] at hFy
      rw [← hP x (hFHeight x hx), ← he, hFy]
      change p + (f 0 : E) + (f.linear y : E) = p + ((f.linear y + f 0 : ℓ.toLinearMap.ker) : E)
      rw [Submodule.coe_add]
      abel
    · rintro ⟨⟨t, w⟩, ⟨ht : t = 1, hw⟩, rfl⟩
      subst t
      obtain ⟨y, hy, hwy⟩ := hw
      change f.linear y = w at hwy
      subst w
      have hyF : f y ∈ facetProjection ℓ p hp '' F := hf ▸ ⟨y, hy, rfl⟩
      obtain ⟨z, hz, hzEq⟩ := hyF
      convert hz using 1
      rw [heightLinearEquiv_apply, one_smul, ← hP z (hFHeight z hz), hzEq]
      have hFy := f.map_vadd (0 : EuclideanSpace ℝ (Fin n)) y
      simp only [vadd_eq_add, add_zero] at hFy
      rw [hFy]
      change p + (f 0 : E) + (f.linear y : E) = p + ((f.linear y + f 0 : ℓ.toLinearMap.ker) : E)
      rw [Submodule.coe_add]
      abel
  have hFN : -F = L '' (({-1} : Set ℝ) ×ˢ D) := by
    rw [hF, ← Set.image_neg]
    congr 1
    ext z
    constructor
    · intro hz
      have hz' : -z.1 = 1 ∧ -z.2 ∈ D := hz
      exact ⟨neg_eq_iff_eq_neg.mp hz'.1, hDNeg ▸ hz'.2⟩
    · rintro ⟨hz : z.1 = -1, hw⟩
      change -z.1 = 1 ∧ -z.2 ∈ D
      exact ⟨by rw [hz, neg_neg], Set.mem_neg.mp (hDNeg.symm ▸ hw)⟩
  have hBox : B = L '' (Icc (-1 : ℝ) 1 ×ˢ D) := by
    have hDConv : Convex ℝ D := (unitCube n).convex.linear_image f.linear.toLinearMap
    have hBoxConv : Convex ℝ (L '' (Icc (-1 : ℝ) 1 ×ˢ D)) :=
      ((convex_Icc _ _).prod hDConv).linear_image L.toLinearMap
    apply subset_antisymm
    · rw [hHull]
      apply convexHull_min _ hBoxConv
      rw [hFN, hF]
      exact union_subset
        (image_mono (Set.prod_mono (singleton_subset_iff.mpr (by norm_num)) Subset.rfl))
        (image_mono (Set.prod_mono (singleton_subset_iff.mpr (by norm_num)) Subset.rfl))
    · rintro _ ⟨⟨t, w⟩, ⟨ht, hw⟩, rfl⟩
      have h₁ : L (1, w) ∈ B := by
        rw [hHull]
        exact subset_convexHull ℝ _ (Or.inl (hF.symm ▸ ⟨(1, w), ⟨rfl, hw⟩, rfl⟩))
      have h₂ : L (-1, w) ∈ B := by
        rw [hHull]
        exact subset_convexHull ℝ _ (Or.inr (hFN.symm ▸ ⟨(-1, w), ⟨rfl, hw⟩, rfl⟩))
      have hBConv : Convex ℝ B := hHull ▸ convex_convexHull ℝ _
      let a := (1 + t) / 2
      let b := (1 - t) / 2
      have ha : 0 ≤ a := by dsimp [a]; linarith [ht.1]
      have hb : 0 ≤ b := by dsimp [b]; linarith [ht.2]
      have hsum : a + b = 1 := by dsimp [a, b]; ring
      have hEq : a • ((1 : ℝ), w) + b • ((-1 : ℝ), w) = (t, w) := by
        apply Prod.ext
        · change a * 1 + b * (-1) = t
          dsimp [a, b]
          ring
        · change a • w + b • w = w
          rw [← add_smul, hsum, one_smul]
      have hMem := hBConv h₁ h₂ ha hb hsum
      rwa [← L.map_smul, ← L.map_smul, ← L.map_add, hEq] at hMem
  let e := (splitCube n).trans ((LinearEquiv.refl ℝ ℝ).prodCongr f.linear)
  refine ⟨(e.trans L).toAffineEquiv, ?_⟩
  change (fun x => L (e x)) '' _ = B
  rw [← Set.image_image]
  have he : e '' (unitCube (n + 1) : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      Icc (-1 : ℝ) 1 ×ˢ D := by
    change (fun x => ((LinearEquiv.refl ℝ ℝ).prodCongr f.linear) (splitCube n x)) '' _ = _
    rw [← Set.image_image, image_splitCube]
    ext z
    constructor
    · rintro ⟨⟨t, w⟩, ⟨ht, hw⟩, rfl⟩
      exact ⟨ht, ⟨w, hw, rfl⟩⟩
    · obtain ⟨t, y⟩ := z
      rintro ⟨ht, w, hw, heq⟩
      exact ⟨(t, w), ⟨ht, hw⟩, Prod.ext rfl heq⟩
  rw [he, hBox]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem exists_facet_normal [Nontrivial E] {S : Finset E}
    (h0 : (0 : E) ∈ interior (convexHull ℝ (S : Set E))) :
    (facetNormals S).Nonempty := by
  by_contra hn
  have he := Finset.not_nonempty_iff_eq_empty.mp hn
  have hU : convexHull ℝ (S : Set E) = (Set.univ : Set E) := by
    rw [weyl_minkowski_halfspaces h0, he]
    simp
  exact NoncompactSpace.noncompact_univ (hU ▸ S.finite_toSet.isCompact_convexHull ℝ)

private theorem centered_antipodal_facet_step [Nontrivial E] {n : ℕ}
    (hDim : Module.finrank ℝ E = n + 1) {S : Finset E}
    (hS : IsAntipodal (S : Set E)) (hCard : S.card = 2 ^ Module.finrank ℝ E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (S : Set E)))
    (hNeg : -(convexHull ℝ (S : Set E)) = convexHull ℝ (S : Set E))
    (ih : ∀ (H : Submodule ℝ E), Module.finrank ℝ H = n →
      ∀ T : Finset H, IsAntipodal (T : Set H) → T.card = 2 ^ Module.finrank ℝ H →
      (interior (convexHull ℝ (T : Set H))).Nonempty →
      ∃ f : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] H,
        f '' (unitCube n : Set (EuclideanSpace ℝ (Fin n))) = convexHull ℝ (T : Set H)) :
    ∃ f : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵃ[ℝ] E,
      f '' (unitCube (n + 1) : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
        convexHull ℝ (S : Set E) := by
  classical
  let B := convexHull ℝ (S : Set E)
  obtain ⟨u, hu⟩ := exists_facet_normal h0
  let ℓ := innerSL ℝ u
  let F : Set E := {x ∈ B | ℓ x = 1}
  let G : Set E := {x ∈ B | (-ℓ) x = 1}
  have hFHeight : ∀ x ∈ F, ℓ x = 1 := fun _ hx => hx.2
  obtain ⟨q, _, hq⟩ := facetNormals_irredundant hu
  have hq' : 1 < ℓ q := by
    change 1 < inner ℝ u q
    rwa [real_inner_comm]
  let p := (ℓ q)⁻¹ • q
  have hp : ℓ p = 1 := by
    dsimp [p]
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ (ne_of_gt (zero_lt_one.trans hq'))]
  have hBound : ∀ x ∈ B, ℓ x ≤ 1 := by
    intro x hx
    change x ∈ convexHull ℝ (S : Set E) at hx
    rw [weyl_minkowski_halfspaces h0] at hx
    change ∀ v ∈ facetNormals S, inner ℝ x v ≤ 1 at hx
    change inner ℝ u x ≤ 1
    rw [real_inner_comm]
    exact hx u hu
  have hSpan : (affineSpan ℝ F : Set E) = {x | ℓ x = 1} := by
    have hF : F = polytopeFacet S u := by ext x; simp [F, B, polytopeFacet, ℓ, real_inner_comm]
    rw [hF, affineSpan_polytopeFacet hu]
    ext x
    simp [ℓ, real_inner_comm]
  obtain ⟨T, _, hFT, hT, hTInt, hTCard, hACard⟩ :=
    antipodal_facet_projection hS hCard ⟨0, h0⟩ hp hBound hSpan
  have hHDim : Module.finrank ℝ ℓ.toLinearMap.ker = n := by
    have hh := finrank_ker_add_one ℓ p hp
    omega
  obtain ⟨f, hf⟩ := ih _ hHDim T hT hTCard hTInt
  have hNegB : -B = B := hNeg
  have hG : G = -F := by
    ext x
    change (x ∈ B ∧ (-ℓ) x = 1) ↔ (-x ∈ B ∧ ℓ (-x) = 1)
    have hMem : -x ∈ B ↔ x ∈ B := by
      simpa only [hNegB] using (Set.neg_mem_neg (a := x) (s := B))
    rw [hMem, map_neg, neg_apply]
  have hp' : (-ℓ) (-p) = 1 := by rw [neg_apply, map_neg, hp, neg_neg]
  have hBound' : ∀ x ∈ B, (-ℓ) x ≤ 1 := by
    intro x hx
    have hnx : -x ∈ B := by
      simpa only [hNegB] using (Set.neg_mem_neg.mpr hx)
    simpa only [map_neg, neg_apply] using hBound (-x) hnx
  have hSpan' : (affineSpan ℝ G : Set E) = {x | (-ℓ) x = 1} := by
    rw [hG, ← Set.image_neg_eq_neg]
    change (affineSpan ℝ ((-LinearMap.id : E →ₗ[ℝ] E).toAffineMap '' F) : Set E) = _
    rw [← AffineSubspace.map_span, AffineSubspace.coe_map, hSpan]
    change (fun x : E => -x) '' {x | ℓ x = 1} = _
    rw [Set.image_neg_eq_neg]
    ext x
    simp only [Set.mem_neg, Set.mem_ofPred_eq, map_neg, neg_apply]
  obtain ⟨U, _, _, _, _, hUCard, hCCard⟩ :=
    antipodal_facet_projection hS hCard ⟨0, h0⟩ hp' hBound' hSpan'
  let A := S.filter fun x => ℓ x = 1
  let C := S.filter fun x => (-ℓ) x = 1
  have hHDim' : Module.finrank ℝ (-ℓ).toLinearMap.ker = n := by
    have hh := finrank_ker_add_one (-ℓ) (-p) hp'
    omega
  have hCardA : A.card = 2 ^ n := by rw [show A.card = T.card from hACard, hTCard, hHDim]
  have hCardC : C.card = 2 ^ n := by rw [show C.card = U.card from hCCard, hUCard, hHDim']
  have hDisj : Disjoint A C := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    have hxp := (Finset.mem_filter.mp hx).2
    have hxn := (Finset.mem_filter.mp hy).2
    rw [neg_apply, hxp] at hxn
    norm_num at hxn
  have hUnion : A ∪ C = S := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    · rw [Finset.card_union_of_disjoint hDisj, hCardA, hCardC, hCard, hDim, pow_succ]
      omega
  have hHull : B = convexHull ℝ (F ∪ -F) := by
    rw [← hG]
    apply subset_antisymm
    · apply convexHull_min _ (convex_convexHull ℝ _)
      intro x hx
      change x ∈ S at hx
      rw [← hUnion, Finset.mem_union] at hx
      apply subset_convexHull ℝ _
      rcases hx with hx | hx
      · obtain ⟨hxS, hheight⟩ := Finset.mem_filter.mp hx
        exact Or.inl ⟨subset_convexHull ℝ _ hxS, hheight⟩
      · obtain ⟨hxS, hheight⟩ := Finset.mem_filter.mp hx
        exact Or.inr ⟨subset_convexHull ℝ _ hxS, hheight⟩
    · exact convexHull_min (union_subset (fun _ hx => hx.1) (fun _ hx => hx.1))
        (convex_convexHull ℝ _)
  exact affine_cube_of_prism hp hFHeight hHull f (hf.trans hFT.symm)

/-- Danzer–Grünbaum equality for a full-dimensional finite antipodal configuration. -/
public theorem antipodal_hull_eq_affineImage_cube (n : ℕ) (E : Type u)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hDim : Module.finrank ℝ E = n)
    (S : Finset E) (hS : IsAntipodal (S : Set E)) (hCard : S.card = 2 ^ n)
    (hInt : (interior (convexHull ℝ (S : Set E))).Nonempty) :
    ∃ f : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] E,
      f '' (unitCube n : Set (EuclideanSpace ℝ (Fin n))) = convexHull ℝ (S : Set E) := by
  induction n generalizing E with
  | zero =>
    have : Subsingleton E := Module.finrank_zero_iff.mp hDim
    let e := LinearEquiv.ofFinrankEq (R := ℝ) (EuclideanSpace ℝ (Fin 0)) E
      (by rw [finrank_euclideanSpace, Fintype.card_fin, hDim])
    let f := e.toAffineEquiv
    obtain ⟨z, hz⟩ := hInt
    refine ⟨f, Set.ext fun x => ⟨fun _ => ?_, fun _ => ?_⟩⟩
    · rw [Subsingleton.elim x z]
      exact interior_subset hz
    · exact ⟨0, interior_subset (zero_mem_interior_unitCube 0), Subsingleton.elim _ _⟩
  | succ n ih =>
    have : Nontrivial E := by
      by_contra! h
      have hzero := (Module.finrank_zero_iff (R := ℝ) (M := E)).mpr h
      omega
    let B := convexHull ℝ (S : Set E)
    obtain ⟨v, hv⟩ := hS.exists_neg_hull_eq_vadd (hDim.symm ▸ hCard) hInt
    let z := (1 / 2 : ℝ) • v
    let S' := S.map (Equiv.addLeft z).toEmbedding
    have hS' : (S' : Set E) = z +ᵥ (S : Set E) := by
      rw [Finset.coe_map]
      change (fun x : E => z +ᵥ x) '' (S : Set E) = _
      exact Set.image_vadd
    have hB' : convexHull ℝ (S' : Set E) = z +ᵥ B := by
      rw [hS', convexHull_vadd]
    have hInt' : (interior (convexHull ℝ (S' : Set E))).Nonempty := by
      rw [hB', interior_vadd]
      exact hInt.vadd_set
    have hNeg' : -(convexHull ℝ (S' : Set E)) = convexHull ℝ (S' : Set E) := by
      rw [hB', neg_vadd_set, hv, ← add_vadd]
      congr 1
      dsimp [z]
      module
    have h0 := zero_mem_interior_of_neg_eq (convex_convexHull ℝ _) hInt' hNeg'
    have hCard' : S'.card = 2 ^ Module.finrank ℝ E := by
      rw [Finset.card_map, hCard, hDim]
    have hAnti' : IsAntipodal (S' : Set E) := hS' ▸ isAntipodal_vadd hS z
    obtain ⟨f, hf⟩ := centered_antipodal_facet_step hDim hAnti' hCard' h0 hNeg' (by
      intro H hH T hT hTC hTI
      let : MeasurableSpace H := borel H
      let : BorelSpace H := ⟨rfl⟩
      exact ih H hH T hT (hH ▸ hTC) hTI)
    refine ⟨f.trans (AffineEquiv.constVAdd ℝ E (-z)), ?_⟩
    change (fun x => -z +ᵥ f x) '' _ = _
    rw [← Set.image_image, hf, hB']
    change -z +ᵥ (z +ᵥ B) = B
    rw [← add_vadd, neg_add_cancel, zero_vadd]

end Hadwiger
