/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Recognition.DependencySplit
public import LeanPool.KalaiD5.Recognition.FullJoin
public import LeanPool.KalaiD5.Recognition.Factor
public import LeanPool.KalaiD5.Recognition.FullProductsStrict

/-!
# Full facets with a centred segment summand, and full facets of type `Δ₃ × I`

Let `P` be a full-dimensional polytope centred at `0` and `F` a full facet of `P` with
`F = A₀ + [-u, u]`, where `A₀ ⊆ V` and `V ⊓ ℝ ∙ u = ⊥`.
* (a) `CentralAt.eq_convexHull_union_neg_add_segment_of_isFullFacet`: `P = conv (A₀ ∪ -A₀) + [-u,
u]`
  and `V`, `ℝ ∙ u` are complementary. Since `P = conv (F ∪ -F)` for a full facet `F`, and
  `(A₀ + I) ∪ (-A₀ + I) = (A₀ ∪ -A₀) + I` for `I = [-u, u] = -I`; the convex hull of a sum is the
  sum of the hulls. Then `P ⊆ V + ℝ u`, and `0` is a core point, so `V ⊔ ℝ ∙ u = ⊤`.
* (b) `CentralAt.hanner_of_isFullFacet_eq_add_segment`: in dimension five, if `A₀` is a polytope,
  `u ≠ 0` and `s(P) = 243`, then `P` is Hanner, by `CentralAt.hanner_of_factor_of_isCompl`
 with the sum alternative, `V ≠ ⊥` because otherwise `ℝ ∙ u = ⊤`.

`CentralAt.hanner_of_isFullFacet_combEquiv_three_one`: a full
facet `F` of type `Δ₃ × Δ₁` at `s(P) = 243` makes `P` Hanner. The dimension five is derived from the
type (`dim F = 4`). The proof runs as follows: `s(F - F) = 243 - 2 · 45 = 153`
(`CentralAt.faceCount_of_isFullFacet`); intrinsic coordinates `F = T '' F'` with core point `0`
(`PolytopeSet.exists_injective_core_preimage`); the two facet groups are endpoint zero sets
(`PolytopeSet.exists_zeroSet_eq_range_of_faceCount_sub_self_eq`);
the split `F' = (F' ∩ X) + (m +ᵥ [-v, v])`, with `F' ∩ X` a
polytope as the image of `F'` under `Submodule.projection` (`image_projection_add`); the transport
back to `E`, where the facet functional vanishes on the range of `T.linear` (private
`exists_eq_add_segment_of_eq_inter_add_inter`); and (b).
-/

@[expose] public section

open Set Module Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The centred segment `[-u, u]` is symmetric. -/
private theorem neg_segment_neg_self (u : E) : -segment ℝ (-u) u = segment ℝ (-u) u := by
  have := image_segment ℝ (-(LinearMap.id : E →ₗ[ℝ] E)).toAffineMap (-u) u
  simp only [LinearMap.coe_toAffineMap, LinearMap.neg_apply, LinearMap.id_apply, neg_neg] at this
  rw [← image_neg_eq_neg]
  exact this.trans (segment_symm ℝ u (-u))

/-- `(A₀ + I) ∪ -(A₀ + I) = (A₀ ∪ -A₀) + I` for the centred segment `I = [-u, u]`. -/
private theorem union_neg_add_segment (A₀ : Set E) (u : E) :
    (A₀ + segment ℝ (-u) u) ∪ -(A₀ + segment ℝ (-u) u) = (A₀ ∪ -A₀) + segment ℝ (-u) u := by
  rw [neg_add, neg_segment_neg_self, Set.union_add]

/-- The centred segment `[-u, u]` lies in the line `ℝ ∙ u`. -/
private theorem segment_subset_span_singleton (u : E) :
    segment ℝ (-u) u ⊆ ((ℝ ∙ u : Submodule ℝ E) : Set E) := fun _ hs ↦
  (Submodule.convex _).segment_subset (Submodule.neg_mem _ (Submodule.mem_span_singleton_self u))
    (Submodule.mem_span_singleton_self u) hs

/-- **A full facet with a centred segment summand, part (a)**. If a full facet of a centred polytope
`P` is `A₀ + [-u, u]` with `A₀ ⊆ V` and `V ∩ ℝ u = 0`, then `P = conv (A₀ ∪ -A₀) + [-u, u]` and `V`,
`ℝ ∙ u` are complementary. -/
theorem CentralAt.eq_convexHull_union_neg_add_segment_of_isFullFacet [FiniteDimensional ℝ E]
    {P : Set E} (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P) {F : Face P}
    (hF : IsFullFacet F) {V : Submodule ℝ E} {A₀ : Set E} {u : E} (hA₀V : A₀ ⊆ (V : Set E))
    (hVu : Disjoint V (ℝ ∙ u)) (hFA : (F : Set E) = A₀ + segment ℝ (-u) u) :
    P = convexHull ℝ (A₀ ∪ -A₀) + segment ℝ (-u) u ∧ IsCompl V (ℝ ∙ u) := by
  have hP' : P = convexHull ℝ ((F : Set E) ∪ -(F : Set E)) :=
    hc.eq_convexHull_union_neg_of_extremePoints_subset hP F.isFaceOf.isExtreme.1 hF.2
  have hsum : P = convexHull ℝ (A₀ ∪ -A₀) + segment ℝ (-u) u := by
    rw [hP', hFA, union_neg_add_segment, convexHull_add, (convex_segment (-u) u).convexHull_eq]
  refine ⟨hsum, hVu, ?_⟩
  rw [codisjoint_iff, eq_top_iff]
  intro x _
  obtain ⟨t, ht, htx⟩ := hc.core_zero hP hfull x
  have hmem : t • x ∈ V ⊔ ℝ ∙ u := by
    rw [hsum] at htx
    obtain ⟨a, ha, s, hs, hxs⟩ := htx
    have haV : a ∈ V := (Submodule.span_le.2 hA₀V) (convexHull_union_neg_subset_span A₀ ha)
    rw [← hxs]
    exact Submodule.add_mem _ (Submodule.mem_sup_left haV)
      (Submodule.mem_sup_right (segment_subset_span_singleton u hs))
  have := Submodule.smul_mem _ t⁻¹ hmem
  rwa [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at this

/-- **A full facet with a centred segment summand, part (b)**. In dimension five, if moreover `A₀`
is a polytope, `u ≠ 0` and `s(P) = 243`, then `P` is a Hanner polytope. -/
theorem CentralAt.hanner_of_isFullFacet_eq_add_segment [FiniteDimensional ℝ E]
    {P : Set E} (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P) {F : Face P}
    (hF : IsFullFacet F) {V : Submodule ℝ E} {A₀ : Set E} {u : E} (hA₀V : A₀ ⊆ (V : Set E))
    (hVu : Disjoint V (ℝ ∙ u)) (hFA : (F : Set E) = A₀ + segment ℝ (-u) u)
    (h5 : finrank ℝ E = 5) (hA₀ : PolytopeSet A₀) (hu : u ≠ 0) (h243 : faceCount P = 243) :
    Hanner P := by
  classical
  obtain ⟨hsum, hcompl⟩ :=
    hc.eq_convexHull_union_neg_add_segment_of_isFullFacet hP hfull hF hA₀V hVu hFA
  have hW : (ℝ ∙ u) ≠ ⊥ := fun h ↦ hu (Submodule.span_singleton_eq_bot.1 h)
  have hV : V ≠ ⊥ := by
    intro hV
    have hdim := Submodule.finrank_add_eq_of_isCompl hcompl
    rw [hV, finrank_bot, finrank_span_singleton hu, h5] at hdim
    omega
  have hB : PolytopeSet (segment ℝ (-u) u) :=
    ⟨{-u, u}, by rw [Finset.coe_pair, convexHull_pair]⟩
  exact (hc.hanner_of_factor_of_isCompl hP hfull h5 hcompl hV hW hA₀.convexHull_union_neg hB
    ((convexHull_union_neg_subset_span A₀).trans (Submodule.span_le.2 hA₀V))
    (segment_subset_span_singleton u) (Or.inl hsum) h243).2.2

/-! ### Full facets of type `Δ₃ × I` -/

/-- A segment summand in intrinsic coordinates
is transported back to `E`. Let `F` be a nonempty proper face of a polytope `P` with core point
`0`, and `T` an injective affine map with `T '' F' = F`, where `F'` has core point `0` and splits as
`F' = (F' ∩ X) + (F' ∩ Y)` by complementary subspaces `X`, `Y`, with `F' ∩ Y = m +ᵥ [-v, v]`,
`v ∈ Y` and `v ≠ 0`. Then `F = A₀ + [-u, u]` for the polytope `A₀ = T '' (m +ᵥ (F' ∩ X))` and
`u = T.linear v ≠ 0`, and the span of `A₀` meets `ℝ ∙ u` only in `0`. For the last point, the
functional `φ` exposing `F` at level `1` vanishes on the range of `T.linear` and is `1` at `T m`,
and the span of `A₀` lies in `ℝ ∙ T m ⊔ T.linear X`. -/
private theorem exists_eq_add_segment_of_eq_inter_add_inter {W : Type*} [AddCommGroup W]
    [Module ℝ W] {P F : Set E} (hP : PolytopeSet P) (h0P : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ P)
    (hFP : IsFaceOf F P) (hFne : F.Nonempty) (hFP' : F ≠ P) {T : W →ᵃ[ℝ] E}
    (hT : Function.Injective T) {F' : Set W} (hTF : T '' F' = F) (hF' : PolytopeSet F')
    (h0 : ∀ w : W, ∃ t : ℝ, 0 < t ∧ t • w ∈ F') {X Y : Submodule ℝ W} (hXY : IsCompl X Y)
    (hsplit : F' = (F' ∩ (X : Set W)) + (F' ∩ (Y : Set W))) {m v : W} (hvY : v ∈ Y)
    (hv : v ≠ 0) (hseg : F' ∩ (Y : Set W) = m +ᵥ segment ℝ (-v) v) :
    ∃ (A₀ : Set E) (u : E), Disjoint (Submodule.span ℝ A₀) (ℝ ∙ u) ∧
      F = A₀ + segment ℝ (-u) u ∧ PolytopeSet A₀ ∧ u ≠ 0 := by
  have hlin : Function.Injective T.linear := (AffineMap.linear_injective_iff T).2 hT
  have hTadd : ∀ a b : W, T (b + a) = T.linear b + T a := fun a b ↦ T.map_vadd a b
  -- `τ a = T (m + a)`, so that `A₀ = τ '' (F' ∩ X)`
  let τ : W →ᵃ[ℝ] E := T.comp (AffineEquiv.constVAdd ℝ W m).toAffineMap
  have hτ : ∀ a, τ a = T.linear a + T m := fun a ↦ by
    change T (m + a) = _
    rw [add_comm]
    exact hTadd m a
  have hsegu : T.linear '' segment ℝ (-v) v = segment ℝ (-T.linear v) (T.linear v) := by
    simpa using image_segment ℝ T.linear.toAffineMap (-v) v
  -- `F' ∩ X` is the image of `F'` under the projection onto `X` along `Y`
  have hA' : PolytopeSet (F' ∩ (X : Set W)) := by
    have hYne : (F' ∩ (Y : Set W)).Nonempty := by
      rw [hseg]
      exact ⟨_, vadd_mem_vadd_set (left_mem_segment ℝ (-v) v)⟩
    have h := image_projection_add hXY (inter_subset_right (s := F')) inter_subset_right hYne
    rw [← hsplit] at h
    rw [← h]
    exact hF'.image (X.projection Y hXY).toAffineMap
  -- the key identity `T (a + (m + s)) = τ a + T.linear s`
  have hkey : ∀ a s : W, T (a + (m + s)) = τ a + T.linear s := fun a s ↦ by
    rw [hτ, show a + (m + s) = s + (a + m) by abel, hTadd, hTadd]
    abel
  refine ⟨τ '' (F' ∩ (X : Set W)), T.linear v, ?_, ?_, hA'.image τ,
    fun h ↦ hv (hlin (by rw [map_zero]; exact h))⟩
  · -- the span of `A₀` meets `ℝ ∙ u` only in `0`, through the facet functional `φ`
    obtain ⟨φ, -, hFφ⟩ := hP.exists_dual_eq_level h0P hFP hFne hFP'
    have hφ1 : ∀ x ∈ F, φ x = 1 := fun x hx ↦ (hFφ ▸ hx : x ∈ {x ∈ P | φ x = 1}).2
    have hφT : ∀ w, φ (T.linear w) = 0 := by
      intro w
      obtain ⟨t, ht, htw⟩ := h0 w
      have e1 := hφ1 _ (hTF ▸ mem_image_of_mem T htw)
      have e2 := hφ1 _ (hTF ▸ mem_image_of_mem T (zero_mem_of_core h0))
      rw [← add_zero (t • w), hTadd, map_add, e2, map_smul, map_smul, smul_eq_mul] at e1
      exact (mul_eq_zero.1 (by linarith)).resolve_left ht.ne'
    have hm : m ∈ F' := by
      have h0seg : (0 : W) ∈ segment ℝ (-v) v :=
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by rw [smul_neg, neg_add_cancel]⟩
      have : m +ᵥ (0 : W) ∈ F' ∩ (Y : Set W) := by
        rw [hseg]
        exact vadd_mem_vadd_set h0seg
      rw [vadd_eq_add, add_zero] at this
      exact this.1
    have hφm : φ (T m) = 1 := hφ1 _ (hTF ▸ mem_image_of_mem T hm)
    have hle : Submodule.span ℝ (τ '' (F' ∩ (X : Set W))) ≤ (ℝ ∙ T m) ⊔ X.map T.linear := by
      rw [Submodule.span_le]
      rintro _ ⟨a, ha, rfl⟩
      rw [SetLike.mem_coe, hτ, add_comm]
      exact Submodule.add_mem_sup (Submodule.mem_span_singleton_self _)
        (Submodule.mem_map_of_mem ha.2)
    rw [Submodule.disjoint_def]
    intro x hxV hxu
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hxu
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 (hle hxV)
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hy
    obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.1 hz
    have hr : r = 0 := by
      have := congrArg φ hyz
      rw [map_add, map_smul, map_smul, hφm, hφT, hφT] at this
      simpa using this
    subst hr
    have has : a = s • v := hlin (by rw [map_smul]; simpa using hyz)
    have ha0 : a = 0 := Submodule.disjoint_def.1 hXY.disjoint a ha (has ▸ Y.smul_mem s hvY)
    rw [← hyz, ha0]
    simp
  · -- `F = T '' F' = A₀ + [-u, u]`
    rw [← hTF]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hsplit] at hx
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      rw [hseg, Set.mem_vadd_set] at hb
      obtain ⟨s, hs, rfl⟩ := hb
      exact ⟨τ a, ⟨a, ha, rfl⟩, T.linear s, hsegu ▸ ⟨s, hs, rfl⟩, (hkey a s).symm⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, w, hw, rfl⟩
      rw [← hsegu] at hw
      obtain ⟨s, hs, rfl⟩ := hw
      refine ⟨a + (m + s), ?_, hkey a s⟩
      rw [hsplit]
      refine ⟨a, ha, m + s, ?_, rfl⟩
      rw [hseg]
      exact vadd_mem_vadd_set hs

/-- **Full facets of type `Δ₃ × I` at `s(P) = 243`**: if a full facet of a centred full-dimensional
polytope `P` is combinatorially equivalent to `Δ₃ × Δ₁` and `s(P) = 243`, then `P` is a Hanner
polytope. The dimension `5` is not assumed: it is the rank of the facet. The proof: `s(F - F) = 153`
is equality in the strict-pair count for full simplex products, so in intrinsic coordinates the two
facet groups are endpoint zero sets, `F` splits off a segment, and
the segment-summand recognition (part (b) above) applies. -/
theorem CentralAt.hanner_of_isFullFacet_combEquiv_three_one [FiniteDimensional ℝ E] {P : Set E}
    (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P) {F : Face P}
    (hF : IsFullFacet F) (hT : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    (h243 : faceCount P = 243) : Hanner P := by
  classical
  have hFpoly : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hP
  obtain ⟨hdimF, -⟩ := hFpoly.exists_facetEquiv_of_combEquiv_simplexModel_prod
    (p := 3) (q := 1) (by norm_num) (by norm_num) hT
  have hFne : (F : Set E).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h
    rw [h, vectorSpan_empty, finrank_bot] at hdimF
    omega
  have hrF := F.rank_eq_finrank_vectorSpan_add_one hFne
  have h5 : finrank ℝ E = 5 := by rw [← hF.1, hrF, hdimF]
  -- Step 1: `s(F - F) = 243 - 2 · 45 = 153`
  have h153 : faceCount ((F : Set E) - (F : Set E)) = 153 := by
    have h1 := hc.faceCount_of_isFullFacet hP hfull hF
    have h2 := PolytopeSet.faceCount_of_combEquiv_simplexModel_prod hT
    norm_num at h2
    omega
  -- Step 2: intrinsic coordinates `F = T '' F'`, with `F'` of type `Δ₃ × Δ₁` and core point `0`
  obtain ⟨T, hTinj, hTF, hF', h0⟩ := hFpoly.exists_injective_core_preimage hFne
  set F' : Set (vectorSpan ℝ (F : Set E)) := T ⁻¹' (F : Set E)
  have hT' : CombEquiv F' (simplexModel 3 ×ˢ simplexModel 1) :=
    (combEquiv_image_of_injective T hTinj F').trans (by rw [hTF]; exact hT)
  have hcount : (faceCount (F' - F') : ℤ) =
      (3 ^ (3 + 1) - 2 ^ (3 + 2) + 2) * (3 ^ (1 + 1) - 2 ^ (1 + 2) + 2) := by
    rw [← faceCount_image_sub_image T hTinj F', hTF, h153]
    norm_num
  have hW : finrank ℝ (vectorSpan ℝ (F : Set E)) = 3 + 1 := hdimF
  obtain ⟨-, ρ, ω, hρω⟩ :=
    hF'.exists_facetEquiv_of_combEquiv_simplexModel_prod (by norm_num) (by norm_num) hT'
  -- Step 3: the two facet groups are endpoint zero sets of the dependency body
  obtain ⟨⟨z₁, hz₁, hz₁0⟩, ⟨z₂, hz₂, hz₂0⟩⟩ :=
    hF'.exists_zeroSet_eq_range_of_faceCount_sub_self_eq h0 hW hρω (by norm_num) (by norm_num)
      hcount
  have h₁ : ∀ i, z₁ (Sum.inl i) = 0 := fun i ↦
    (show Sum.inl i ∈ {k | z₁ k = 0} from hz₁0 ▸ mem_range_self i)
  have h₂ : ∀ j, z₂ (Sum.inr j) = 0 := fun j ↦
    (show Sum.inr j ∈ {k | z₂ k = 0} from hz₂0 ▸ mem_range_self j)
  -- Step 4: the split `F' = (F' ∩ X) + (F' ∩ Y)` with `F' ∩ Y = m +ᵥ [-v, v]`
  let e : Fin (3 + 1) ⊕ Fin (1 + 1) ≃
      {G : Face F' // G.rank = finrank ℝ (vectorSpan ℝ (F : Set E))} :=
    ρ.trans (Equiv.subtypeEquivRight fun G ↦ by rw [hW])
  have hcard : Fintype.card (Fin (3 + 1)) + Fintype.card (Fin (1 + 1)) =
      finrank ℝ (vectorSpan ℝ (F : Set E)) + 2 := by simp [hW]
  obtain ⟨hXY, -, -⟩ := hF'.isCompl_iInf_ker_of_mem_depBody h0 e hcard hz₁ h₁ hz₂ h₂
  have hsplit := hF'.eq_inter_add_inter_of_mem_depBody h0 e hcard hz₁ h₁ hz₂ h₂
  obtain ⟨m, -, v, hvY, hv, hseg⟩ := hF'.exists_inter_eq_vadd_segment_of_mem_depBody h0 e hcard
    hz₁ h₁ hz₂ h₂ (by rw [hW]; norm_num) (by simp)
  -- Step 5: back to `E`, through the facet functional
  have hFP : (F : Set E) ≠ P := fun hFP ↦ by
    have h := hF.1
    rw [hrF, hFP, ← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top] at h
    omega
  obtain ⟨A₀, u, hVu, hFA, hA₀, hu⟩ := exists_eq_add_segment_of_eq_inter_add_inter hP
    (hc.core_zero hP hfull) F.isFaceOf hFne hFP hTinj hTF hF' h0 hXY hsplit hvY hv hseg
  -- Step 6
  exact hc.hanner_of_isFullFacet_eq_add_segment hP hfull hF Submodule.subset_span hVu hFA h5 hA₀
    hu h243

end KalaiD5
