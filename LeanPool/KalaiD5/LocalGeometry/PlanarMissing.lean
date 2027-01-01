/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.ExactZeroSets
public import LeanPool.KalaiD5.LocalGeometry.MissingFacetsProportional
public import LeanPool.KalaiD5.LocalGeometry.MissingFacetsSpan

/-!
# A planar missing-facet bound

Setting (S): `F` is a polytope with core point `0` in a finite-dimensional real vector space `W`,
`e : ι ≃ {G : Face F // G.rank = finrank ℝ W}` indexes its facets by a finite type, and
`ν i = facetNormal F (G i)` with `G i = ((e i : Face F) : Set W)`. With `q = d + 3` the dependency
body `K = depBody ν` is a polygon. For a set `J` of labels, `N J` is the number of ordered pairs
`(v, w)` of distinct vertices of `F` whose missing sets `{l | v ∉ G l}`, `{l | w ∉ G l}` meet in
exactly `J`.

* `PolytopeSet.add_min_le_natCard_isStrictlyAntipodal`: if `i, j, k` are distinct labels,
  `γ_i, γ_j` are independent, `γ_k = a γ_i + b γ_j` with `a, b > 0`, and every other `γ_l` is
  `-(a_l γ_i + b_l γ_j)` with `a_l, b_l ≥ 0`, then
  `N ∅ + min (N {k}) (N {i} + N {j}) ≤ 2 a(F)`, the number of ordered strictly antipodal pairs.

Proof (four steps). Since `dim K₀* = 2`, `γ_i, γ_j` is a basis of `K₀*`; we use
its coordinate functionals `π₀, π₁`. Step 1: for `x ∈ {i, j, k}` no other `γ_y` is a positive
multiple
of `γ_x`, so a facet `L` of `K` with `x ∈ z(L)` has `z(L) = {x}` by
`depCoord_eq_smul_of_facet` (`singleton_zeroSet_of_active`). Step 2: `2 a(F) = ∑_L N_{z(L)}` over
the
nonempty faces of `K` (`natCard_isStrictlyAntipodal_eq_finsum_depBodyFace`), a sum of natural
numbers
over faces with distinct zero sets, and the face `K` has `z(K) = ∅`. Step 3: if `k` is active the
faces `K` and `L_k` contribute `N ∅ + N {k}`. Step 4: if `k` is not active, both `i` and `j` are:
otherwise every active `y` has `π(γ_y) ≤ 0` for the coordinate `π` of the missing one, while
`exists_nonneg_sum_depCoord_active` writes `γ_x = ∑ c_y γ_y` with `c ≥ 0` over active `y`
(`isActive_of_forall_nonpos`), so `1 = π(γ_x) ≤ 0`. Then `K`, `L_i`, `L_j` contribute
`N ∅ + N {i} + N {j}`.

The `q = d + 3` hypothesis (`hq`) is used only for `dim K₀* = 2`, and for the nonemptiness of
facets of `K` as in `MissingFacetsProportional.lean`.
-/

@[expose] public section

open Module Set

namespace KalaiD5

section Generic

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [Fintype ι]

/-- A label `y` is active for the family `ν` if it vanishes on some facet of the dependency
body `depBody ν`. -/
private def IsActive (ν : ι → V) (y : ι) : Prop :=
  ∃ L : Face (depBody ν), L.rank = finrank ℝ (vectorSpan ℝ (depBody ν)) ∧
    ∀ z ∈ (L : Set (ι → ℝ)), z y = 0

section Coordinates

variable {D : Type*} [AddCommGroup D] [Module ℝ D] {γ : ι → D} {i j k : ι}
  {π₀ π₁ : D →ₗ[ℝ] ℝ}

omit [Fintype ι] in
/-- The pair of coordinates `(π₀ γ_y, π₁ γ_y)` of every label: `(1, 0)` for `i`, `(0, 1)` for `j`,
`(a, b)` for `k`, and in the closed negative quadrant for all others. -/
private theorem coords_cases (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi₀ : π₀ (γ i) = 1) (hi₁ : π₁ (γ i) = 0) (hj₀ : π₀ (γ j) = 0) (hj₁ : π₁ (γ j) = 1)
    {a b : ℝ} (hk : γ k = a • γ i + b • γ j)
    (hl : ∀ l, l ≠ i → l ≠ j → l ≠ k →
      ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ γ l = -(a • γ i + b • γ j)) (y : ι) :
    (y = i ∧ π₀ (γ y) = 1 ∧ π₁ (γ y) = 0) ∨ (y = j ∧ π₀ (γ y) = 0 ∧ π₁ (γ y) = 1) ∨
      (y = k ∧ π₀ (γ y) = a ∧ π₁ (γ y) = b) ∨
      (y ≠ i ∧ y ≠ j ∧ y ≠ k ∧ π₀ (γ y) ≤ 0 ∧ π₁ (γ y) ≤ 0) := by
  by_cases h1 : y = i
  · subst h1; exact Or.inl ⟨rfl, hi₀, hi₁⟩
  by_cases h2 : y = j
  · subst h2; exact Or.inr (Or.inl ⟨rfl, hj₀, hj₁⟩)
  by_cases h3 : y = k
  · subst h3
    refine Or.inr (Or.inr (Or.inl ⟨rfl, ?_, ?_⟩))
    · simp [hk, hi₀, hj₀]
    · simp [hk, hi₁, hj₁]
  obtain ⟨a', b', ha', hb', hy⟩ := hl y h1 h2 h3
  refine Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, ?_, ?_⟩))
  · simp only [hy, map_neg, map_add, map_smul, hi₀, hj₀, smul_eq_mul]
    linarith
  · simp only [hy, map_neg, map_add, map_smul, hi₁, hj₁, smul_eq_mul]
    linarith

omit [Fintype ι] in
/-- Step 1: for `x ∈ {i, j, k}`, no other `γ_y` is a positive multiple of `γ_x`. -/
private theorem ne_smul_of_mem (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi₀ : π₀ (γ i) = 1) (hi₁ : π₁ (γ i) = 0) (hj₀ : π₀ (γ j) = 0) (hj₁ : π₁ (γ j) = 1)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hk : γ k = a • γ i + b • γ j)
    (hl : ∀ l, l ≠ i → l ≠ j → l ≠ k →
      ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ γ l = -(a • γ i + b • γ j))
    {x : ι} (hx : x = i ∨ x = j ∨ x = k) {y : ι} (hyx : y ≠ x) {r : ℝ} (hr : 0 < r) :
    γ y ≠ r • γ x := by
  intro h
  have h₀ : π₀ (γ y) = r * π₀ (γ x) := by rw [h, map_smul, smul_eq_mul]
  have h₁ : π₁ (γ y) = r * π₁ (γ x) := by rw [h, map_smul, smul_eq_mul]
  have cx := coords_cases hij hik hjk hi₀ hi₁ hj₀ hj₁ hk hl x
  have cy := coords_cases hij hik hjk hi₀ hi₁ hj₀ hj₁ hk hl y
  rcases cx with ⟨xe, x₀, x₁⟩ | ⟨xe, x₀, x₁⟩ | ⟨xe, x₀, x₁⟩ | ⟨x1, x2, x3, -, -⟩ <;>
    rcases cy with ⟨ye, y₀, y₁⟩ | ⟨ye, y₀, y₁⟩ | ⟨ye, y₀, y₁⟩ | ⟨y1, y2, y3, y₀, y₁⟩ <;>
    first
    | exact hyx (ye.trans xe.symm)
    | (exfalso; rcases hx with h | h | h <;> contradiction)
    | (rw [x₀] at h₀; rw [x₁] at h₁; nlinarith)

/-- The generic half-plane step: if `π γ_x = 1` while `π γ_y ≤ 0` for every other active `y`,
then `x` is active. The coordinates `γ_y` positively span the dual of `K₀`
(`exists_nonneg_sum_depCoord_active`), so `π γ_x = 1` cannot be a nonpositive combination. -/
private theorem isActive_of_forall_nonpos {ν : ι → V} {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i)
    (hact : ∀ i, c i ≠ 0 → IsActive ν i) {γ : ι → D} (π : D →ₗ[ℝ] ℝ) {x : ι} (hx : π (γ x) = 1)
    (hsum : γ x = ∑ i, c i • γ i) (h : ∀ y, y ≠ x → IsActive ν y → π (γ y) ≤ 0) : IsActive ν x := by
  by_contra hnx
  have h1 : π (γ x) = ∑ i, c i * π (γ i) := by
    rw [hsum]; simp [map_sum, map_smul]
  have h2 : ∑ i, c i * π (γ i) ≤ 0 :=
    Finset.sum_nonpos fun y _ ↦ by
      by_cases hy : c y = 0
      · simp [hy]
      · have hyx : y ≠ x := fun hh ↦ hnx (hh ▸ hact y hy)
        exact mul_nonpos_of_nonneg_of_nonpos (hc y) (h y hyx (hact y hy))
  linarith

end Coordinates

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

/-- The nonempty faces of the dependency body of the facet normals form a finite type, since the
body is a polytope (`polytopeSet_depBody`). -/
private theorem finite_depBodyFace (hF : PolytopeSet F)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F) :
    Finite {L : Face (depBody fun i ↦ facetNormal F ((e i : Face F) : Set W)) //
      (L : Set (ι → ℝ)).Nonempty} := by
  obtain ⟨p, hp, hpos⟩ := exists_pos_mem_depBody e hF h0
  have := (polytopeSet_depBody hp hpos).finite_face
  infer_instance

/-- With `q = d + 3`, `K₀*` is two-dimensional, so independent `γ_i, γ_j` have coordinate
functionals `π₀, π₁` on `K₀*`. -/
private theorem exists_coord (hF : PolytopeSet F) (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F)
    (hq : Fintype.card ι = finrank ℝ W + 3) {i j : ι}
    (hind : LinearIndependent ℝ
      ![depCoord (fun i ↦ facetNormal F ((e i : Face F) : Set W)) i,
        depCoord (fun i ↦ facetNormal F ((e i : Face F) : Set W)) j]) :
    ∃ π₀ π₁ : Module.Dual ℝ (Module.Dual ℝ (depDir fun i ↦ facetNormal F ((e i : Face F) : Set W))),
      π₀ (depCoord (fun i ↦ facetNormal F ((e i : Face F) : Set W)) i) = 1 ∧
      π₁ (depCoord (fun i ↦ facetNormal F ((e i : Face F) : Set W)) i) = 0 ∧
      π₀ (depCoord (fun i ↦ facetNormal F ((e i : Face F) : Set W)) j) = 0 ∧
      π₁ (depCoord (fun i ↦ facetNormal F ((e i : Face F) : Set W)) j) = 1 := by
  have hdim := finrank_depDir_add e hF h0
  have hcard : Fintype.card (Fin 2) =
      finrank ℝ (Module.Dual ℝ (depDir fun i ↦ facetNormal F ((e i : Face F) : Set W))) := by
    rw [Subspace.dual_finrank_eq]
    simp only [Fintype.card_fin]
    omega
  set b := basisOfLinearIndependentOfCardEqFinrank hind hcard with hb
  have hb0 : b 0 = depCoord (fun i ↦ facetNormal F ((e i : Face F) : Set W)) i := by
    rw [hb, coe_basisOfLinearIndependentOfCardEqFinrank]; rfl
  have hb1 : b 1 = depCoord (fun i ↦ facetNormal F ((e i : Face F) : Set W)) j := by
    rw [hb, coe_basisOfLinearIndependentOfCardEqFinrank]; rfl
  refine ⟨b.coord 0, b.coord 1, ?_, ?_, ?_, ?_⟩
  · rw [← hb0]; simp [Basis.coord_apply]
  · rw [← hb0]; simp [Basis.coord_apply]
  · rw [← hb1]; simp [Basis.coord_apply]
  · rw [← hb1]; simp [Basis.coord_apply]

/-- A realized exact zero set `Z` is `z(L)` for a nonempty face `L` of the dependency body
(`depBodyFaceEquiv`). -/
private theorem exists_face_zeroSet_eq {V : Type*} [AddCommGroup V] [Module ℝ V] (ν : ι → V)
    (Z : Set ι) (h : ∃ z ∈ depBody ν, {i | z i = 0} = Z) :
    ∃ L : {L : Face (depBody ν) // (L : Set (ι → ℝ)).Nonempty},
      {i | ∀ z ∈ (L.val : Set (ι → ℝ)), z i = 0} = Z :=
  ⟨(depBodyFaceEquiv ν).symm ⟨Z, h⟩, congrArg Subtype.val
    ((depBodyFaceEquiv ν).apply_symm_apply ⟨Z, h⟩)⟩

/-- Step 1: an active label `x` none of whose positive multiples is another `γ_y` has a singleton
zero set `z(L) = {x}` for a nonempty facet `L` of the dependency body. This is
`depCoord_eq_smul_of_facet`: a second label `y ∈ z(L)` would have `γ_y = (p_y / p_x) γ_x`. -/
private theorem exists_face_zeroSet_eq_singleton (hF : PolytopeSet F)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F) (hq : finrank ℝ W + 2 ≤ Fintype.card ι) {x : ι}
    (hne : ∀ y, y ≠ x → ∀ r : ℝ, 0 < r →
      depCoord (fun i ↦ facetNormal F ((e i : Face F) : Set W)) y ≠
        r • depCoord (fun i ↦ facetNormal F ((e i : Face F) : Set W)) x)
    (hx : IsActive (fun i ↦ facetNormal F ((e i : Face F) : Set W)) x) :
    ∃ L : {L : Face (depBody fun i ↦ facetNormal F ((e i : Face F) : Set W)) //
        (L : Set (ι → ℝ)).Nonempty}, {i | ∀ z ∈ (L.val : Set (ι → ℝ)), z i = 0} = {x} := by
  obtain ⟨L, hL, hLx⟩ := hx
  obtain ⟨p, hp, hpos⟩ := exists_pos_mem_depBody e hF h0
  refine ⟨⟨L, nonempty_of_facet e hF h0 hq L hL⟩, ?_⟩
  ext y
  simp only [mem_ofPred_eq, mem_singleton_iff]
  refine ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ hLx⟩
  by_contra hyx
  exact hne y hyx _ (div_pos (hpos y) (hpos x))
    (depCoord_eq_smul_of_facet e hF h0 hq L hL hLx hy hp hpos)

/-- In the setting (S) with `q = d + 3`, let `i, j, k` be distinct labels with
`γ_i, γ_j` linearly independent, `γ_k = a γ_i + b γ_j` with `a, b > 0`, and `γ_l = -(a_l γ_i +
b_l γ_j)` with `a_l, b_l ≥ 0` for every other label `l`. Write `N J` for the number of ordered pairs
of distinct vertices of `F` whose missing sets meet in exactly `J`. Then
`N ∅ + min (N {k}) (N {i} + N {j}) ≤ 2 a(F)`, the number of ordered strictly antipodal pairs of `F`.
By `natCard_isStrictlyAntipodal_eq_finsum_depBodyFace`, `2 a(F) = ∑_L N_{z(L)}` over the nonempty
faces of the dependency body. The face `K` has `z(K) = ∅`; if `k` is active, a facet `L_k` has
`z(L_k) = {k}`; otherwise `i` and `j` are active by the half-plane argument
(`isActive_of_forall_nonpos`) and give facets with `z = {i}`, `z = {j}`. -/
theorem add_min_le_natCard_isStrictlyAntipodal (hF : PolytopeSet F)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F) (hq : Fintype.card ι = finrank ℝ W + 3)
    {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hind : LinearIndependent ℝ
      ![depCoord (fun i ↦ facetNormal F ((e i : Face F) : Set W)) i,
        depCoord (fun i ↦ facetNormal F ((e i : Face F) : Set W)) j])
    (hk : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      depCoord (fun i ↦ facetNormal F ((e i : Face F) : Set W)) k =
        a • depCoord (fun i ↦ facetNormal F ((e i : Face F) : Set W)) i +
          b • depCoord (fun i ↦ facetNormal F ((e i : Face F) : Set W)) j)
    (hl : ∀ l, l ≠ i → l ≠ j → l ≠ k → ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      depCoord (fun i ↦ facetNormal F ((e i : Face F) : Set W)) l =
        -(a • depCoord (fun i ↦ facetNormal F ((e i : Face F) : Set W)) i +
          b • depCoord (fun i ↦ facetNormal F ((e i : Face F) : Set W)) j)) :
    let N : Set ι → ℕ := fun J ↦
      Nat.card {p : W × W // p.1 ∈ extremePoints ℝ F ∧ p.2 ∈ extremePoints ℝ F ∧ p.1 ≠ p.2 ∧
        {l | p.1 ∉ ((e l : Face F) : Set W)} ∩ {l | p.2 ∉ ((e l : Face F) : Set W)} = J}
    N ∅ + min (N {k}) (N {i} + N {j}) ≤
      Nat.card {p : W × W // IsStrictlyAntipodal F p.1 p.2} := by
  intro N
  classical
  have hq2 : finrank ℝ W + 2 ≤ Fintype.card ι := by omega
  set ν : ι → Module.Dual ℝ W := fun i ↦ facetNormal F ((e i : Face F) : Set W) with hν
  obtain ⟨p, hp, hpos⟩ := exists_pos_mem_depBody e hF h0
  obtain ⟨π₀, π₁, hi₀, hi₁, hj₀, hj₁⟩ := exists_coord e hF h0 hq hind
  obtain ⟨a, b, ha, hb, hkab⟩ := hk
  have hne : ∀ {x : ι}, (x = i ∨ x = j ∨ x = k) → ∀ y, y ≠ x → ∀ r : ℝ, 0 < r →
      depCoord ν y ≠ r • depCoord ν x := fun hx y hyx r hr ↦
    ne_smul_of_mem hij hik hjk hi₀ hi₁ hj₀ hj₁ ha hb hkab hl hx hyx hr
  have hcases := coords_cases hij hik hjk hi₀ hi₁ hj₀ hj₁ hkab hl
  have : Fintype {L : Face (depBody ν) // (L : Set (ι → ℝ)).Nonempty} :=
    @Fintype.ofFinite _ (finite_depBodyFace e hF h0)
  rw [natCard_isStrictlyAntipodal_eq_finsum_depBodyFace e hF h0, finsum_eq_sum_of_fintype]
  -- the sum over a finset of faces is bounded by the sum over all faces
  have hsub : ∀ s : Finset {L : Face (depBody ν) // (L : Set (ι → ℝ)).Nonempty},
      ∑ L ∈ s, N {i | ∀ z ∈ (L.val : Set (ι → ℝ)), z i = 0} ≤
        ∑ L : {L : Face (depBody ν) // (L : Set (ι → ℝ)).Nonempty},
          N {i | ∀ z ∈ (L.val : Set (ι → ℝ)), z i = 0} := fun s ↦
    Finset.sum_le_sum_of_subset (Finset.subset_univ s)
  obtain ⟨L₀, hL₀⟩ := exists_face_zeroSet_eq ν ∅
    ⟨p, hp, by ext y; simp [(hpos y).ne']⟩
  by_cases hkact : IsActive ν k
  · obtain ⟨Lk, hLk⟩ := exists_face_zeroSet_eq_singleton e hF h0 hq2 (hne (Or.inr (Or.inr rfl)))
      hkact
    have hd : L₀ ≠ Lk := fun h ↦ by
      rw [h, hLk] at hL₀
      exact (Set.singleton_nonempty k).ne_empty hL₀
    calc N ∅ + min (N {k}) (N {i} + N {j}) ≤ N ∅ + N {k} :=
          Nat.add_le_add_left (min_le_left _ _) _
      _ = ∑ L ∈ ({L₀, Lk} : Finset _), N {i | ∀ z ∈ (L.val : Set (ι → ℝ)), z i = 0} := by
          rw [Finset.sum_pair hd, hL₀, hLk]
      _ ≤ _ := hsub _
  · -- Step 4: `i` and `j` are active
    have hactive : ∀ x, ∃ c : ι → ℝ, (∀ y, 0 ≤ c y) ∧ (∀ y, c y ≠ 0 → IsActive ν y) ∧
        depCoord ν x = ∑ y, c y • depCoord ν y := fun x ↦ by
      obtain ⟨c, hc, hact, hsum⟩ := exists_nonneg_sum_depCoord_active e hF h0 (depCoord ν x)
      exact ⟨c, hc, hact, hsum⟩
    have hi : IsActive ν i := by
      obtain ⟨c, hc, hact, hsum⟩ := hactive i
      refine isActive_of_forall_nonpos hc hact π₀ hi₀ hsum fun y hyi hy ↦ ?_
      rcases hcases y with ⟨h, -, -⟩ | ⟨h, h1, -⟩ | ⟨h, -, -⟩ | ⟨-, -, -, h1, -⟩
      · exact absurd h hyi
      · exact h1.le
      · exact absurd (h ▸ hy) hkact
      · exact h1
    have hj : IsActive ν j := by
      obtain ⟨c, hc, hact, hsum⟩ := hactive j
      refine isActive_of_forall_nonpos hc hact π₁ hj₁ hsum fun y hyj hy ↦ ?_
      rcases hcases y with ⟨h, -, h1⟩ | ⟨h, -, -⟩ | ⟨h, -, -⟩ | ⟨-, -, -, -, h1⟩
      · exact h1.le
      · exact absurd h hyj
      · exact absurd (h ▸ hy) hkact
      · exact h1
    obtain ⟨Li, hLi⟩ := exists_face_zeroSet_eq_singleton e hF h0 hq2 (hne (Or.inl rfl)) hi
    obtain ⟨Lj, hLj⟩ := exists_face_zeroSet_eq_singleton e hF h0 hq2 (hne (Or.inr (Or.inl rfl))) hj
    have hd0i : L₀ ≠ Li := fun h ↦ by
      rw [h, hLi] at hL₀
      exact (Set.singleton_nonempty i).ne_empty hL₀
    have hd0j : L₀ ≠ Lj := fun h ↦ by
      rw [h, hLj] at hL₀
      exact (Set.singleton_nonempty j).ne_empty hL₀
    have hdij : Li ≠ Lj := fun h ↦ by
      rw [h, hLj] at hLi
      exact hij (Set.singleton_eq_singleton_iff.1 hLi.symm)
    calc N ∅ + min (N {k}) (N {i} + N {j}) ≤ N ∅ + (N {i} + N {j}) :=
          Nat.add_le_add_left (min_le_right _ _) _
      _ = ∑ L ∈ ({L₀, Li, Lj} : Finset _), N {i | ∀ z ∈ (L.val : Set (ι → ℝ)), z i = 0} := by
          rw [Finset.sum_insert (by simp [hd0i, hd0j]), Finset.sum_pair hdij, hL₀, hLi, hLj]
      _ ≤ _ := hsub _

end PolytopeSet

end KalaiD5
