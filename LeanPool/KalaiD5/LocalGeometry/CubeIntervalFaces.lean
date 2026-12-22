/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.Analysis.Convex.Strict.Extreme
public import LeanPool.KalaiD5.Geometry.AffineTransport
public import LeanPool.KalaiD5.LocalGeometry.CubeInterval
public import LeanPool.KalaiD5.Rigidity.Induced

/-!
# Vertices and edges of the polar cube, and the two-ridge square

For facets `R j` (`j ∈ κ`) of a full facet `F` with pairwise disjoint `D_j = V(F) ∖ V(R j)`,
`R j^◇ = [φ, ψ j]` and `E₀ = ⋂ j, R j` of rank `d - |κ|` (the hypotheses `(H')` of
`CentralAt.polarFace_eq_image_Icc`), the polar face `E₀^◇` is the parallelotope
`A([0, 1]^κ)`, `A(t) = φ + ∑ t j (ψ j - φ)`.

* `CentralAt.add_sum_smul_sub_injective`: `A` is injective, as the `ψ j - φ` are independent.
* `CentralAt.rank_polarFaceEquiv_eq_card_add_one`: `E₀^◇` has rank `|κ| + 1`.
* `CentralAt.extremePoints_polarFace_eq_range`: the vertices of `E₀^◇` are the `A(1_S)`,
  `S ⊆ κ`, that is `φ + ∑ j ∈ S, (ψ j - φ)`.
* `CentralAt.isEdge_polar_iff_card_symmDiff_eq_one`: two such vertices are adjacent in `Q°` iff
  `|S △ T| = 1`.

The corollary is the case `κ = Fin 2`, for two ridges `R₁`, `R₂` of `F`: the polar two-face
`E₀^◇` of `Q°` is a quadrilateral with vertices `φ`, `ψ₁`, `ψ₂`, `w = ψ₁ + ψ₂ - φ`
(`CentralAt.extremePoints_polarFace_inter_eq`, `CentralAt.ncard_extremePoints_polarFace_inter`,
`IsAntipodalReps.image_evalMap_extremePoints_polarFace_inter`); `w ≠ φ`, `w` is not adjacent to `φ`
and, if `E₀` is nonempty, `w ≠ -φ` (`CentralAt.add_sub_ne`, `CentralAt.not_isEdge_polar_add_sub`,
`CentralAt.add_sub_ne_neg`); and `w` determines `{R₁, R₂}` (`CentralAt.eq_or_eq_of_add_sub_eq`, by
`Face.eq_of_not_isEdge`).

Everything here is general: no reference to the dimension-five ambient space.
-/

@[expose] public section

open Set Module

namespace KalaiD5

/-! ### The unit cube `[0, 1]^κ` -/

section Cube

variable {κ : Type*} [DecidableEq κ]

omit [DecidableEq κ] in
private theorem indicator_mem_Icc (S : Finset κ) :
    (↑S : Set κ).indicator (1 : κ → ℝ) ∈ Icc (0 : κ → ℝ) 1 := by
  classical
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> by_cases hi : i ∈ S <;> simp [hi]

omit [DecidableEq κ] in
private theorem indicator_injective :
    Function.Injective fun S : Finset κ ↦ (↑S : Set κ).indicator (1 : κ → ℝ) := by
  classical
  intro S T h
  ext i
  have := congrFun h i
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp_all

omit [DecidableEq κ] in
/-- The vertices of `[0, 1]^κ` are the indicator vectors. -/
private theorem extremePoints_Icc_zero_one [Finite κ] :
    extremePoints ℝ (Icc (0 : κ → ℝ) 1) =
      range fun S : Finset κ ↦ (↑S : Set κ).indicator (1 : κ → ℝ) := by
  classical
  let := Fintype.ofFinite κ
  have hI : Icc (0 : κ → ℝ) 1 = univ.pi fun _ ↦ Icc (0 : ℝ) 1 := by
    ext x; simp [Pi.le_def]
  rw [hI, extremePoints_pi]
  simp only [Set.extremePoints_Icc zero_le_one]
  ext x
  constructor
  · intro hx
    classical
    refine ⟨Finset.univ.filter fun i ↦ x i = 1, ?_⟩
    ext i
    have h := hx i (mem_univ i)
    simp only [mem_insert_iff, mem_singleton_iff] at h
    rcases h with h | h <;> simp [h]
  · rintro ⟨S, rfl⟩ i -
    by_cases hi : i ∈ S <;> simp [hi]

omit [DecidableEq κ] in
/-- A point of `[0, 1]^κ` agreeing with the endpoints of a segment `[p, q]` off `j`, where
`p j = 1` and `q j = 0`, lies on the segment. -/
private theorem mem_segment_of_eq_off {p q x : κ → ℝ} {j : κ} (hp : p j = 1) (hq : q j = 0)
    (hpq : ∀ i, i ≠ j → p i = q i) (hxj : x j ∈ Icc (0 : ℝ) 1) (hx : ∀ i, i ≠ j → x i = p i) :
    x ∈ segment ℝ p q := by
  classical
  refine ⟨x j, 1 - x j, hxj.1, sub_nonneg.2 hxj.2, add_sub_cancel _ _, ?_⟩
  ext i
  by_cases hi : i = j
  · subst hi; simp [hp, hq]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx i hi, ← hpq i hi]; ring

omit [DecidableEq κ] in
/-- The segment `[1_S, 1_T]` with `S △ T = {j}` is the set of points of `[0, 1]^κ` agreeing with
`1_S` off `j`. -/
private theorem mem_segment_indicator_iff {S T : Finset κ} {j : κ}
    (hSj : ∀ i, i ≠ j → (i ∈ S ↔ i ∈ T)) (hj : j ∈ S ∧ j ∉ T ∨ j ∈ T ∧ j ∉ S)
    {x : κ → ℝ} :
    x ∈ segment ℝ ((↑S : Set κ).indicator (1 : κ → ℝ)) ((↑T : Set κ).indicator 1) ↔
      x ∈ Icc (0 : κ → ℝ) 1 ∧ ∀ i, i ≠ j → x i = (↑S : Set κ).indicator (1 : κ → ℝ) i := by
  classical
  have hpq : ∀ i, i ≠ j → (↑S : Set κ).indicator (1 : κ → ℝ) i = (↑T : Set κ).indicator 1 i :=
    fun i hi ↦ by
      by_cases hiS : i ∈ S
      · simp [hiS, (hSj i hi).1 hiS]
      · simp [hiS, mt (hSj i hi).2 hiS]
  constructor
  · rintro hx
    refine ⟨(convex_Icc 0 1).segment_subset (indicator_mem_Icc S) (indicator_mem_Icc T) hx,
      fun i hi ↦ ?_⟩
    obtain ⟨a, b, -, -, hab, rfl⟩ := hx
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← hpq i hi]
    rw [← add_mul, hab, one_mul]
  · rintro ⟨hx, hxi⟩
    rcases hj with ⟨hjS, hjT⟩ | ⟨hjT, hjS⟩
    · exact mem_segment_of_eq_off (by simp [hjS]) (by simp [hjT]) hpq ⟨hx.1 j, hx.2 j⟩ hxi
    · rw [segment_symm]
      exact mem_segment_of_eq_off (by simp [hjT]) (by simp [hjS])
        (fun i hi ↦ (hpq i hi).symm) ⟨hx.1 j, hx.2 j⟩
        fun i hi ↦ (hxi i hi).trans (hpq i hi)

/-- If `|S △ T| = 1`, the segment `[1_S, 1_T]` is a face of `[0, 1]^κ`. -/
private theorem isFaceOf_segment_indicator_of_card {S T : Finset κ}
    (h : (symmDiff S T).card = 1) :
    IsFaceOf (segment ℝ ((↑S : Set κ).indicator (1 : κ → ℝ)) ((↑T : Set κ).indicator 1))
      (Icc (0 : κ → ℝ) 1) := by
  obtain ⟨j, hj⟩ := Finset.card_eq_one.1 h
  have hSj : ∀ i, i ≠ j → (i ∈ S ↔ i ∈ T) := fun i hi ↦ by
    have := Finset.ext_iff.1 hj i
    simp only [Finset.mem_symmDiff, Finset.mem_singleton, hi, iff_false] at this
    tauto
  have hjm : j ∈ S ∧ j ∉ T ∨ j ∈ T ∧ j ∉ S :=
    Finset.mem_symmDiff.1 (hj ▸ Finset.mem_singleton_self j)
  have hmem := fun x ↦ mem_segment_indicator_iff (x := x) hSj hjm
  refine ⟨convex_segment _ _, fun x hx ↦ ((hmem x).1 hx).1, ?_⟩
  intro x₁ hx₁ x₂ hx₂ z hz hzo
  rw [hmem]
  refine ⟨hx₁, fun i hi ↦ ?_⟩
  have hzi := ((hmem z).1 hz).2 i hi
  obtain ⟨a, b, ha, hb, hab, hzab⟩ := hzo
  have hext : z i ∈ extremePoints ℝ (Icc (0 : ℝ) 1) := by
    rw [Set.extremePoints_Icc zero_le_one, hzi]
    by_cases hiS : i ∈ S <;> simp [hiS]
  have := hext.2 (⟨hx₁.1 i, hx₁.2 i⟩ : x₁ i ∈ Icc (0 : ℝ) 1) (⟨hx₂.1 i, hx₂.2 i⟩ : x₂ i ∈ Icc
    (0 : ℝ) 1)
    ⟨a, b, ha, hb, hab, by simpa using congrFun hzab i⟩
  rw [this, hzi]

/-- If `|S △ T| ≠ 1` and `S ≠ T`, then `|S △ T| ≥ 2` and the segment `[1_S, 1_T]` is not a face
of `[0, 1]^κ`. -/
private theorem not_isFaceOf_segment_indicator {S T : Finset κ} (h : 1 < (symmDiff S T).card) :
    ¬ IsFaceOf (segment ℝ ((↑S : Set κ).indicator (1 : κ → ℝ)) ((↑T : Set κ).indicator 1))
      (Icc (0 : κ → ℝ) 1) := by
  intro hface
  obtain ⟨j, hj, j', hj', hjj'⟩ := Finset.one_lt_card.1 h
  have hne : ∀ i ∈ symmDiff S T, (↑S : Set κ).indicator (1 : κ → ℝ) i ≠
      (↑T : Set κ).indicator (1 : κ → ℝ) i := by
    intro i hi
    rcases Finset.mem_symmDiff.1 hi with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  set p := (↑S : Set κ).indicator (1 : κ → ℝ)
  set q := (↑T : Set κ).indicator (1 : κ → ℝ)
  have hpK := indicator_mem_Icc S
  have hqK := indicator_mem_Icc T
  set u := Function.update p j (q j) with hu
  set u' := Function.update q j (p j) with hu'
  have hqj : q j ∈ Icc (0 : ℝ) 1 := ⟨hqK.1 j, hqK.2 j⟩
  have hpj : p j ∈ Icc (0 : ℝ) 1 := ⟨hpK.1 j, hpK.2 j⟩
  have huK : u ∈ Icc (0 : κ → ℝ) 1 := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · by_cases hi : i = j
      · subst hi; simpa [hu] using hqj.1
      · simpa [hu, hi] using hpK.1 i
    · by_cases hi : i = j
      · subst hi; simpa [hu] using hqj.2
      · simpa [hu, hi] using hpK.2 i
  have hu'K : u' ∈ Icc (0 : κ → ℝ) 1 := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · by_cases hi : i = j
      · subst hi; simpa [hu'] using hpj.1
      · simpa [hu', hi] using hqK.1 i
    · by_cases hi : i = j
      · subst hi; simpa [hu'] using hpj.2
      · simpa [hu', hi] using hqK.2 i
  have hsum : u + u' = p + q := by
    ext i
    by_cases hi : i = j
    · subst hi; simp [hu, hu', add_comm]
    · simp [hu, hu', hi]
  have hmid : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q ∈ segment ℝ p q :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  have hopen : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q ∈ openSegment ℝ u u' :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
      rw [← smul_add, ← smul_add, hsum]⟩
  have huseg := hface.isExtreme.left_mem_of_mem_openSegment huK hu'K hmid hopen
  obtain ⟨a, b, ha, hb, hab, hab'⟩ := huseg
  have hj1 := congrFun hab' j
  have hj2 := congrFun hab' j'
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hu, Function.update_self,
    Function.update_of_ne hjj'.symm] at hj1 hj2
  have hb' : b = 1 - a := by linarith
  subst hb'
  have ha0 : a = 0 := by
    have : a * (p j - q j) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 (hne j hj))
  have hb0 : 1 - a = 0 := by
    have : (1 - a) * (q j' - p j') = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 (hne j' hj').symm)
  linarith

/-- Two vertices `1_S`, `1_T` of the unit cube span an edge iff `|S △ T| = 1`. -/
private theorem isEdge_Icc_indicator_iff [Finite κ] (S T : Finset κ) :
    IsEdge (Icc (0 : κ → ℝ) 1) ((↑S : Set κ).indicator 1) ((↑T : Set κ).indicator 1) ↔
      (symmDiff S T).card = 1 := by
  let := Fintype.ofFinite κ
  rw [isEdge_iff_isFaceOf_segment]
  constructor
  · rintro ⟨hne, hface⟩
    have hST : S ≠ T := fun h ↦ hne (by rw [h])
    have hpos : 0 < (symmDiff S T).card :=
      Finset.card_pos.2 (by simpa [symmDiff_eq_bot] using hST)
    by_contra hc
    exact not_isFaceOf_segment_indicator (by omega) hface
  · intro h
    refine ⟨fun h' ↦ ?_, isFaceOf_segment_indicator_of_card h⟩
    have := indicator_injective h'
    simp [this] at h

end Cube

/-! ### The parallelotope `A([0, 1]^κ)` -/

section Parallelotope

variable {κ V : Type*} [Fintype κ] [AddCommGroup V] [Module ℝ V] {w : κ → V}

/-- `t ↦ x₀ + ∑ t j • w j` is an affine map. -/
private theorem exists_affine (x₀ : V) (w : κ → V) :
    ∃ f : (κ → ℝ) →ᵃ[ℝ] V, ∀ t, f t = x₀ + ∑ j, t j • w j :=
  ⟨AffineMap.const ℝ _ x₀ + (Fintype.linearCombination ℝ w).toAffineMap, fun t ↦ by
    simp [Fintype.linearCombination_apply]⟩

private theorem add_sum_indicator (x₀ : V) (w : κ → V) (S : Finset κ) :
    x₀ + ∑ j, (↑S : Set κ).indicator (1 : κ → ℝ) j • w j = x₀ + ∑ j ∈ S, w j := by
  classical
  congr 1
  simp [Set.indicator_apply, ite_smul, Finset.sum_ite_mem]

private theorem injective_add_sum (hw : LinearIndependent ℝ w) (x₀ : V) :
    Function.Injective fun t : κ → ℝ ↦ x₀ + ∑ j, t j • w j := by
  intro s t h
  refine linearIndependent_iff_injective_fintypeLinearCombination.1 hw ?_
  simpa [Fintype.linearCombination_apply] using add_left_cancel h

omit [Fintype κ] in
private theorem injective_add_sum_finset [Finite κ] (hw : LinearIndependent ℝ w) (x₀ : V) :
    Function.Injective fun S : Finset κ ↦ x₀ + ∑ j ∈ S, w j := by
  classical
  let := Fintype.ofFinite κ
  intro S T h
  refine indicator_injective (injective_add_sum hw x₀ ?_)
  simpa only [add_sum_indicator] using h

/-- The vertices of the parallelotope `A([0, 1]^κ)` are the `A(1_S)`. -/
private theorem extremePoints_image_Icc (hw : LinearIndependent ℝ w) (x₀ : V) :
    extremePoints ℝ ((fun t : κ → ℝ ↦ x₀ + ∑ j, t j • w j) '' Icc 0 1) =
      range fun S : Finset κ ↦ x₀ + ∑ j ∈ S, w j := by
  classical
  obtain ⟨f, hf⟩ := exists_affine x₀ w
  have hfun : (fun t : κ → ℝ ↦ x₀ + ∑ j, t j • w j) = ⇑f := funext fun t ↦ (hf t).symm
  have hinj : Function.Injective f := hfun ▸ injective_add_sum hw x₀
  rw [hfun, extremePoints_image_of_injective f hinj, extremePoints_Icc_zero_one, ← range_comp]
  congr 1
  ext S
  simp [hf, add_sum_indicator]

/-- Two vertices `A(1_S)`, `A(1_T)` of the parallelotope span an edge iff `|S △ T| = 1`. -/
private theorem isEdge_image_Icc [DecidableEq κ] (hw : LinearIndependent ℝ w) (x₀ : V)
    (S T : Finset κ) :
    IsEdge ((fun t : κ → ℝ ↦ x₀ + ∑ j, t j • w j) '' Icc 0 1) (x₀ + ∑ j ∈ S, w j)
      (x₀ + ∑ j ∈ T, w j) ↔ (symmDiff S T).card = 1 := by
  obtain ⟨f, hf⟩ := exists_affine x₀ w
  have hfun : (fun t : κ → ℝ ↦ x₀ + ∑ j, t j • w j) = ⇑f := funext fun t ↦ (hf t).symm
  have hinj : Function.Injective f := hfun ▸ injective_add_sum hw x₀
  have hS : ∀ S : Finset κ, x₀ + ∑ j ∈ S, w j = f ((↑S : Set κ).indicator 1) := fun S ↦ by
    rw [hf, add_sum_indicator]
  rw [hfun, hS S, hS T, isEdge_image_iff_of_injective f hinj, isEdge_Icc_indicator_iff]

end Parallelotope

/-! ### Vertices and edges of the polar parallelotope -/

section CubeFaces

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {Q : Set E} {F : Face Q}
  {φ : Module.Dual ℝ E} {κ : Type*} [Fintype κ] {R : κ → Face Q} {ψ : κ → Module.Dual ℝ E}

/-- Part (c), injectivity: `A(t) = φ + ∑ t j (ψ j - φ)` is injective. -/
theorem CentralAt.add_sum_smul_sub_injective [FiniteDimensional ℝ E] (hQ : PolytopeSet Q)
    (hc : CentralAt 0 Q) (hfull : FullDim Q) (hF : IsFullFacet F)
    (hφ : polarFace Q (F : Set E) = {φ}) (hR : ∀ j, (R j).rank + 1 = finrank ℝ E)
    (hRF : ∀ j, R j ≤ F) (hψ : ∀ j, polarFace Q (R j : Set E) = segment ℝ φ (ψ j))
    (hD : Pairwise fun j j' ↦ Disjoint (extremePoints ℝ (F : Set E) \ extremePoints ℝ (R j : Set E))
      (extremePoints ℝ (F : Set E) \ extremePoints ℝ (R j' : Set E))) :
    Function.Injective fun t : κ → ℝ ↦ φ + ∑ j, t j • (ψ j - φ) :=
  injective_add_sum (CentralAt.linearIndependent_sub hQ hc hfull hF hφ hR hRF hψ hD) φ

/-- Part (c), rank: for `E₀` of rank `d - |κ|`, the polar face `E₀^◇` has rank
`|κ| + 1`. -/
theorem CentralAt.rank_polarFaceEquiv_eq_card_add_one [FiniteDimensional ℝ E] {E₀ : Face Q}
    (hQ : PolytopeSet Q) (hc : CentralAt 0 Q) (hfull : FullDim Q)
    (hrank : E₀.rank + Fintype.card κ = finrank ℝ E) :
    (OrderDual.ofDual (polarFaceEquiv hQ (hc.core_zero hQ hfull) E₀)).rank =
      Fintype.card κ + 1 := by
  have := rank_add_rank_polarFaceEquiv hQ (hc.core_zero hQ hfull) E₀
  omega

/-- Part (c), vertices: the vertices of `E₀^◇` are the `2^|κ|` points
`φ + ∑ j ∈ S, (ψ j - φ)`, `S ⊆ κ`. -/
theorem CentralAt.extremePoints_polarFace_eq_range [FiniteDimensional ℝ E] [Nonempty κ]
    {E₀ : Face Q} (hQ : PolytopeSet Q) (hc : CentralAt 0 Q) (hfull : FullDim Q)
    (hF : IsFullFacet F) (hφ : polarFace Q (F : Set E) = {φ})
    (hR : ∀ j, (R j).rank + 1 = finrank ℝ E) (hRF : ∀ j, R j ≤ F)
    (hψ : ∀ j, polarFace Q (R j : Set E) = segment ℝ φ (ψ j))
    (hD : Pairwise fun j j' ↦ Disjoint (extremePoints ℝ (F : Set E) \ extremePoints ℝ (R j : Set E))
      (extremePoints ℝ (F : Set E) \ extremePoints ℝ (R j' : Set E)))
    (hE₀ : (E₀ : Set E) = ⋂ j, (R j : Set E)) (hrank : E₀.rank + Fintype.card κ = finrank ℝ E) :
    extremePoints ℝ (polarFace Q (E₀ : Set E)) =
      Set.range fun S : Finset κ ↦ φ + ∑ j ∈ S, (ψ j - φ) := by
  rw [CentralAt.polarFace_eq_image_Icc hQ hc hfull hF hφ hR hRF hψ hD hE₀ hrank]
  exact extremePoints_image_Icc (CentralAt.linearIndependent_sub hQ hc hfull hF hφ hR hRF hψ hD) φ

/-- Part (c), edges: two vertices `A(1_S)`, `A(1_T)` of `E₀^◇` are adjacent in `Q°`
iff `|S △ T| = 1`. -/
theorem CentralAt.isEdge_polar_iff_card_symmDiff_eq_one [FiniteDimensional ℝ E] [Nonempty κ]
    [DecidableEq κ] {E₀ : Face Q} (hQ : PolytopeSet Q) (hc : CentralAt 0 Q) (hfull : FullDim Q)
    (hF : IsFullFacet F) (hφ : polarFace Q (F : Set E) = {φ})
    (hR : ∀ j, (R j).rank + 1 = finrank ℝ E) (hRF : ∀ j, R j ≤ F)
    (hψ : ∀ j, polarFace Q (R j : Set E) = segment ℝ φ (ψ j))
    (hD : Pairwise fun j j' ↦ Disjoint (extremePoints ℝ (F : Set E) \ extremePoints ℝ (R j : Set E))
      (extremePoints ℝ (F : Set E) \ extremePoints ℝ (R j' : Set E)))
    (hE₀ : (E₀ : Set E) = ⋂ j, (R j : Set E)) (hrank : E₀.rank + Fintype.card κ = finrank ℝ E)
    (S T : Finset κ) :
    IsEdge (polar Q) (φ + ∑ j ∈ S, (ψ j - φ)) (φ + ∑ j ∈ T, (ψ j - φ)) ↔
      (symmDiff S T).card = 1 := by
  have hext := CentralAt.extremePoints_polarFace_eq_range hQ hc hfull hF hφ hR hRF hψ hD hE₀ hrank
  have hmem : ∀ S : Finset κ, φ + ∑ j ∈ S, (ψ j - φ) ∈ polarFace Q (E₀ : Set E) := fun S ↦
    (show φ + ∑ j ∈ S, (ψ j - φ) ∈ extremePoints ℝ (polarFace Q (E₀ : Set E)) from
      hext ▸ ⟨S, rfl⟩).1
  rw [← isEdge_face_iff (OrderDual.ofDual (polarFaceEquiv hQ (hc.core_zero hQ hfull) E₀))
    (hmem S) (hmem T)]
  change IsEdge (polarFace Q (E₀ : Set E)) _ _ ↔ _
  rw [CentralAt.polarFace_eq_image_Icc hQ hc hfull hF hφ hR hRF hψ hD hE₀ hrank]
  exact isEdge_image_Icc (CentralAt.linearIndependent_sub hQ hc hfull hF hφ hR hRF hψ hD) φ S T

end CubeFaces

/-! ### Two ridges with disjoint complements -/

section SquareReduction

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {Q : Set E} {F : Face Q}
  {R₁ R₂ : Face Q} {ψ₁ ψ₂ : Module.Dual ℝ E}

private theorem fin2_hR (h₁ : R₁.rank + 1 = finrank ℝ E) (h₂ : R₂.rank + 1 = finrank ℝ E) :
    ∀ j : Fin 2, (![R₁, R₂] j).rank + 1 = finrank ℝ E := fun j ↦ by
  fin_cases j <;> simpa

private theorem fin2_hRF (h₁ : R₁ ≤ F) (h₂ : R₂ ≤ F) : ∀ j : Fin 2, ![R₁, R₂] j ≤ F := fun j ↦ by
  fin_cases j <;> simpa

private theorem fin2_hψ {φ : Module.Dual ℝ E} (h₁ : polarFace Q (R₁ : Set E) = segment ℝ φ ψ₁)
    (h₂ : polarFace Q (R₂ : Set E) = segment ℝ φ ψ₂) :
    ∀ j : Fin 2, polarFace Q (![R₁, R₂] j : Set E) = segment ℝ φ (![ψ₁, ψ₂] j) := fun j ↦ by
  fin_cases j <;> simpa

private theorem fin2_hD
    (hD : Disjoint (extremePoints ℝ (F : Set E) \ extremePoints ℝ (R₁ : Set E))
      (extremePoints ℝ (F : Set E) \ extremePoints ℝ (R₂ : Set E))) :
    Pairwise fun j j' : Fin 2 ↦
      Disjoint (extremePoints ℝ (F : Set E) \ extremePoints ℝ (![R₁, R₂] j : Set E))
        (extremePoints ℝ (F : Set E) \ extremePoints ℝ (![R₁, R₂] j' : Set E)) := by
  intro j j' hjj'
  fin_cases j <;> fin_cases j' <;> simp_all [Disjoint.symm]

private theorem fin2_hE₀ {E₀ : Face Q} (h : (E₀ : Set E) = (R₁ : Set E) ∩ (R₂ : Set E)) :
    (E₀ : Set E) = ⋂ j : Fin 2, (![R₁, R₂] j : Set E) := by
  rw [h]
  ext x
  simp [Fin.forall_fin_two]

private theorem fin2_hrank {E₀ : Face Q} (h : E₀.rank + 2 = finrank ℝ E) :
    E₀.rank + Fintype.card (Fin 2) = finrank ℝ E := by
  simpa using h

/-- The four subsets of `Fin 2` give the four points `φ`, `ψ₁`, `ψ₂`, `ψ₁ + ψ₂ - φ`. -/
private theorem range_finset_fin_two {V : Type*} [AddCommGroup V] (φ ψ₁ ψ₂ : V) :
    (range fun S : Finset (Fin 2) ↦ φ + ∑ j ∈ S, (![ψ₁, ψ₂] j - φ)) =
      {φ, ψ₁, ψ₂, ψ₁ + ψ₂ - φ} := by
  have key : ∀ S : Finset (Fin 2), S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = Finset.univ := by decide
  ext x
  simp only [mem_range, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨S, rfl⟩
    rcases key S with rfl | rfl | rfl | rfl
    · simp
    · simp
    · simp
    · right; right; right; simp [Fin.sum_univ_two]; abel
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨∅, by simp⟩
    · exact ⟨{0}, by simp⟩
    · exact ⟨{1}, by simp⟩
    · exact ⟨Finset.univ, by simp [Fin.sum_univ_two]; abel⟩

end SquareReduction

section Square

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {Q : Set E}
  {F : Face Q} {φ : Module.Dual ℝ E} {R₁ R₂ : Face Q} {ψ₁ ψ₂ : Module.Dual ℝ E} {E₀ : Face Q}
  (hQ : PolytopeSet Q) (hc : CentralAt 0 Q) (hfull : FullDim Q) (hF : IsFullFacet F)
  (hφ : polarFace Q (F : Set E) = {φ})
  (hR₁ : R₁.rank + 1 = finrank ℝ E) (hR₂ : R₂.rank + 1 = finrank ℝ E)
  (hRF₁ : R₁ ≤ F) (hRF₂ : R₂ ≤ F)
  (hψ₁ : polarFace Q (R₁ : Set E) = segment ℝ φ ψ₁)
  (hψ₂ : polarFace Q (R₂ : Set E) = segment ℝ φ ψ₂)
  (hD : Disjoint (extremePoints ℝ (F : Set E) \ extremePoints ℝ (R₁ : Set E))
    (extremePoints ℝ (F : Set E) \ extremePoints ℝ (R₂ : Set E)))
  (hE₀ : (E₀ : Set E) = (R₁ : Set E) ∩ (R₂ : Set E)) (hrank : E₀.rank + 2 = finrank ℝ E)

include hQ hc hfull hF hφ hR₁ hR₂ hRF₁ hRF₂ hψ₁ hψ₂ hD hE₀ hrank

omit hE₀ hrank in
/-- `κ = Fin 2` of the injectivity of `A`: `S ↦ φ + ∑ j ∈ S, (ψ j - φ)` is injective. -/
private theorem injective_square :
    Function.Injective fun S : Finset (Fin 2) ↦ φ + ∑ j ∈ S, (![ψ₁, ψ₂] j - φ) :=
  injective_add_sum_finset (CentralAt.linearIndependent_sub hQ hc hfull hF hφ (fin2_hR hR₁ hR₂)
    (fin2_hRF hRF₁ hRF₂) (fin2_hψ hψ₁ hψ₂) (fin2_hD hD)) φ

/-- `κ = Fin 2` of the edge criterion. -/
private theorem isEdge_square (S T : Finset (Fin 2)) :
    IsEdge (polar Q) (φ + ∑ j ∈ S, (![ψ₁, ψ₂] j - φ)) (φ + ∑ j ∈ T, (![ψ₁, ψ₂] j - φ)) ↔
      (symmDiff S T).card = 1 :=
  CentralAt.isEdge_polar_iff_card_symmDiff_eq_one hQ hc hfull hF hφ (fin2_hR hR₁ hR₂)
    (fin2_hRF hRF₁ hRF₂) (fin2_hψ hψ₁ hψ₂) (fin2_hD hD) (fin2_hE₀ hE₀) (fin2_hrank hrank) S T

/-- `κ = Fin 2` of the vertex description. -/
private theorem extremePoints_square :
    extremePoints ℝ (polarFace Q (E₀ : Set E)) =
      range fun S : Finset (Fin 2) ↦ φ + ∑ j ∈ S, (![ψ₁, ψ₂] j - φ) :=
  CentralAt.extremePoints_polarFace_eq_range hQ hc hfull hF hφ (fin2_hR hR₁ hR₂)
    (fin2_hRF hRF₁ hRF₂) (fin2_hψ hψ₁ hψ₂) (fin2_hD hD) (fin2_hE₀ hE₀) (fin2_hrank hrank)

/-- Part (a): the polar face `E₀^◇` has exactly the vertices `φ`, `ψ₁`, `ψ₂`
and `ψ₁ + ψ₂ - φ`. -/
theorem CentralAt.extremePoints_polarFace_inter_eq :
    extremePoints ℝ (polarFace Q (E₀ : Set E)) = {φ, ψ₁, ψ₂, ψ₁ + ψ₂ - φ} := by
  rw [extremePoints_square hQ hc hfull hF hφ hR₁ hR₂ hRF₁ hRF₂ hψ₁ hψ₂ hD hE₀ hrank,
    range_finset_fin_two]

/-- Part (a): the four vertices of `E₀^◇` are pairwise distinct. -/
theorem CentralAt.ncard_extremePoints_polarFace_inter :
    (extremePoints ℝ (polarFace Q (E₀ : Set E))).ncard = 4 := by
  rw [extremePoints_square hQ hc hfull hF hφ hR₁ hR₂ hRF₁ hRF₂ hψ₁ hψ₂ hD hE₀ hrank,
    Set.ncard_range_of_injective
      (injective_square hQ hc hfull hF hφ hR₁ hR₂ hRF₁ hRF₂ hψ₁ hψ₂ hD)]
  simp [Nat.card_eq_fintype_card, Fintype.card_finset]

omit hE₀ hrank in
/-- Part (b): the corner `w = ψ₁ + ψ₂ - φ` differs from `φ`. -/
theorem CentralAt.add_sub_ne : ψ₁ + ψ₂ - φ ≠ φ := by
  intro h
  have := injective_square hQ hc hfull hF hφ hR₁ hR₂ hRF₁ hRF₂ hψ₁ hψ₂ hD
    (a₁ := Finset.univ) (a₂ := ∅) (by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Finset.sum_empty,
        add_zero]
      exact (by abel : φ + (ψ₁ - φ + (ψ₂ - φ)) = ψ₁ + ψ₂ - φ).trans h)
  exact Finset.univ_nonempty.ne_empty this

/-- Part (b): the corner `w = ψ₁ + ψ₂ - φ` is not adjacent to `φ` in `Q°`. -/
theorem CentralAt.not_isEdge_polar_add_sub : ¬ IsEdge (polar Q) φ (ψ₁ + ψ₂ - φ) := by
  intro h
  have h' := (isEdge_square hQ hc hfull hF hφ hR₁ hR₂ hRF₁ hRF₂ hψ₁ hψ₂ hD hE₀ hrank ∅
    Finset.univ).1 (by convert h using 2 <;> simp [Fin.sum_univ_two]; abel)
  exact absurd h' (by decide)

/-- Part (b): if `E₀` is nonempty, `w ≠ -φ`. -/
theorem CentralAt.add_sub_ne_neg (hne : (E₀ : Set E).Nonempty) : ψ₁ + ψ₂ - φ ≠ -φ := by
  intro h
  obtain ⟨x, hx⟩ := hne
  have hw : ψ₁ + ψ₂ - φ ∈ polarFace Q (E₀ : Set E) := by
    have : ψ₁ + ψ₂ - φ ∈ extremePoints ℝ (polarFace Q (E₀ : Set E)) := by
      rw [CentralAt.extremePoints_polarFace_inter_eq hQ hc hfull hF hφ hR₁ hR₂ hRF₁ hRF₂ hψ₁ hψ₂
        hD hE₀ hrank]
      simp
    exact this.1
  have hxF : x ∈ (F : Set E) := hRF₁ (by rw [hE₀] at hx; exact hx.1)
  have h1 : φ x = 1 := by
    have : φ ∈ polarFace Q (F : Set E) := by rw [hφ]; exact mem_singleton φ
    exact this.2 x hxF
  have h2 := hw.2 x hx
  rw [h] at h2
  simp [h1] at h2
  norm_num at h2

/-- `ψ₁` is adjacent to `φ` in `Q°`. -/
private theorem isEdge_square_left : IsEdge (polar Q) φ ψ₁ := by
  have := (isEdge_square hQ hc hfull hF hφ hR₁ hR₂ hRF₁ hRF₂ hψ₁ hψ₂ hD hE₀ hrank ∅ {0}).2
    (by decide)
  convert this using 2 <;> simp

/-- `ψ₂` is adjacent to `φ` in `Q°`. -/
private theorem isEdge_square_right : IsEdge (polar Q) φ ψ₂ := by
  have := (isEdge_square hQ hc hfull hF hφ hR₁ hR₂ hRF₁ hRF₂ hψ₁ hψ₂ hD hE₀ hrank ∅ {1}).2
    (by decide)
  convert this using 2 <;> simp

omit hF hφ hR₁ hR₂ hRF₁ hRF₂ hψ₁ hψ₂ hD hE₀ hrank in
/-- The ridge `R` is determined by its dual vertex `ψ_R`. -/
private theorem eq_of_psi_eq {R R' : Face Q} {ψ ψ' : Module.Dual ℝ E}
    (h : polarFace Q (R : Set E) = segment ℝ φ ψ) (h' : polarFace Q (R' : Set E) = segment ℝ φ ψ')
    (hψ : ψ = ψ') : R = R' := by
  have hpf : polarFace Q (R : Set E) = polarFace Q (R' : Set E) := by rw [h, h', hψ]
  have : (OrderDual.ofDual (polarFaceEquiv hQ (hc.core_zero hQ hfull) R) : Face (polar Q)) =
      OrderDual.ofDual (polarFaceEquiv hQ (hc.core_zero hQ hfull) R') := SetLike.coe_injective hpf
  exact (polarFaceEquiv hQ (hc.core_zero hQ hfull)).injective this

/-- Part (c): the corner `w = ψ₁ + ψ₂ - φ` determines the pair `{R₁, R₂}`.
Here `R₁' R₂' ψ₁' ψ₂' E₀'` satisfy the same hypotheses as `R₁ R₂ ψ₁ ψ₂ E₀`. -/
theorem CentralAt.eq_or_eq_of_add_sub_eq {R₁' R₂' : Face Q} {ψ₁' ψ₂' : Module.Dual ℝ E}
    {E₀' : Face Q} (hR₁' : R₁'.rank + 1 = finrank ℝ E) (hR₂' : R₂'.rank + 1 = finrank ℝ E)
    (hRF₁' : R₁' ≤ F) (hRF₂' : R₂' ≤ F)
    (hψ₁' : polarFace Q (R₁' : Set E) = segment ℝ φ ψ₁')
    (hψ₂' : polarFace Q (R₂' : Set E) = segment ℝ φ ψ₂')
    (hD' : Disjoint (extremePoints ℝ (F : Set E) \ extremePoints ℝ (R₁' : Set E))
      (extremePoints ℝ (F : Set E) \ extremePoints ℝ (R₂' : Set E)))
    (hE₀' : (E₀' : Set E) = (R₁' : Set E) ∩ (R₂' : Set E)) (hrank' : E₀'.rank + 2 = finrank ℝ E)
    (hw : ψ₁ + ψ₂ - φ = ψ₁' + ψ₂' - φ) :
    (R₁ = R₁' ∧ R₂ = R₂') ∨ (R₁ = R₂' ∧ R₂ = R₁') := by
  have h0 := hc.core_zero hQ hfull
  have hext := CentralAt.extremePoints_polarFace_inter_eq hQ hc hfull hF hφ hR₁ hR₂ hRF₁ hRF₂
    hψ₁ hψ₂ hD hE₀ hrank
  have hext' := CentralAt.extremePoints_polarFace_inter_eq hQ hc hfull hF hφ hR₁' hR₂' hRF₁' hRF₂'
    hψ₁' hψ₂' hD' hE₀' hrank'
  rw [← hw] at hext'
  have hnot := CentralAt.not_isEdge_polar_add_sub hQ hc hfull hF hφ hR₁ hR₂ hRF₁ hRF₂ hψ₁ hψ₂ hD
    hE₀ hrank
  have hne := CentralAt.add_sub_ne hQ hc hfull hF hφ hR₁ hR₂ hRF₁ hRF₂ hψ₁ hψ₂ hD
  have hrk : ∀ {E₀ : Face Q}, E₀.rank + 2 = finrank ℝ E →
      (OrderDual.ofDual (polarFaceEquiv hQ h0 E₀)).rank = 3 := fun hr ↦ by
    simpa using CentralAt.rank_polarFaceEquiv_eq_card_add_one (κ := Fin 2) hQ hc hfull
      (fin2_hrank hr)
  have hCC : OrderDual.ofDual (polarFaceEquiv hQ h0 E₀) =
      OrderDual.ofDual (polarFaceEquiv hQ h0 E₀') :=
    Face.eq_of_not_isEdge (hQ.polytopeSet_polar h0) (hrk hrank) (hrk hrank')
      (x := φ) (y := ψ₁ + ψ₂ - φ) (by rw [coe_polarFaceEquiv, hext]; simp)
      (by rw [coe_polarFaceEquiv, hext]; simp) (by rw [coe_polarFaceEquiv, hext']; simp)
      (by rw [coe_polarFaceEquiv, hext']; simp) hne.symm hnot
  have hpf : polarFace Q (E₀ : Set E) = polarFace Q (E₀' : Set E) :=
    congrArg (fun C : Face (polar Q) ↦ (C : Set (Module.Dual ℝ E))) hCC
  rw [hpf, hext'] at hext
  have hmem : ∀ ψ, IsEdge (polar Q) φ ψ → ψ ∈ ({φ, ψ₁, ψ₂, ψ₁ + ψ₂ - φ} : Set (Module.Dual ℝ E)) →
      ψ = ψ₁' ∨ ψ = ψ₂' := fun ψ he hψ ↦ by
    rw [← hext] at hψ
    simp only [mem_insert_iff, mem_singleton_iff] at hψ
    rcases hψ with rfl | h | h | rfl
    · exact absurd rfl (isEdge_iff_isFaceOf_segment.1 he).1
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd he hnot
  have h₁ := hmem ψ₁ (isEdge_square_left hQ hc hfull hF hφ hR₁ hR₂ hRF₁ hRF₂ hψ₁ hψ₂ hD hE₀ hrank)
    (by simp)
  have h₂ := hmem ψ₂ (isEdge_square_right hQ hc hfull hF hφ hR₁ hR₂ hRF₁ hRF₂ hψ₁ hψ₂ hD hE₀ hrank)
    (by simp)
  have h12 : ψ₁ ≠ ψ₂ := fun h ↦ by
    have := injective_square hQ hc hfull hF hφ hR₁ hR₂ hRF₁ hRF₂ hψ₁ hψ₂ hD
      (a₁ := {0}) (a₂ := {1}) (by simpa using h)
    exact absurd this (by decide)
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact absurd (h₁.trans h₂.symm) h12
  · exact Or.inl ⟨eq_of_psi_eq hQ hc hfull hψ₁ hψ₁' h₁, eq_of_psi_eq hQ hc hfull hψ₂ hψ₂' h₂⟩
  · exact Or.inr ⟨eq_of_psi_eq hQ hc hfull hψ₁ hψ₂' h₁, eq_of_psi_eq hQ hc hfull hψ₂ hψ₁' h₂⟩
  · exact absurd (h₁.trans h₂.symm) h12

omit hφ in
/-- Part (a), in the cube section: for representatives `v` inside the full
facet `F` with `ev_v φ = 1`, the vertices of `E₀^◇` map to `𝟙`, `𝟙 + δ₁`, `𝟙 + δ₂` and
`𝟙 + δ₁ + δ₂`, where `𝟙 + δ_j = ev_v ψ_j`. The hypothesis `hφ : F^◇ = {φ}` is recovered from `hφ'`
(`IsAntipodalReps.evalMap_eq_one_iff`). -/
theorem IsAntipodalReps.image_evalMap_extremePoints_polarFace_inter {ι : Type*} {v : ι → E}
    (h : IsAntipodalReps Q v) (hvF : ∀ i, v i ∈ (F : Set E))
    (hφ' : CubeSection.evalMap v φ = 1) :
    CubeSection.evalMap v '' extremePoints ℝ (polarFace Q (E₀ : Set E)) =
      {1, CubeSection.evalMap v ψ₁, CubeSection.evalMap v ψ₂,
        CubeSection.evalMap v ψ₁ + CubeSection.evalMap v ψ₂ - 1} := by
  have hφ : polarFace Q (F : Set E) = {φ} := (h.evalMap_eq_one_iff hQ hc hfull hF.1 hvF).1 hφ'
  rw [CentralAt.extremePoints_polarFace_inter_eq hQ hc hfull hF hφ hR₁ hR₂ hRF₁ hRF₂ hψ₁ hψ₂ hD
    hE₀ hrank]
  simp only [image_insert_eq, image_singleton, map_add, map_sub, hφ']

end Square

end KalaiD5
