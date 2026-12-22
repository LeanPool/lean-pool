/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.CombModels
public import LeanPool.KalaiD5.Geometry.FaceStructure
public import LeanPool.KalaiD5.Geometry.PolarFaceEquiv
public import LeanPool.KalaiD5.Geometry.SimplexFaces
public import LeanPool.KalaiD5.LocalGeometry.SectionGapInputs

/-!
# The three-line section model

Representatives are a family `v : Fin 7 → E`; the indices `0, …, 6` stand for the letters
`a, b, c, d₁, d₂, d₃, d₄`. No fourteen-vertex or face-count hypothesis is assumed.

* `CubeSection.coe_rowSpace_eq_of_flips`: if `ev_v φ = 1` and the four flips `ψ_D` have
  `ev_v ψ_D = 1 - 2 · 1_D` for `D = ac, bc, d₁d₃, d₂d₃`, then
  `L_v = {z | z₆ = z₀ + z₁ - z₂ = z₃ + z₄ - z₅}`. The five vectors
  `ev_v φ`, `ev_v ψ_D` are linearly independent in `L_v`, which has dimension `5`.
* `IsAntipodalReps.abs_apply_six_eq_one`: under the model, every vertex `χ` of `Q°` has
  `|χ (v 6)| = 1`. A vertex has at least five tight coordinates
  (`IsAntipodalReps.finrank_le_ncard_of_mem_extremePoints_polar`); a signed sum of three numbers
  `±1` is odd, so if `|z₆| < 1` neither triple `{0, 1, 2}`, `{3, 4, 5}` is fully tight.
* `IsAntipodalReps.exists_isFullFacet_combEquiv_two_two`: under the model, the polar face
  `{v 6}^◇` is a full facet of `Q°` of type `Δ₂ × Δ₂`. Its image under `ev_v` is `Ψ (T × T)` for
  the triangle `T = conv {(1, 1, 1), (1, -1, -1), (-1, 1, -1)} = {p ∈ [-1, 1]³ | p₀ + p₁ - p₂ = 1}`
  and the injective affine map `Ψ (p, q) = (p₀, p₁, p₂, q₀, q₁, q₂, 1)`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-! ### The row space from four flips -/

namespace CubeSection

/-- **Three-line model**: if `v` spans the
five-dimensional space `E`, `ev_v φ = 1`, and the flips `ψ₁, …, ψ₄` have `ev_v ψ_D = 1 - 2 · 1_D`
for `D = {0, 2}, {1, 2}, {3, 5}, {4, 5}` (that is `ac, bc, d₁d₃, d₂d₃`), then the row space is
`L_v = {z | z 6 = z 0 + z 1 - z 2 = z 3 + z 4 - z 5}`. The five vectors `ev_v φ`, `ev_v ψ_D` are
linearly independent (coordinates `6, 0, 1, 3, 4`), so they span `L_v`, of dimension `5`
(`CubeSection.finrank_rowSpace`); each satisfies the two relations, and every solution is an
explicit combination of them. -/
theorem coe_rowSpace_eq_of_flips [FiniteDimensional ℝ E] {v : Fin 7 → E}
    (hv : Submodule.span ℝ (Set.range v) = ⊤) (h5 : finrank ℝ E = 5)
    {φ ψ₁ ψ₂ ψ₃ ψ₄ : Module.Dual ℝ E} (hφ : CubeSection.evalMap v φ = 1)
    (hψ₁ : CubeSection.evalMap v ψ₁ = ![-1, 1, -1, 1, 1, 1, 1])
    (hψ₂ : CubeSection.evalMap v ψ₂ = ![1, -1, -1, 1, 1, 1, 1])
    (hψ₃ : CubeSection.evalMap v ψ₃ = ![1, 1, 1, -1, 1, -1, 1])
    (hψ₄ : CubeSection.evalMap v ψ₄ = ![1, 1, 1, 1, -1, -1, 1]) :
    (CubeSection.rowSpace v : Set (Fin 7 → ℝ)) =
      {z | z 6 = z 0 + z 1 - z 2 ∧ z 6 = z 3 + z 4 - z 5} := by
  set e : Fin 5 → Fin 7 → ℝ := ![1, ![-1, 1, -1, 1, 1, 1, 1], ![1, -1, -1, 1, 1, 1, 1],
    ![1, 1, 1, -1, 1, -1, 1], ![1, 1, 1, 1, -1, -1, 1]] with he
  have hmem : ∀ k, e k ∈ rowSpace v := by
    intro k
    rw [mem_rowSpace]
    fin_cases k
    exacts [⟨φ, hφ⟩, ⟨ψ₁, hψ₁⟩, ⟨ψ₂, hψ₂⟩, ⟨ψ₃, hψ₃⟩, ⟨ψ₄, hψ₄⟩]
  have hind : LinearIndependent ℝ e := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hc : ∀ i : Fin 7, ∑ k, g k * e k i = 0 := fun i ↦ by
      simpa using congrFun hg i
    have h6 := hc 6
    have h0 := hc 0
    have h1 := hc 1
    have h3 := hc 3
    have h4 := hc 4
    simp only [Fin.sum_univ_five, he] at h6 h0 h1 h3 h4
    simp at h6 h0 h1 h3 h4
    intro k
    fin_cases k <;> simp <;> linarith
  have hspan : Submodule.span ℝ (Set.range e) = rowSpace v := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨k, rfl⟩
      exact hmem k
    · rw [finrank_span_eq_card hind, finrank_rowSpace hv, h5, Fintype.card_fin]
  rw [← hspan]
  ext z
  simp only [SetLike.mem_coe, mem_ofPred_eq, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    simp [Fin.sum_univ_five, he]
    constructor <;> ring
  · rintro ⟨h₁, h₂⟩
    refine ⟨![z 6 + (z 0 + z 1 + z 3 + z 4 - 4 * z 6) / 2, -(z 0 - z 6) / 2, -(z 1 - z 6) / 2,
      -(z 3 - z 6) / 2, -(z 4 - z 6) / 2], ?_⟩
    funext i
    simp only [Fin.sum_univ_five, he, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> simp <;> linarith

end CubeSection

namespace IsAntipodalReps

variable {Q : Set E} {v : Fin 7 → E}

/-- A signed sum `x + y - w` of three numbers `±1` is not in the open interval `(-1, 1)`. -/
private theorem not_abs_lt_one_of_add_sub {x y w t : ℝ} (hx : |x| = 1) (hy : |y| = 1)
    (hw : |w| = 1) (ht : t = x + y - w) (hlt : |t| < 1) : False := by
  rw [abs_lt] at hlt
  rcases (abs_eq zero_le_one).1 hx with rfl | rfl <;>
    rcases (abs_eq zero_le_one).1 hy with rfl | rfl <;>
    rcases (abs_eq zero_le_one).1 hw with rfl | rfl <;>
    · subst ht; norm_num at hlt

/-- Among three propositions, not all true, at most two hold. -/
private theorem ite_add_ite_add_ite_le_two {p q r : Prop} [Decidable p] [Decidable q] [Decidable r]
    (h : ¬ (p ∧ q ∧ r)) :
    ((if p then 1 else 0) + (if q then 1 else 0) + (if r then 1 else 0) : ℕ) ≤ 2 := by
  split_ifs <;> simp_all

/-- **No vertex off the levels `z₆ = ±1`**: under the three-line
model of the row space, every vertex `χ` of `Q°` has `|χ (v 6)| = 1`. The vertex has at least
`dim E = 5` tight coordinates (`finrank_le_ncard_of_mem_extremePoints_polar`). If `|χ (v 6)| < 1`,
then `6` is not tight, and neither triple `{0, 1, 2}`, `{3, 4, 5}` is fully tight, since
`z 0 + z 1 - z 2` would be a signed sum of three numbers `±1`; so at most four coordinates are
tight. -/
theorem abs_apply_six_eq_one [FiniteDimensional ℝ E] (h : IsAntipodalReps Q v)
    (hQ : PolytopeSet Q) (h5 : finrank ℝ E = 5)
    (hL : ∀ z ∈ CubeSection.rowSpace v, z 6 = z 0 + z 1 - z 2 ∧ z 6 = z 3 + z 4 - z 5)
    {χ : Module.Dual ℝ E} (hχ : χ ∈ extremePoints ℝ (polar Q)) : |χ (v 6)| = 1 := by
  classical
  have hle : ∀ i, |χ (v i)| ≤ 1 := by
    have := hχ.1
    rw [h.polar_eq hQ] at this
    exact this
  obtain ⟨hz₁, hz₂⟩ := hL (CubeSection.evalMap v χ) ⟨χ, rfl⟩
  simp only [CubeSection.evalMap_apply] at hz₁ hz₂
  by_contra hne
  have hlt : |χ (v 6)| < 1 := lt_of_le_of_ne (hle 6) hne
  have hJ := h.finrank_le_ncard_of_mem_extremePoints_polar hQ hχ
  rw [h5, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Finset.card_filter,
    Fin.sum_univ_seven] at hJ
  have ht₁ : ¬ (|χ (v 0)| = 1 ∧ |χ (v 1)| = 1 ∧ |χ (v 2)| = 1) := fun ⟨h0, h1, h2⟩ ↦
    not_abs_lt_one_of_add_sub h0 h1 h2 hz₁ hlt
  have ht₂ : ¬ (|χ (v 3)| = 1 ∧ |χ (v 4)| = 1 ∧ |χ (v 5)| = 1) := fun ⟨h3, h4, h5⟩ ↦
    not_abs_lt_one_of_add_sub h3 h4 h5 hz₂ hlt
  have hs₁ := ite_add_ite_add_ite_le_two ht₁
  have hs₂ := ite_add_ite_add_ite_le_two ht₂
  simp only [hne, ↓reduceIte] at hJ
  omega

/-! ### The full facet `{v 6}^◇` -/

/-- The triangle `T = conv {(1, 1, 1), (1, -1, -1), (-1, 1, -1)}`. -/
private def triPoints : Fin 3 → Fin 3 → ℝ :=
  ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1]]

/-- The three corners of `T` are affinely independent. -/
private theorem affineIndependent_triPoints : AffineIndependent ℝ triPoints := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw hv
  rw [Finset.weightedVSub_eq_linear_combination _ hw] at hv
  have hc : ∀ i : Fin 3, ∑ k, w k * triPoints k i = 0 := fun i ↦ by
    simpa using congrFun hv i
  have h0 := hc 0
  have h1 := hc 1
  simp only [Fin.sum_univ_three, triPoints] at h0 h1 hw
  simp at h0 h1
  intro k
  fin_cases k <;> simp <;> linarith

/-- The triangle `T` as an affine `2`-simplex. -/
private noncomputable def triSimplex : Affine.Simplex ℝ (Fin 3 → ℝ) 2 :=
  ⟨triPoints, affineIndependent_triPoints⟩

/-- `T = {p ∈ [-1, 1]³ | p₀ + p₁ - p₂ = 1}`: the corners lie in this convex set, and a point `p`
of it is the convex combination with weights `(p₀ + p₁) / 2`, `(1 - p₁) / 2`, `(1 - p₀) / 2`. -/
private theorem closedInterior_triSimplex :
    triSimplex.closedInterior = {p : Fin 3 → ℝ | p ∈ Icc (-1) 1 ∧ p 0 + p 1 - p 2 = 1} := by
  rw [← Affine.Simplex.convexHull_eq_closedInterior]
  change convexHull ℝ (range triPoints) = _
  refine Subset.antisymm (convexHull_min ?_ ?_) ?_
  · rintro _ ⟨k, rfl⟩
    refine ⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, ?_⟩ <;>
      fin_cases k <;> (try fin_cases i) <;> simp [triPoints]
  · exact (convex_Icc _ _).inter (convex_hyperplane (f := fun p : Fin 3 → ℝ ↦ p 0 + p 1 - p 2)
      ⟨fun p q ↦ by simp only [Pi.add_apply]; ring, fun c p ↦ by
        simp only [Pi.smul_apply, smul_eq_mul]; ring⟩ 1)
  · rintro p ⟨⟨hlo, hhi⟩, hp⟩
    have hlo2 : -1 ≤ p 2 := by simpa using hlo 2
    have hhi0 : p 0 ≤ 1 := by simpa using hhi 0
    have hhi1 : p 1 ≤ 1 := by simpa using hhi 1
    have := (convex_convexHull ℝ (range triPoints)).sum_mem (t := Finset.univ)
      (w := ![(p 0 + p 1) / 2, (1 - p 1) / 2, (1 - p 0) / 2]) (z := triPoints)
      (fun k _ ↦ by fin_cases k <;> simp <;> linarith)
      (by simp [Fin.sum_univ_three]; ring)
      (fun k _ ↦ subset_convexHull ℝ _ ⟨k, rfl⟩)
    convert this using 1
    funext i
    simp only [Fin.sum_univ_three, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, triPoints]
    fin_cases i <;> simp <;> linarith

/-- The linear part of `Ψ`: `(p, q) ↦ (p₀, p₁, p₂, q₀, q₁, q₂, 0)`. -/
private noncomputable def psiLinear : (Fin 3 → ℝ) × (Fin 3 → ℝ) →ₗ[ℝ] (Fin 7 → ℝ) where
  toFun pq := ![pq.1 0, pq.1 1, pq.1 2, pq.2 0, pq.2 1, pq.2 2, 0]
  map_add' a b := by
    funext i
    fin_cases i <;> simp
  map_smul' c a := by
    funext i
    fin_cases i <;> simp

/-- The injective affine map `Ψ (p, q) = (p₀, p₁, p₂, q₀, q₁, q₂, 1)`. -/
private noncomputable def psi : (Fin 3 → ℝ) × (Fin 3 → ℝ) →ᵃ[ℝ] (Fin 7 → ℝ) where
  toFun pq := ![pq.1 0, pq.1 1, pq.1 2, pq.2 0, pq.2 1, pq.2 2, 1]
  linear := psiLinear
  map_vadd' pq d := by
    funext i
    fin_cases i <;> simp [psiLinear]

private theorem psi_apply (pq : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    psi pq = ![pq.1 0, pq.1 1, pq.1 2, pq.2 0, pq.2 1, pq.2 2, 1] := rfl

private theorem psi_injective : Function.Injective psi := by
  rintro ⟨p, q⟩ ⟨p', q'⟩ hpq
  rw [psi_apply, psi_apply] at hpq
  have hc := fun i ↦ congrFun hpq i
  have h0 := hc 0; have h1 := hc 1; have h2 := hc 2
  have h3 := hc 3; have h4 := hc 4; have h5 := hc 5
  simp at h0 h1 h2 h3 h4 h5
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;> fin_cases i <;> simpa

/-- Under the three-line model, `ev_v` maps `{v 6}^◇` onto `Ψ (T × T)`. -/
private theorem image_evalMap_polarFace_eq (h : IsAntipodalReps Q v) (hQ : PolytopeSet Q)
    (hL : (CubeSection.rowSpace v : Set (Fin 7 → ℝ)) =
      {z | z 6 = z 0 + z 1 - z 2 ∧ z 6 = z 3 + z 4 - z 5}) :
    CubeSection.evalMap v '' polarFace Q {v 6} =
      psi '' (triSimplex.closedInterior ×ˢ triSimplex.closedInterior) := by
  have hpolar := h.polar_eq hQ
  rw [closedInterior_triSimplex]
  ext z
  constructor
  · rintro ⟨χ, ⟨hχ, hχ6⟩, rfl⟩
    have h6 : χ (v 6) = 1 := hχ6 _ rfl
    rw [hpolar] at hχ
    have hrow : CubeSection.evalMap v χ ∈ (CubeSection.rowSpace v : Set (Fin 7 → ℝ)) :=
      ⟨χ, rfl⟩
    rw [hL] at hrow
    obtain ⟨hz₁, hz₂⟩ := hrow
    simp only [CubeSection.evalMap_apply] at hz₁ hz₂
    have hb := fun i ↦ abs_le.1 (hχ i)
    refine ⟨(![χ (v 0), χ (v 1), χ (v 2)], ![χ (v 3), χ (v 4), χ (v 5)]), ⟨⟨⟨?_, ?_⟩, ?_⟩,
      ⟨⟨?_, ?_⟩, ?_⟩⟩, ?_⟩
    · intro i; fin_cases i <;> simp [(hb _).1]
    · intro i; fin_cases i <;> simp [(hb _).2]
    · simp; linarith
    · intro i; fin_cases i <;> simp [(hb _).1]
    · intro i; fin_cases i <;> simp [(hb _).2]
    · simp; linarith
    · rw [psi_apply]
      funext i
      fin_cases i <;> simp [h6]
  · rintro ⟨⟨p, q⟩, ⟨⟨⟨hplo, hphi⟩, hp⟩, ⟨⟨hqlo, hqhi⟩, hq⟩⟩, rfl⟩
    have hrow : psi (p, q) ∈ (CubeSection.rowSpace v : Set (Fin 7 → ℝ)) := by
      rw [hL, psi_apply]
      simp
      constructor <;> linarith
    have hb : ∀ i, (-1 ≤ p i ∧ p i ≤ 1) ∧ -1 ≤ q i ∧ q i ≤ 1 := fun i ↦
      ⟨⟨by simpa using hplo i, by simpa using hphi i⟩, by simpa using hqlo i, by simpa using hqhi i⟩
    obtain ⟨χ, hχ⟩ := CubeSection.mem_rowSpace.1 hrow
    have hval : ∀ i, χ (v i) = psi (p, q) i := fun i ↦ by
      rw [← hχ, CubeSection.evalMap_apply]
    refine ⟨χ, ⟨?_, ?_⟩, hχ⟩
    · rw [hpolar]
      intro i
      rw [hval, psi_apply, abs_le]
      fin_cases i <;> simp [hb]
    · rintro _ rfl
      rw [hval, psi_apply]
      simp

/-- **The facet**: under the three-line model of the row space,
the polar face `G = {v 6}^◇` of the vertex `v 6` is a full facet of `Q°` of type `Δ₂ × Δ₂`.
Its rank is `6 - 1 = 5` (`rank_add_rank_polarFaceEquiv`); it is full since every vertex `χ` of
`Q°` has `χ (v 6) = ±1` (`abs_apply_six_eq_one`) and `Q°` is centrally symmetric; and `ev_v`, an
injective linear map, sends `G` onto `Ψ (T × T)` for the triangle `T` and the injective affine
map `Ψ`, while `T` is an affine `2`-simplex (`combEquiv_closedInterior_simplexModel`). -/
theorem exists_isFullFacet_combEquiv_two_two [FiniteDimensional ℝ E] (h : IsAntipodalReps Q v)
    (hQ : PolytopeSet Q) (hc : CentralAt 0 Q) (hfull : FullDim Q) (h5 : finrank ℝ E = 5)
    (hL : (CubeSection.rowSpace v : Set (Fin 7 → ℝ)) =
      {z | z 6 = z 0 + z 1 - z 2 ∧ z 6 = z 3 + z 4 - z 5}) :
    ∃ G : Face (polar Q), (G : Set (Module.Dual ℝ E)) = polarFace Q {v 6} ∧ IsFullFacet G ∧
      CombEquiv (G : Set (Module.Dual ℝ E)) (simplexModel 2 ×ˢ simplexModel 2) := by
  have h0 := hc.core_zero hQ hfull
  have hv6 : v 6 ∈ extremePoints ℝ Q := by
    rw [h.extremePoints_eq]
    exact Or.inl ⟨6, rfl⟩
  let V₆ : Face Q := ⟨{v 6}, convex_singleton _, isExtreme_singleton.2 hv6⟩
  have hV₆ : V₆.rank = 1 := (Face.rank_eq_one_iff hQ V₆).2 ⟨v 6, hv6, rfl⟩
  have hrank₀ := rank_add_rank_polarFaceEquiv hQ h0 V₆
  have hG : ((OrderDual.ofDual (polarFaceEquiv hQ h0 V₆) : Face (polar Q)) :
      Set (Module.Dual ℝ E)) = polarFace Q {v 6} := coe_polarFaceEquiv hQ h0 V₆
  generalize OrderDual.ofDual (polarFaceEquiv hQ h0 V₆) = G at hrank₀ hG
  have hrank : G.rank = finrank ℝ (Module.Dual ℝ E) := by
    rw [Subspace.dual_finrank_eq]
    omega
  have hL' : ∀ z ∈ CubeSection.rowSpace v, z 6 = z 0 + z 1 - z 2 ∧ z 6 = z 3 + z 4 - z 5 :=
    fun z hz ↦ by
      have : z ∈ (CubeSection.rowSpace v : Set (Fin 7 → ℝ)) := hz
      rw [hL] at this
      exact this
  refine ⟨G, hG, ⟨hrank, fun χ hχ ↦ ?_⟩, ?_⟩
  · have hχQ : χ ∈ polar Q := hχ.1
    rcases (abs_eq zero_le_one).1 (h.abs_apply_six_eq_one hQ h5 hL' hχ) with h1 | h1
    · left
      rw [hG]
      exact ⟨hχQ, fun x hx ↦ by rw [Set.mem_singleton_iff.1 hx, h1]⟩
    · right
      rw [Set.mem_neg, hG]
      refine ⟨?_, fun x hx ↦ by rw [Set.mem_singleton_iff.1 hx, LinearMap.neg_apply, h1, neg_neg]⟩
      have := centralAt_polar hc χ hχQ
      simpa [Equiv.pointReflection_apply] using this
  · rw [hG]
    have c₁ := combEquiv_image_of_injective (CubeSection.evalMap v).toAffineMap
      (h.evalMap_injective hQ hfull) (polarFace Q {v 6})
    rw [LinearMap.coe_toAffineMap, image_evalMap_polarFace_eq h hQ hL] at c₁
    have c₂ := combEquiv_image_of_injective psi psi_injective
      (triSimplex.closedInterior ×ˢ triSimplex.closedInterior)
    have c₃ := combEquiv_closedInterior_simplexModel triSimplex
    exact c₁.trans (c₂.symm.trans (c₃.prod c₃))

end IsAntipodalReps

end KalaiD5
