/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.PolarFaces
public import LeanPool.KalaiD5.Geometry.SupportFunctionals
public import LeanPool.KalaiD5.LocalGeometry.PolarCubeSection

/-!
# Full facets, sign vectors and the full-sign dictionary

Let `Q` be a centred centrally symmetric full-dimensional polytope with antipodal representatives
`v : ι → E` (`IsAntipodalReps`).

* `IsFullFacet F`: `F` is a facet (rank `finrank E`, in the rank convention `rk = dim + 1`) whose
  union with `-F` contains every vertex of `Q`. This is the geometric form of fullness; it is
  equivalent to `v i ∈ F ∨ -v i ∈ F` for every `i` (`IsAntipodalReps.isFullFacet_iff`), which is
  the combinatorial definition of fullness.
* `signVec v F`: the sign vector, `1` at `i` if `v i ∈ F` and `-1` otherwise.
* `signHull v σ`: the set `F_σ = conv {σ i • v i}`.
* `flipSupport σ τ`: the coordinates where `σ` and `τ` differ; the flip support `Δ(F, F')` of two
  full facets is `flipSupport (signVec v F) (signVec v F')`.

The dictionary: a full facet is `F_{σ^F}` (`coe_eq_signHull`), its sign
vector lies in `L_v` (`signVec_mem_rowSpace`); for `σ ∈ {±1}^ι`, `ev_v φ = σ` makes `F_σ` the level
set `{φ = 1}` (`signHull_eq_level`); `σ ∈ L_v` iff `F_σ` is a face of dimension `d - 1`
(`mem_rowSpace_iff`), and then `F_σ` is a full facet with sign vector `σ`
(`exists_isFullFacet_of_mem_rowSpace`). Hence `F ↦ σ^F` is a bijection from the full facets onto
`L_v ∩ {±1}^ι` (`bijOn_signVec`), and `σ^{-F} = -σ^F` (`signVec_neg`). Uniqueness of `φ` is
`IsAntipodalReps.evalMap_injective`.

The flip-support lemmas are stated for arbitrary sign vectors
`σ, τ, ρ ∈ {±1}^ι`; for full facets they apply to the sign vectors `signVec v F`.

Everything here is general: no reference to the dimension-five ambient space.
-/

@[expose] public section

open Set Module Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*}

/-- A *full facet* of `Q`: a face of rank `finrank E` (a facet, in the rank
convention `rk = dim + 1`) such that every vertex of `Q` lies in `F` or in `-F`. For antipodal
representatives `v` this says `v i ∈ F` or `-v i ∈ F` for every `i`
(`IsAntipodalReps.isFullFacet_iff`). -/
def IsFullFacet {Q : Set E} (F : Face Q) : Prop :=
  F.rank = finrank ℝ E ∧ Set.extremePoints ℝ Q ⊆ (F : Set E) ∪ -(F : Set E)

open Classical in
/-- The *sign vector* `σ^F` of `F` with respect to `v`: `σ^F_i = 1` if
`v i ∈ F`, and `σ^F_i = -1` otherwise. -/
noncomputable def signVec (v : ι → E) (F : Set E) : ι → ℝ :=
  fun i ↦ if v i ∈ F then 1 else -1

/-- The set `F_σ = conv {σ i • v i}`. -/
noncomputable def signHull (v : ι → E) (σ : ι → ℝ) : Set E :=
  convexHull ℝ (Set.range fun i ↦ σ i • v i)

/-- The *flip support* of two vectors: the coordinates where they differ. For
full facets `F`, `F'`, the flip support `Δ(F, F')` is `flipSupport (signVec v F) (signVec v F')`. -/
def flipSupport (σ τ : ι → ℝ) : Set ι :=
  {i | σ i ≠ τ i}

section Basic

variable {v : ι → E} {F : Set E} {i : ι}

omit [AddCommGroup E] [Module ℝ E] in
/-- `σ^F_i = 1` if `v i ∈ F`. -/
theorem signVec_of_mem (hi : v i ∈ F) : signVec v F i = 1 := by
  simp [signVec, hi]

omit [AddCommGroup E] [Module ℝ E] in
/-- `σ^F_i = -1` if `v i ∉ F`. -/
theorem signVec_of_notMem (hi : v i ∉ F) : signVec v F i = -1 := by
  simp [signVec, hi]

omit [AddCommGroup E] [Module ℝ E] in
variable (v F i) in
/-- Every entry of a sign vector is `1` or `-1`. -/
theorem signVec_eq_one_or_eq_neg_one :signVec v F i = 1 ∨ signVec v F i = -1 := by
  by_cases hi : v i ∈ F
  · exact Or.inl (signVec_of_mem hi)
  · exact Or.inr (signVec_of_notMem hi)

variable (v) in
/-- Each `σ i • v i` lies in `F_σ`. -/
theorem smul_mem_signHull (σ : ι → ℝ) (i : ι) : σ i • v i ∈ signHull v σ :=
  subset_convexHull ℝ _ ⟨i, rfl⟩

/-- `i ∈ Δ` iff the two vectors differ at `i`. -/
theorem mem_flipSupport {σ τ : ι → ℝ} : i ∈ flipSupport σ τ ↔ σ i ≠ τ i :=
  Iff.rfl

end Basic

variable {Q : Set E}

/-- A face of rank `finrank E` of a full-dimensional set `Q` is not `Q`, whose rank is
`finrank E + 1`. -/
private theorem coe_ne_of_rank_eq (hfull : FullDim Q) {F : Face Q} (hF : F.rank = finrank ℝ E) :
    (F : Set E) ≠ Q := by
  intro hFQ
  have hne : (F : Set E).Nonempty := by rw [hFQ]; exact hfull.nonempty
  rw [Face.rank_eq_finrank_vectorSpan_add_one F hne, hFQ, ← direction_affineSpan, hfull,
    AffineSubspace.direction_top, finrank_top] at hF
  omega

/-- The level set `{φ = 1}` of a functional `φ ∈ Q°` is a face of `Q`. -/
private theorem isFaceOf_level (hQ : Convex ℝ Q) {φ : Module.Dual ℝ E} (hφ : φ ∈ polar Q) :
    IsFaceOf {x ∈ Q | φ x = 1} Q := by
  have := isFaceOf_copolarFace hQ (singleton_subset_iff.2 hφ)
  simpa [copolarFace] using this

/-- If a proper face `F` of a set centred at `0` contains `σ i • v i` for all `i`, with every
`σ i = ±1`, then `σ` is the sign vector of `F`. -/
private theorem signVec_eq_of_forall_smul_mem (hc : CentralAt 0 Q) {v : ι → E} {F : Set E}
    (hF : IsFaceOf F Q) (hFQ : F ≠ Q) {σ : ι → ℝ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (hmem : ∀ i, σ i • v i ∈ F) : signVec v F = σ := by
  funext i
  rcases hσ i with hi | hi
  · rw [signVec_of_mem (by simpa [hi] using hmem i), hi]
  · rw [signVec_of_notMem, hi]
    intro hvi
    exact hFQ (hc.eq_of_mem_of_neg_mem hF hvi (by simpa [hi] using hmem i))

namespace IsAntipodalReps

variable {v : ι → E}

/-- The full facet definition: a facet `F` is full iff `v i ∈ F` or `-v i ∈ F` for every `i`. This
bridges
the geometric fullness of `IsFullFacet` (every vertex lies in `F ∪ -F`) to the
combinatorial definition. -/
theorem isFullFacet_iff (h : IsAntipodalReps Q v) (F : Face Q) :
    IsFullFacet F ↔ F.rank = finrank ℝ E ∧ ∀ i, v i ∈ (F : Set E) ∨ -v i ∈ (F : Set E) := by
  unfold IsFullFacet
  rw [h.extremePoints_eq]
  refine and_congr_right fun _ ↦ ⟨fun hsub i ↦ hsub (Or.inl ⟨i, rfl⟩), fun hall x hx ↦ ?_⟩
  rcases hx with ⟨i, rfl⟩ | ⟨i, hi⟩
  · exact hall i
  · rcases hall i with h1 | h1
    · exact Or.inr (by rw [Set.mem_neg, ← hi]; exact h1)
    · exact Or.inl (by rw [hi, neg_neg] at h1; exact h1)

/-- A full facet contains `σ^F_i • v i` for every `i`. -/
theorem signVec_smul_mem (h : IsAntipodalReps Q v) {F : Face Q} (hF : IsFullFacet F) (i : ι) :
    signVec v F i • v i ∈ (F : Set E) := by
  by_cases hi : v i ∈ (F : Set E)
  · rw [signVec_of_mem hi, one_smul]
    exact hi
  · rw [signVec_of_notMem hi, neg_one_smul]
    exact (((h.isFullFacet_iff F).1 hF).2 i).resolve_left hi

/-- The full sign dictionary lemma: a full facet is `F_{σ^F} = conv {σ^F_i • v i}`. -/
theorem coe_eq_signHull (h : IsAntipodalReps Q v) (hQ : PolytopeSet Q) (hc : CentralAt 0 Q)
    (hfull : FullDim Q) {F : Face Q} (hF : IsFullFacet F) :
    (F : Set E) = signHull v (signVec v F) := by
  have hFQ := coe_ne_of_rank_eq hfull hF.1
  refine Subset.antisymm ?_ (convexHull_min ?_ F.isFaceOf.convex)
  · have hconv : convexHull ℝ ((F : Set E) ∩ Set.extremePoints ℝ Q) = F :=
      F.isFaceOf.convexHull_inter_extremePoints hQ
    refine hconv.symm.subset.trans (convexHull_mono ?_)
    rintro x ⟨hxF, hx⟩
    rw [h.extremePoints_eq] at hx
    rcases hx with ⟨i, rfl⟩ | ⟨i, hi⟩
    · exact ⟨i, by simp only [signVec_of_mem hxF, one_smul]⟩
    · have hvi : v i ∉ (F : Set E) := fun hvi ↦
        hFQ (hc.eq_of_mem_of_neg_mem F.isFaceOf hvi (by rw [hi, neg_neg]; exact hxF))
      exact ⟨i, by simp only [signVec_of_notMem hvi, neg_one_smul, hi, neg_neg]⟩
  · rintro _ ⟨i, rfl⟩
    exact h.signVec_smul_mem hF i

/-- The full sign dictionary lemma: the sign vector of a full facet lies in the row space `L_v`. -/
theorem signVec_mem_rowSpace (h : IsAntipodalReps Q v) (hQ : PolytopeSet Q) (hc : CentralAt 0 Q)
    (hfull : FullDim Q) {F : Face Q} (hF : IsFullFacet F) :
    signVec v F ∈ CubeSection.rowSpace v := by
  have hFQ := coe_ne_of_rank_eq hfull hF.1
  have hne : (F : Set E).Nonempty := by
    obtain ⟨x, hx⟩ := hQ.extremePoints_nonempty hfull.nonempty
    rcases hF.2 hx with hx | hx
    · exact ⟨x, hx⟩
    · exact ⟨-x, hx⟩
  obtain ⟨φ, -, hFφ⟩ := hQ.exists_dual_eq_level (hc.core_zero hQ hfull) F.isFaceOf hne hFQ
  change (F : Set E) = _ at hFφ
  refine ⟨φ, funext fun i ↦ ?_⟩
  have hi : signVec v F i • v i ∈ {x ∈ Q | φ x = 1} := hFφ ▸ h.signVec_smul_mem hF i
  exact (h.smul_mem_level_iff φ (signVec_eq_one_or_eq_neg_one v F i) i).1 hi

/-- The full sign dictionary lemma: for `σ ∈ {±1}^ι` and `ev_v φ = σ`, the set `F_σ` is the level
set
`{x ∈ Q | φ x = 1}`. -/
theorem signHull_eq_level (h : IsAntipodalReps Q v) (hQ : PolytopeSet Q) {σ : ι → ℝ}
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) {φ : Module.Dual ℝ E} (hφ : CubeSection.evalMap v φ = σ) :
    signHull v σ = {x ∈ Q | φ x = 1} := by
  have hφi : ∀ i, φ (v i) = σ i := fun i ↦ by rw [← hφ, CubeSection.evalMap_apply]
  have habs : ∀ i, |σ i| = 1 := fun i ↦ by rcases hσ i with hi | hi <;> simp [hi]
  have hpol : φ ∈ polar Q := by
    rw [h.polar_eq hQ]
    intro i
    rw [hφi, habs]
  rw [h.level_eq_convexHull hQ hpol, signHull]
  congr 1
  ext x
  simp only [mem_range, mem_ofPred_eq, hφi]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, habs i, rfl⟩
  · rintro ⟨i, -, rfl⟩
    exact ⟨i, rfl⟩

/-- The index type of the representatives of a nonempty polytope is nonempty. -/
private theorem nonempty_index (h : IsAntipodalReps Q v) (hQ : PolytopeSet Q) (hfull : FullDim Q) :
    Nonempty ι := by
  obtain ⟨x, hx⟩ := hQ.extremePoints_nonempty hfull.nonempty
  rw [h.extremePoints_eq] at hx
  rcases hx with ⟨i, -⟩ | ⟨i, -⟩ <;> exact ⟨i⟩

/-- If `ev_v φ = σ ∈ {±1}^ι`, then `F_σ` has dimension `finrank E - 1`: it lies in the hyperplane
`{φ = 1}`, and the points `σ i • v i` span `E`. -/
private theorem finrank_vectorSpan_signHull [FiniteDimensional ℝ E] (h : IsAntipodalReps Q v)
    (hQ : PolytopeSet Q) (hfull : FullDim Q) {σ : ι → ℝ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    {φ : Module.Dual ℝ E} (hφ : CubeSection.evalMap v φ = σ) :
    finrank ℝ (vectorSpan ℝ (signHull v σ)) + 1 = finrank ℝ E := by
  obtain ⟨i₀⟩ := h.nonempty_index hQ hfull
  have hφi : ∀ i, φ (σ i • v i) = 1 := fun i ↦ by
    rw [map_smul, smul_eq_mul, ← CubeSection.evalMap_apply, hφ]
    rcases hσ i with hi | hi <;> rw [hi] <;> norm_num
  have hG1 : ∀ x ∈ signHull v σ, φ x = 1 := fun x hx ↦
    convexHull_min (by rintro _ ⟨i, rfl⟩; exact hφi i) (convex_hyperplane φ.isLinear 1) hx
  set p := σ i₀ • v i₀
  have hp : p ∈ signHull v σ := smul_mem_signHull v σ i₀
  have hp1 : φ p = 1 := hφi i₀
  have hp0 : p ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hp1; exact zero_ne_one hp1
  -- upper bound: `vectorSpan F_σ ≤ ker φ`, a hyperplane
  have hle : vectorSpan ℝ (signHull v σ) ≤ LinearMap.ker φ := by
    rw [vectorSpan_def]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    simp [hG1 x hx, hG1 y hy]
  have hker : finrank ℝ (LinearMap.ker φ) + 1 = finrank ℝ E := by
    have hrange : LinearMap.range φ = ⊤ :=
      LinearMap.range_eq_top.2 fun r ↦ ⟨r • p, by simp [hp1]⟩
    have := LinearMap.finrank_range_add_finrank_ker φ
    rw [hrange, finrank_top, Module.finrank_self] at this
    omega
  -- lower bound: `E = span {σ i • v i} ≤ vectorSpan F_σ ⊔ ℝ p`
  have hspan : (⊤ : Submodule ℝ E) ≤ vectorSpan ℝ (signHull v σ) ⊔ ℝ ∙ p := by
    rw [← h.span_eq_top hQ hfull, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hvi : v i = σ i • (σ i • v i) := by
      rw [smul_smul]
      rcases hσ i with hi | hi <;> simp [hi]
    rw [SetLike.mem_coe, hvi, ← sub_add_cancel (σ i • v i) p]
    refine Submodule.smul_mem _ _ (Submodule.add_mem _ ?_ ?_)
    · rw [← vsub_eq_sub]
      exact Submodule.mem_sup_left (vsub_mem_vectorSpan ℝ (smul_mem_signHull v σ i) hp)
    · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self p)
  have h1 := Submodule.finrank_mono hle
  have h2 := Submodule.finrank_mono hspan
  have h3 := Submodule.finrank_add_le_finrank_add_finrank (vectorSpan ℝ (signHull v σ)) (ℝ ∙ p)
  rw [finrank_top] at h2
  rw [finrank_span_singleton hp0] at h3
  omega

/-- The full sign dictionary lemma: for `σ ∈ {±1}^ι`, `σ ∈ L_v` iff `F_σ` is a face of `Q` of
dimension `finrank E - 1`, that is, a facet. -/
theorem mem_rowSpace_iff [FiniteDimensional ℝ E] (h : IsAntipodalReps Q v) (hQ : PolytopeSet Q)
    (hc : CentralAt 0 Q) (hfull : FullDim Q) {σ : ι → ℝ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1) :
    σ ∈ CubeSection.rowSpace v ↔
      IsFaceOf (signHull v σ) Q ∧ finrank ℝ (vectorSpan ℝ (signHull v σ)) + 1 = finrank ℝ E := by
  constructor
  · rintro ⟨φ, hφ⟩
    have hpol : φ ∈ polar Q := by
      rw [h.polar_eq hQ]
      intro i
      rw [← CubeSection.evalMap_apply, hφ]
      rcases hσ i with hi | hi <;> simp [hi]
    refine ⟨?_, h.finrank_vectorSpan_signHull hQ hfull hσ hφ⟩
    rw [h.signHull_eq_level hQ hσ hφ]
    exact isFaceOf_level hQ.convex hpol
  · rintro ⟨hface, hdim⟩
    obtain ⟨i₀⟩ := h.nonempty_index hQ hfull
    have hGQ : signHull v σ ≠ Q := by
      intro hGQ
      rw [hGQ, ← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top] at hdim
      omega
    obtain ⟨φ, -, hGφ⟩ := hQ.exists_dual_eq_level (hc.core_zero hQ hfull) hface
      ⟨_, smul_mem_signHull v σ i₀⟩ hGQ
    refine ⟨φ, funext fun i ↦ ?_⟩
    have hi := smul_mem_signHull v σ i
    rw [hGφ] at hi
    exact (h.smul_mem_level_iff φ (hσ i) i).1 hi

/-- The full sign dictionary lemma: for `σ ∈ L_v ∩ {±1}^ι`, the set `F_σ` is a full facet with sign
vector `σ`. -/
theorem exists_isFullFacet_of_mem_rowSpace [FiniteDimensional ℝ E] (h : IsAntipodalReps Q v)
    (hQ : PolytopeSet Q) (hc : CentralAt 0 Q) (hfull : FullDim Q) {σ : ι → ℝ}
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (hL : σ ∈ CubeSection.rowSpace v) :
    ∃ F : Face Q, IsFullFacet F ∧ (F : Set E) = signHull v σ ∧ signVec v F = σ := by
  obtain ⟨hface, hdim⟩ := (h.mem_rowSpace_iff hQ hc hfull hσ).1 hL
  obtain ⟨i₀⟩ := h.nonempty_index hQ hfull
  let F : Face Q := ⟨signHull v σ, hface⟩
  have hrank : F.rank = finrank ℝ E := by
    rw [Face.rank_eq_finrank_vectorSpan_add_one F ⟨_, smul_mem_signHull v σ i₀⟩]
    exact hdim
  have hF : IsFullFacet F := by
    refine (h.isFullFacet_iff F).2 ⟨hrank, fun i ↦ ?_⟩
    have hi : σ i • v i ∈ (F : Set E) := smul_mem_signHull v σ i
    rcases hσ i with h1 | h1
    · exact Or.inl (by simpa [h1] using hi)
    · exact Or.inr (by simpa [h1] using hi)
  exact ⟨F, hF, rfl, signVec_eq_of_forall_smul_mem hc hface (coe_ne_of_rank_eq hfull hrank) hσ
    fun i ↦ smul_mem_signHull v σ i⟩

/-- The full sign dictionary lemma: `F ↦ σ^F` is a bijection from the full facets of `Q` onto
`L_v ∩ {±1}^ι`; its inverse is `σ ↦ F_σ` (`coe_eq_signHull`,
`exists_isFullFacet_of_mem_rowSpace`). -/
theorem bijOn_signVec [FiniteDimensional ℝ E] (h : IsAntipodalReps Q v) (hQ : PolytopeSet Q)
    (hc : CentralAt 0 Q) (hfull : FullDim Q) :
    Set.BijOn (fun F : Face Q ↦ signVec v (F : Set E)) {F | IsFullFacet F}
      {σ | σ ∈ CubeSection.rowSpace v ∧ ∀ i, σ i = 1 ∨ σ i = -1} := by
  refine ⟨fun F hF ↦ ⟨h.signVec_mem_rowSpace hQ hc hfull hF, signVec_eq_one_or_eq_neg_one v F⟩,
    fun F hF G hG hFG ↦ ?_, fun σ ⟨hL, hσ⟩ ↦ ?_⟩
  · refine SetLike.coe_injective ?_
    rw [h.coe_eq_signHull hQ hc hfull hF, h.coe_eq_signHull hQ hc hfull hG]
    exact congrArg (signHull v) hFG
  · obtain ⟨F, hF, -, hFσ⟩ := h.exists_isFullFacet_of_mem_rowSpace hQ hc hfull hσ hL
    exact ⟨F, hF, hFσ⟩

/-- The full sign dictionary lemma: `σ^{-F} = -σ^F` for a full facet `F`. -/
theorem signVec_neg (h : IsAntipodalReps Q v) (hc : CentralAt 0 Q) (hfull : FullDim Q)
    {F : Face Q} (hF : IsFullFacet F) : signVec v (-(F : Set E)) = -signVec v F := by
  have hFQ := coe_ne_of_rank_eq hfull hF.1
  funext i
  rw [Pi.neg_apply]
  by_cases hi : v i ∈ (F : Set E)
  · have hi' : v i ∉ -(F : Set E) := fun h' ↦ hFQ (hc.eq_of_mem_of_neg_mem F.isFaceOf hi h')
    rw [signVec_of_notMem hi', signVec_of_mem hi]
  · have hi' : v i ∈ -(F : Set E) := (((h.isFullFacet_iff F).1 hF).2 i).resolve_left hi
    rw [signVec_of_mem hi', signVec_of_notMem hi, neg_neg]

end IsAntipodalReps

/-! ### Flip supports -/

section flipSupport

variable {σ τ ρ : ι → ℝ}

/-- Part (a): for `σ, τ ∈ {±1}^ι`, `σ - τ` is `2 σ_i` on the flip support and
`0` off it, that is, `σ - τ = 2 ∑_{i ∈ Δ} σ_i e_i`. -/
theorem sub_apply_eq_ite_flipSupport (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (hτ : ∀ i, τ i = 1 ∨ τ i = -1) (i : ι) [Decidable (i ∈ flipSupport σ τ)] :
    (σ - τ) i = if i ∈ flipSupport σ τ then 2 * σ i else 0 := by
  rw [Pi.sub_apply]
  split_ifs with hi
  · rw [mem_flipSupport] at hi
    rcases hσ i with h1 | h1 <;> rcases hτ i with h2 | h2 <;> rw [h1, h2] at hi ⊢ <;>
      first | exact absurd rfl hi | norm_num
  · rw [mem_flipSupport, not_not] at hi
    rw [hi, sub_self]

/-- Part (b): flip supports compose by symmetric difference. -/
theorem flipSupport_symmDiff (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (hτ : ∀ i, τ i = 1 ∨ τ i = -1)
    (hρ : ∀ i, ρ i = 1 ∨ ρ i = -1) :
    flipSupport σ ρ = symmDiff (flipSupport σ τ) (flipSupport τ ρ) := by
  ext i
  simp only [Set.mem_symmDiff, mem_flipSupport]
  rcases hσ i with h1 | h1 <;> rcases hτ i with h2 | h2 <;> rcases hρ i with h3 | h3 <;>
    norm_num [h1, h2, h3]

/-- Part (b): `Δ(F, F) = ∅`. -/
@[simp]
theorem flipSupport_self (σ : ι → ℝ) : flipSupport σ σ = ∅ := by
  ext i
  simp [mem_flipSupport]

/-- Part (b): `Δ(F, -F) = [q]`, for a vector with no zero entry. -/
theorem flipSupport_neg (hσ : ∀ i, σ i ≠ 0) : flipSupport σ (-σ) = Set.univ := by
  ext i
  simp only [mem_flipSupport, Pi.neg_apply, mem_univ, iff_true]
  intro h
  exact hσ i (by linarith)

/-- A right fold by symmetric difference with initial value `b` is the fold from `∅`, then `∆ b`
(a case of `List.foldr_assoc`). -/
private theorem foldr_symmDiff_eq (l : List (Set ι)) (b : Set ι) :
    l.foldr symmDiff b = symmDiff (l.foldr symmDiff ∅) b := by
  rw [← List.foldr_assoc (op := symmDiff), ← Set.bot_eq_empty, bot_symmDiff]

/-- Part (c): along any sequence `s 0, …, s k` of sign vectors, the endpoint flip
support is the symmetric difference of the consecutive flip supports. No adjacency is needed. -/
theorem flipSupport_chain (s : ℕ → ι → ℝ) (hs : ∀ j i, s j i = 1 ∨ s j i = -1) (k : ℕ) :
    flipSupport (s 0) (s k) =
      ((List.range k).map fun j ↦ flipSupport (s j) (s (j + 1))).foldr symmDiff ∅ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.foldr_append, List.map_singleton, List.foldr_cons,
      List.foldr_nil, foldr_symmDiff_eq, ← ih]
    rw [flipSupport_symmDiff (hs 0) (hs k) (hs (k + 1)), ← Set.bot_eq_empty, symmDiff_bot]

/-- Part (c), closed case: if `s k = s 0` (that is, `F_k = F_0`), the symmetric
difference of the consecutive flip supports is empty. -/
theorem flipSupport_chain_eq_empty_of_eq (s : ℕ → ι → ℝ) (hs : ∀ j i, s j i = 1 ∨ s j i = -1)
    {k : ℕ} (hk : s k = s 0) :
    ((List.range k).map fun j ↦ flipSupport (s j) (s (j + 1))).foldr symmDiff ∅ = ∅ := by
  rw [← flipSupport_chain s hs k, hk, flipSupport_self]

/-- Part (c), antipodal case: if `s k = -s 0` (that is, `F_k = -F_0`, via
`IsAntipodalReps.signVec_neg`), the symmetric difference of the consecutive flip supports is
`[q]`. -/
theorem flipSupport_chain_eq_univ_of_eq_neg (s : ℕ → ι → ℝ)
    (hs : ∀ j i, s j i = 1 ∨ s j i = -1) {k : ℕ} (hk : s k = -s 0) :
    ((List.range k).map fun j ↦ flipSupport (s j) (s (j + 1))).foldr symmDiff ∅ = Set.univ := by
  rw [← flipSupport_chain s hs k, hk]
  exact flipSupport_neg fun i ↦ by rcases hs 0 i with h | h <;> rw [h] <;> norm_num

end flipSupport

end KalaiD5
