/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.PairSums
public import LeanPool.KalaiD5.Counting.Slack
public import LeanPool.KalaiD5.Endpoints.Ledger
public import LeanPool.KalaiD5.LocalGeometry.ProductTypeFaces

/-!
# Sources, source squares and source-square accounting

`X` is a set in a real vector space `E`; in the lemmas it is a full-dimensional five-polytope
centred at `0` and centrally symmetric. Facets, `2`-faces and their antipodal pairs are distinct
counting units, and every count is read in `ℤ`.

* `IsSourcePair π`: the antipodal facet pair `π = {F, -F}` has a facet of type `A`
  (source squares (a)); `CentralAt.isSourcePair_mk_iff`: then both facets have type `A`.
* `SquareIn σ π`: the pair `π` contains the square orbit `σ = {C, -C}`, i.e. some lift `C` with
  `f₀(C) = 4` lies in some facet of `π`; `sourceSquares 𝒜` (`𝒪`), `squareMult 𝒜 σ` (`m_σ`),
  `privateSquares`, `sharedSquares` (source squares (b)).
* `facetMult X Y` (`q_C`), `orbitFacetMult σ` (`q_σ`) and `sourceSquareDefect 𝒜` (`V_𝒮`)
  (source squares (c)), with the bridges `facetMult_coe`, `CentralAt.facetMult_neg` and
  `CentralAt.orbitFacetMult_mk`.
* source square: (a) `CentralAt.natCard_squareIn`, `CentralAt.finsum_squareMult`;
  (b) `CentralAt.squareMult_le_orbitFacetMult`, `CentralAt.squareMult_le_ncard`;
  (c) `CentralAt.two_mul_finsum_le_polygonDefect`; (d) `sum_le_min_four_mul_sum_sub_three`;
  (e) `CentralAt.three_mul_ncard_le_polygonDefect`.
-/

@[expose] public section

open Set Module

open scoped Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-! ### Definitions (source squares (a)-(c)) -/

/-- **Source squares (a)**: the antipodal facet pair `π` is a *source pair*: it has a facet
of type `A = Δ₃ × Δ₁`. For `X` centred at `0` both facets of `π` then have type `A`
(`CentralAt.isSourcePair_mk_iff`). -/
def IsSourcePair (π : AntipodalPairs X 5) : Prop :=
  ∃ F : {F : Face X // F.rank = 5}, Quotient.mk _ F = π ∧
    CombEquiv (F.val : Set E) (simplexModel 3 ×ˢ simplexModel 1)

/-- **Source squares (b)**: the facet pair `π` *contains* the orbit `σ` of `2`-faces, and
`σ` is a square orbit: some lift `C` of `σ` with four vertices lies in some facet `F` of `π`. -/
def SquareIn (σ : AntipodalPairs X 3) (π : AntipodalPairs X 5) : Prop :=
  ∃ C : {C : Face X // C.rank = 3}, ∃ F : {F : Face X // F.rank = 5},
    Quotient.mk _ C = σ ∧ Quotient.mk _ F = π ∧ (extremePoints ℝ (C.val : Set E)).ncard = 4 ∧
      C.val ≤ F.val

/-- **Source squares (b)**: the source-square orbits `𝒪` of a selection `𝒜`: the square
orbits contained in some selected pair. -/
def sourceSquares (𝒜 : Set (AntipodalPairs X 5)) : Set (AntipodalPairs X 3) :=
  {σ | ∃ π ∈ 𝒜, SquareIn σ π}

/-- **Source squares (b)**: the multiplicity `m_σ`, the number of selected pairs containing
the square orbit `σ`. -/
noncomputable def squareMult (𝒜 : Set (AntipodalPairs X 5)) (σ : AntipodalPairs X 3) : ℕ :=
  {π | π ∈ 𝒜 ∧ SquareIn σ π}.ncard

/-- **Source squares (b)**: the private source-square orbits, those with `m_σ = 1`. -/
def privateSquares (𝒜 : Set (AntipodalPairs X 5)) : Set (AntipodalPairs X 3) :=
  {σ | σ ∈ sourceSquares 𝒜 ∧ squareMult 𝒜 σ = 1}

/-- **Source squares (b)**: the shared source-square orbits, those with `2 ≤ m_σ`. -/
def sharedSquares (𝒜 : Set (AntipodalPairs X 5)) : Set (AntipodalPairs X 3) :=
  {σ | σ ∈ sourceSquares 𝒜 ∧ 2 ≤ squareMult 𝒜 σ}

/-- **Source squares (c)**: the number `q_Y` of facets (faces of rank `5`) of `X` containing
the set `Y`. A set argument, so that it can be lifted to antipodal pairs by `pairLift`. -/
noncomputable def facetMult (X Y : Set E) : ℕ :=
  Nat.card {H : Face X // Y ⊆ (H : Set E) ∧ H.rank = 5}

/-- **Source squares (c)**: `q_σ`, the number of facets containing a lift of the orbit `σ`
(the chosen representative `Quotient.out σ`; independent of the lift by
`CentralAt.orbitFacetMult_mk`). -/
noncomputable def orbitFacetMult (σ : AntipodalPairs X 3) : ℕ :=
  facetMult X ((Quotient.out σ).val : Set E)

/-- **Source squares (c)**: `V_𝒮 = 2 ∑_{σ ∈ 𝒪, q_σ ≥ 4} (q_σ - 3)`, in `ℤ`. -/
noncomputable def sourceSquareDefect (𝒜 : Set (AntipodalPairs X 5)) : ℤ :=
  2 * ∑ᶠ σ ∈ {σ ∈ sourceSquares 𝒜 | 4 ≤ orbitFacetMult σ}, ((orbitFacetMult σ : ℤ) - 3)

/-! ### Bridges -/

/-- `facetMult` at a face is the inline count of `polygonDefect`. -/
theorem facetMult_coe (C : Face X) :
    facetMult X (C : Set E) = Nat.card {H : Face X // C ≤ H ∧ H.rank = 5} :=
  Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ Iff.rfl)

namespace CentralAt

/-- The antipodal face `-G` of a face `G` of a set centred at `0`. -/
private def negFace (hc : CentralAt 0 X) (G : Face X) : Face X :=
  ⟨-(G : Set E), hc.isFaceOf_neg G.isFaceOf⟩

@[simp]
private theorem coe_negFace (hc : CentralAt 0 X) (G : Face X) :
    (negFace hc G : Set E) = -(G : Set E) :=
  rfl

private theorem negFace_involutive (hc : CentralAt 0 X) : Function.Involutive (negFace hc) :=
  fun G ↦ SetLike.coe_injective (neg_neg (G : Set E))

private theorem rank_negFace (hc : CentralAt 0 X) (G : Face X) : (negFace hc G).rank = G.rank :=
  Face.rank_eq_of_coe_eq_neg rfl

/-- The antipode of a face of rank `k`, as a member of `{G : Face X // G.rank = k}`. -/
private def negRk (hc : CentralAt 0 X) {k : ℕ} (G : {G : Face X // G.rank = k}) :
    {G : Face X // G.rank = k} :=
  ⟨negFace hc G.val, (rank_negFace hc G.val).trans G.property⟩

private theorem mk_negRk (hc : CentralAt 0 X) {k : ℕ} (G : {G : Face X // G.rank = k}) :
    (Quotient.mk (antipodalSetoid X k) (negRk hc G)) = Quotient.mk _ G :=
  Quotient.sound (Or.inr (neg_neg _).symm)

/-- Two members of the same antipodal pair are equal or antipodal as sets. -/
private theorem coe_eq_or_eq_neg {k : ℕ} {G H : {G : Face X // G.rank = k}}
    (h : Quotient.mk (antipodalSetoid X k) G = Quotient.mk _ H) :
    (G.val : Set E) = H.val ∨ (G.val : Set E) = -(H.val : Set E) :=
  Quotient.exact h.symm

/-- **Source squares (c)**: `q_{-Y} = q_Y`: `H ↦ -H` maps the facets containing `Y` onto
those containing `-Y`. -/
theorem facetMult_neg (hc : CentralAt 0 X) (Y : Set E) : facetMult X (-Y) = facetMult X Y := by
  refine Nat.card_congr
    ((Function.Involutive.toPerm _ (negFace_involutive hc)).subtypeEquiv fun H ↦ ?_)
  change _ ↔ Y ⊆ -(H : Set E) ∧ (negFace hc H).rank = 5
  rw [rank_negFace, ← Set.neg_subset_neg, neg_neg]

/-- `q_σ` is the number of facets containing any lift `C` of `σ`. -/
theorem orbitFacetMult_mk (hc : CentralAt 0 X) (C : {C : Face X // C.rank = 3}) :
    orbitFacetMult (Quotient.mk _ C) = facetMult X (C.val : Set E) := by
  unfold orbitFacetMult
  rcases coe_eq_or_eq_neg (Quotient.out_eq (Quotient.mk (antipodalSetoid X 3) C)) with h | h
  · rw [h]
  · rw [h, facetMult_neg hc]

/-- **Source squares (a)**: the pair `{F, -F}` is a source pair iff `F` has type `A`:
negation is an injective linear map, so `-F` has the type of `F`. The hypothesis
`CentralAt 0 X` is not needed (the other member of the pair is `-F` by definition of
`antipodalSetoid`). -/
theorem isSourcePair_mk_iff (F : {F : Face X // F.rank = 5}) :
    IsSourcePair (Quotient.mk _ F) ↔
      CombEquiv (F.val : Set E) (simplexModel 3 ×ˢ simplexModel 1) := by
  refine ⟨fun ⟨G, hG, hA⟩ ↦ ?_, fun hA ↦ ⟨F, rfl, hA⟩⟩
  rcases coe_eq_or_eq_neg hG.symm with h | h
  · rwa [h]
  · rw [h]
    exact combEquiv_neg hA

/-! ### (a): the six square orbits of a source pair -/

/-- A nonempty subset `C` of a proper face `F` of a set centred at `0` has `-C ⊄ F`, since
`F ∩ -F = ∅`. -/
private theorem not_neg_subset (hc : CentralAt 0 X) {F : Face X} (hFX : (F : Set E) ≠ X)
    {C : Set E} (hne : C.Nonempty) (hCF : C ⊆ F) : ¬ -C ⊆ F := fun h ↦ by
  obtain ⟨x, hx⟩ := hne
  have hx' : x ∈ (F : Set E) ∩ -(F : Set E) := ⟨hCF hx, mem_neg.2 (h (neg_mem_neg.2 hx))⟩
  exact eq_empty_iff_forall_notMem.1 (hc.inter_neg_eq_empty F.isFaceOf hFX) x hx'

/-- `f₀(-C) = f₀(C)`. -/
private theorem ncard_extremePoints_neg (C : Set E) :
    (extremePoints ℝ (-C)).ncard = (extremePoints ℝ C).ncard := by
  rw [extremePoints_neg, Set.ncard_neg]

/-- The squares of a facet `F`, read as faces of the polytope `F`, map to the square orbits of
`X` contained in `{F, -F}`. -/
private def squareOrbit (F : {F : Face X // F.rank = 5})
    (C : {C : Face (F.val : Set E) // C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4}) :
    {σ : AntipodalPairs X 3 // SquareIn σ (Quotient.mk _ F)} :=
  ⟨Quotient.mk _ ⟨F.val.ofFace C.val, C.property.1⟩,
    ⟨_, F, rfl, rfl, C.property.2, C.val.isFaceOf.isExtreme.subset⟩⟩

/-- **Source square (a)**: a source pair `π = {F, -F}` contains exactly six square orbits.
`C ↦ {C, -C}` is a bijection from the six squares of `F` (product type faces (b)) onto the
square orbits contained in `π`: an orbit contained in `π` has a lift in `F`, and two squares of
`F` are not antipodal since `F ∩ -F = ∅`. -/
theorem natCard_squareIn (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X)
    (h5 : finrank ℝ E = 5) {π : AntipodalPairs X 5} (hπ : IsSourcePair π) :
    Nat.card {σ : AntipodalPairs X 3 // SquareIn σ π} = 6 := by
  obtain ⟨F, rfl, hA⟩ := hπ
  have hd : finrank ℝ (vectorSpan ℝ X) = 5 := by
    rw [← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top, h5]
  have hFX := F.val.coe_ne_of_rank_eq_finrank (F.property.trans hd.symm) (by omega)
  rw [← (CombEquiv.typeA_faces (F.val.isFaceOf.polytopeSet hX) hA).2.2.1.2]
  refine (Nat.card_eq_of_bijective (squareOrbit F) ⟨fun C C' h ↦ ?_, ?_⟩).symm
  · rcases coe_eq_or_eq_neg (congrArg Subtype.val h) with h' | h'
    · exact Subtype.ext (SetLike.coe_injective h')
    · refine absurd ?_ (not_neg_subset hc hFX (C'.val.nonempty_of_rank_eq_add_one C'.property.1)
        C'.val.isFaceOf.isExtreme.subset)
      rw [← show ((C.val : Set E)) = -((C'.val : Set E)) from h']
      exact C.val.isFaceOf.isExtreme.subset
  · rintro ⟨σ, C', F', rfl, hF', h4, hle⟩
    -- a lift of `σ` contained in `F`: `C'` itself, or `-C'` if `C' ⊆ -F`
    obtain ⟨D, hD, hDF, hD4⟩ : ∃ D : {C : Face X // C.rank = 3},
        Quotient.mk (antipodalSetoid X 3) D = Quotient.mk _ C' ∧ (D.val : Set E) ⊆ F.val ∧
          (extremePoints ℝ (D.val : Set E)).ncard = 4 := by
      rcases coe_eq_or_eq_neg hF' with h | h
      · exact ⟨C', rfl, h ▸ hle, h4⟩
      · refine ⟨negRk hc C', mk_negRk hc C', ?_, ?_⟩
        · change -(C'.val : Set E) ⊆ F.val
          rw [← neg_neg (F.val : Set E), Set.neg_subset_neg, ← h]
          exact hle
        · change (extremePoints ℝ (-(C'.val : Set E))).ncard = 4
          rw [ncard_extremePoints_neg, h4]
    obtain ⟨D', hD'⟩ := Face.exists_ofFace_eq F.val D.val hDF
    refine ⟨⟨D', by rw [← Face.rank_ofFace, hD', D.property], by rw [← Face.coe_ofFace, hD', hD4]⟩,
      Subtype.ext ((congrArg (Quotient.mk (antipodalSetoid X 3)) (Subtype.ext hD')).trans hD)⟩

/-- The antipodal pairs of faces of rank `k` of a polytope are finitely many. -/
private theorem finite_antipodalPairs (hX : PolytopeSet X) (k : ℕ) :
    Finite (AntipodalPairs X k) := by
  have := hX.finite_face
  exact Quotient.finite _

/-- **Source square (a)**: `∑_{σ ∈ 𝒪} m_σ = 6 A`. Count the pairs (selected pair, square
orbit contained in it) by orbits and by pairs; each selected pair contains six square orbits
(`CentralAt.natCard_squareIn`), and orbits outside `𝒪` contribute nothing. -/
theorem finsum_squareMult (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X)
    (h5 : finrank ℝ E = 5) (𝒜 : Set (AntipodalPairs X 5)) (h𝒜 : ∀ π ∈ 𝒜, IsSourcePair π) :
    ∑ᶠ σ ∈ sourceSquares 𝒜, (squareMult 𝒜 σ : ℤ) = 6 * 𝒜.ncard := by
  classical
  have := finite_antipodalPairs hX 3
  have := finite_antipodalPairs hX 5
  have := Fintype.ofFinite (AntipodalPairs X 3)
  have := Fintype.ofFinite (AntipodalPairs X 5)
  -- `m_σ = ∑_π [π ∈ 𝒜 ∧ σ ⊆ π]`
  have hm : ∀ σ, (squareMult 𝒜 σ : ℤ) = ∑ π, if π ∈ 𝒜 ∧ SquareIn σ π then 1 else 0 := fun σ ↦ by
    rw [squareMult, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Finset.natCast_card_filter]
  -- orbits outside `𝒪` contribute nothing
  have h0 : ∑ᶠ σ ∈ sourceSquares 𝒜, (squareMult 𝒜 σ : ℤ) = ∑ σ, (squareMult 𝒜 σ : ℤ) := by
    rw [finsum_mem_eq_toFinset_sum]
    refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hσ ↦ ?_
    rw [hm]
    refine Finset.sum_eq_zero fun π _ ↦ ite_eq_right_iff.2 fun h ↦ absurd ?_ hσ
    rw [Set.mem_toFinset]
    exact ⟨π, h.1, h.2⟩
  -- each selected pair contains six orbits
  have h6 : ∀ π, (∑ σ, if π ∈ 𝒜 ∧ SquareIn σ π then (1 : ℤ) else 0) =
      if π ∈ 𝒜 then 6 else 0 := fun π ↦ by
    by_cases hπ : π ∈ 𝒜
    · simp only [hπ, true_and, ↓reduceIte]
      rw [← Finset.natCast_card_filter, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
        natCard_squareIn hX hfull hc h5 (h𝒜 π hπ)]
      rfl
    · simp [hπ]
  rw [h0, Finset.sum_congr rfl fun σ _ ↦ hm σ, Finset.sum_comm, Finset.sum_congr rfl fun π _ ↦ h6 π,
    Set.ncard_eq_toFinset_card']
  simp [Finset.sum_ite, mul_comm]

/-! ### (b): the multiplicity of a square orbit -/

/-- **Source square (b)**: `m_σ ≤ q_σ`. Every pair `{F, -F}` containing `σ` has a facet
containing the lift `C` of `σ` (`F` if `C ⊆ F`, else `-F`), so the selected pairs containing `σ`
are among the pairs of the facets containing `C`. -/
theorem squareMult_le_orbitFacetMult (hX : PolytopeSet X) (hc : CentralAt 0 X)
    (𝒜 : Set (AntipodalPairs X 5)) (σ : AntipodalPairs X 3) :
    squareMult 𝒜 σ ≤ orbitFacetMult σ := by
  have := hX.finite_face
  let f : {H : Face X // ((Quotient.out σ).val : Set E) ⊆ (H : Set E) ∧ H.rank = 5} →
      AntipodalPairs X 5 := fun H ↦ Quotient.mk _ ⟨H.val, H.property.2⟩
  have hsub : {π | π ∈ 𝒜 ∧ SquareIn σ π} ⊆ range f := by
    rintro π ⟨-, C', F', hC', rfl, -, hle⟩
    rw [← Quotient.out_eq σ] at hC'
    rcases coe_eq_or_eq_neg hC' with h | h
    · exact ⟨⟨F'.val, h ▸ hle, F'.property⟩, rfl⟩
    · refine ⟨⟨negFace hc F'.val, ?_, (rank_negFace hc F'.val).trans F'.property⟩, mk_negRk hc F'⟩
      rw [coe_negFace, ← Set.neg_subset_neg, neg_neg, ← h]
      exact hle
  calc squareMult 𝒜 σ ≤ (range f).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ (univ : Set {H : Face X // ((Quotient.out σ).val : Set E) ⊆ (H : Set E) ∧
          H.rank = 5}).ncard := by
        rw [← Set.image_univ]
        exact Set.ncard_image_le (Set.toFinite _)
    _ = orbitFacetMult σ := Set.ncard_univ _

/-- **Source square (b)**: `m_σ ≤ A`. -/
theorem squareMult_le_ncard (hX : PolytopeSet X) (𝒜 : Set (AntipodalPairs X 5))
    (σ : AntipodalPairs X 3) : squareMult 𝒜 σ ≤ 𝒜.ncard := by
  have := finite_antipodalPairs hX 5
  exact Set.ncard_le_ncard (fun _ h ↦ h.1) (Set.toFinite _)

end CentralAt

/-! ### (d): the weighted bound -/

/-- **Source square (d)**: if `q_i ≥ 4`, `M ≥ 0` and `w_i ≤ min(M, q_i)`, then
`∑ w_i ≤ min(4, M) ∑ (q_i - 3)`: for `M ≥ 4`, `w_i ≤ q_i ≤ 4 (q_i - 3)`; for `M < 4`,
`w_i ≤ M ≤ M (q_i - 3)`. C's hypothesis `0 ≤ w_i` is not needed. -/
theorem sum_le_min_four_mul_sum_sub_three {ι : Type*} (s : Finset ι) (q w : ι → ℤ) {M : ℤ}
    (hM : 0 ≤ M) (hq : ∀ i ∈ s, 4 ≤ q i) (hw : ∀ i ∈ s, w i ≤ min M (q i)) :
    ∑ i ∈ s, w i ≤ min 4 M * ∑ i ∈ s, (q i - 3) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have h1 := hq i hi
  have h2 := hw i hi
  rcases le_total 4 M with h | h
  · rw [min_eq_left h]
    have := min_le_right M (q i)
    linarith
  · rw [min_eq_right h]
    have := min_le_left M (q i)
    nlinarith

/-! ### (c), (e): the polygon defect -/

/-- The summand `(f₀(Y) - 3)(q_Y - 3)` of the polygon defect, as a function of a set `Y`. -/
private noncomputable def defectTerm (X Y : Set E) : ℤ :=
  (((extremePoints ℝ Y).ncard : ℤ) - 3) * ((facetMult X Y : ℤ) - 3)

private theorem defectTerm_neg (hc : CentralAt 0 X) (Y : Set E) :
    defectTerm X (-Y) = defectTerm X Y := by
  rw [defectTerm, defectTerm, CentralAt.ncard_extremePoints_neg, hc.facetMult_neg]

namespace CentralAt

variable [FiniteDimensional ℝ E]

/-- **Source square (c)**: for every set `𝒯` of square orbits,
`V_𝒯 = 2 ∑_{σ ∈ 𝒯} (q_σ - 3)` satisfies `0 ≤ V_𝒯 ≤ V`. The `φ`-form of the polygon defect is
twice the sum over the orbits of `2`-faces of `(f₀ - 3)(q - 3)`
(`CentralAt.finsum_eq_two_mul_finsum_pairLift`); every orbit term is nonnegative
(cnt V (b)), and the term of a square orbit is `q_σ - 3`. -/
theorem two_mul_finsum_le_polygonDefect (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (𝒯 : Set (AntipodalPairs X 3))
    (h𝒯 : ∀ σ ∈ 𝒯, ∃ C, Quotient.mk _ C = σ ∧ (extremePoints ℝ (C.val : Set E)).ncard = 4) :
    0 ≤ 2 * ∑ᶠ σ ∈ 𝒯, ((orbitFacetMult σ : ℤ) - 3) ∧
      2 * ∑ᶠ σ ∈ 𝒯, ((orbitFacetMult σ : ℤ) - 3) ≤ polygonDefect X := by
  classical
  have := finite_antipodalPairs hX 3
  have := Fintype.ofFinite (AntipodalPairs X 3)
  have hd : finrank ℝ (vectorSpan ℝ X) = 5 := by
    have h' := congrArg AffineSubspace.direction hfull
    rw [direction_affineSpan, AffineSubspace.direction_top] at h'
    rw [h', finrank_top, h5]
  have hcore : ∀ x : E, ∃ t : ℝ, 0 < t ∧ (0 : E) + t • x ∈ X := by
    simpa using hc.core_zero hX hfull
  -- every orbit term is nonnegative
  have hnn : ∀ π : AntipodalPairs X 3, 0 ≤ pairLift (defectTerm X) (defectTerm_neg hc) π := by
    refine Quotient.ind fun C ↦ ?_
    have ha := hX.three_le_ncard_extremePoints_twoFace C.val C.property
    have hb := hX.three_le_natCard_facets_ge_twoFace h5 hcore C.val C.property
    rw [pairLift_mk, defectTerm, facetMult_coe]
    exact mul_nonneg (by omega) (by omega)
  -- the term of a square orbit is `q_σ - 3`
  have hT : ∀ σ ∈ 𝒯, (orbitFacetMult σ : ℤ) - 3 = pairLift (defectTerm X) (defectTerm_neg hc) σ
    := by
    intro σ hσ
    obtain ⟨C, rfl, h4⟩ := h𝒯 σ hσ
    rw [pairLift_mk, defectTerm, h4, orbitFacetMult_mk hc]
    push_cast
    ring
  have hV : polygonDefect X =
      2 * ∑ᶠ π : AntipodalPairs X 3, pairLift (defectTerm X) (defectTerm_neg hc) π := by
    rw [polygonDefect_eq_finsum, ← hc.finsum_eq_two_mul_finsum_pairLift hX (by norm_num)
      (by omega)]
    exact finsum_congr fun C ↦ by rw [defectTerm, facetMult_coe]
  rw [hV, finsum_mem_congr rfl hT, finsum_mem_eq_toFinset_sum, finsum_eq_sum_of_fintype]
  refine ⟨mul_nonneg (by norm_num) (Finset.sum_nonneg fun π _ ↦ hnn π),
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun π _ _ ↦ hnn π) (by norm_num)⟩

/-- **Source square (e)**: if every source-square orbit is nontriangular (`q_σ ≥ 4`), then
`3 A ≤ V`. By (a), (b) and (d) with `w = m`, `M = A`: `6 A = ∑ m_σ ≤ 4 ∑ (q_σ - 3)`, and
`2 ∑ (q_σ - 3) ≤ V` by (c). -/
theorem three_mul_ncard_le_polygonDefect (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (𝒜 : Set (AntipodalPairs X 5))
    (h𝒜 : ∀ π ∈ 𝒜, IsSourcePair π) (h4 : ∀ σ ∈ sourceSquares 𝒜, 4 ≤ orbitFacetMult σ) :
    3 * (𝒜.ncard : ℤ) ≤ polygonDefect X := by
  classical
  have := finite_antipodalPairs hX 3
  have := Fintype.ofFinite (AntipodalPairs X 3)
  have ha := finsum_squareMult hX hfull hc h5 𝒜 h𝒜
  obtain ⟨-, hV⟩ := two_mul_finsum_le_polygonDefect hX hfull hc h5 (sourceSquares 𝒜)
    fun σ ⟨_, _, C, _, hC, _, hC4, _⟩ ↦ ⟨C, hC, hC4⟩
  rw [finsum_mem_eq_toFinset_sum] at ha hV
  have hd := sum_le_min_four_mul_sum_sub_three (sourceSquares 𝒜).toFinset
    (fun σ ↦ (orbitFacetMult σ : ℤ)) (fun σ ↦ (squareMult 𝒜 σ : ℤ)) (M := 𝒜.ncard)
    (Nat.cast_nonneg _) (fun σ hσ ↦ by exact_mod_cast h4 σ (Set.mem_toFinset.1 hσ))
    fun σ _ ↦ le_min (by exact_mod_cast squareMult_le_ncard hX 𝒜 σ)
      (by exact_mod_cast squareMult_le_orbitFacetMult hX hc 𝒜 σ)
  have hs : 0 ≤ ∑ σ ∈ (sourceSquares 𝒜).toFinset, ((orbitFacetMult σ : ℤ) - 3) :=
    Finset.sum_nonneg fun σ hσ ↦ by
      have := h4 σ (Set.mem_toFinset.1 hσ)
      omega
  have h4' := mul_le_mul_of_nonneg_right (min_le_left 4 (𝒜.ncard : ℤ)) hs
  rw [ha] at hd
  linarith

end CentralAt

end KalaiD5
