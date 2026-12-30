/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import LeanPool.KalaiD5.Counting.CyclicMarks
public import LeanPool.KalaiD5.Endpoints.CommonSquares
public import LeanPool.KalaiD5.Endpoints.SourceLedger

/-!
# The matching bound and the parity correction of the source ledger

Notation as in `KalaiD5.Endpoints.SourceSquares` and `KalaiD5.Endpoints.CommonSquares`: `X` is a
full-dimensional five-polytope centred at `0`, `𝒜` a selection of source pairs,
`𝒪 = sourceSquares 𝒜`, `A = |𝒜|`, `m_σ = squareMult 𝒜 σ`, `q_σ = orbitFacetMult σ`,
`D = |selectedQP 𝒜|`, `V_𝒮 = sourceSquareDefect 𝒜`. The graph `Γ(𝒜)` has the selected pairs as
nodes and prism adjacency (`IsPrismAdjacent`) as edges. All counts are read in `ℤ`.

* `sourceEdges 𝒜`: the ordered edges of `Γ(𝒜)`; its `ncard` is `2M`.
* `IsSourceMatching 𝒜`: `Γ(𝒜)` is a matching (every node has at most one neighbour).
* Step 6, `CentralAt.squareMult_le_of_isSourceMatching`: for `σ ∈ 𝒪` with `q_σ ≥ 4`,
  `m_σ ≤ 2 (q_σ - 3)`, with equality only if `q_σ = 4` and `m_σ = 2`. The facets through a lift
  `C` of `σ` form a cycle (`PolytopeSet.exists_polygonLink`); the selected ones are the marks, and
  there are `m_σ` of them. Three consecutive marks `H_i, H_{i+1}, H_{i+2}` would make `C` a square
  of the source `H_{i+1}` lying in the ridges `H_i ∩ H_{i+1}` and `H_{i+1} ∩ H_{i+2}`, which then
  have six vertices (`CombEquiv.typeA_ridges`); so the node of `H_{i+1}` would have the two
  distinct neighbours of `H_i` and `H_{i+2}`. Then the counting lemmas of
  `KalaiD5.Counting.CyclicMarks` apply.
* Step 7 and (f), `CentralAt.source_ledger_matching`:
  `6 A ≤ D + V_𝒮 - [V_𝒮 ≢ 2M (mod 4)]`. In the equality case every nontriangular orbit has
  `q_σ = 4`, `m_σ = 2`, and the double count of the triples `(π, π', σ)` gives
  `V_𝒮 = ∑_σ m_σ (m_σ - 1) = 3 · 2M + 4 g` (common squares (a), (c)), so `V_𝒮 ≡ 2M (mod 4)`.

The second inequality of (f) is `omega` on `CentralAt.source_ledger`,
`CentralAt.ncard_selectedQP_le_choose` and `CentralAt.two_mul_ncard_selectedQP_add_le`.
-/

@[expose] public section

open Set Module

open scoped Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-! ### Definitions -/

/-- **Source ledger (f)**: the ordered edges `(π, π')` of the graph `Γ(𝒜)` on a selection
`𝒜` of facet pairs, whose edges are the prism adjacencies (`IsPrismAdjacent`). Each edge of
`Γ(𝒜)` gives two ordered pairs, so its `ncard` is `2M`, `M` the number of edges. -/
def sourceEdges (𝒜 : Set (AntipodalPairs X 5)) : Set (AntipodalPairs X 5 × AntipodalPairs X 5) :=
  {p | p.1 ∈ 𝒜 ∧ p.2 ∈ 𝒜 ∧ IsPrismAdjacent p.1 p.2}

/-- **Source ledger (f)**: the graph `Γ(𝒜)` is a matching: a selected pair is
prism-adjacent to at most one selected pair. This is the hypothesis of clause (f). -/
def IsSourceMatching (𝒜 : Set (AntipodalPairs X 5)) : Prop :=
  ∀ π ∈ 𝒜, ∀ π' ∈ 𝒜, ∀ π'' ∈ 𝒜, IsPrismAdjacent π π' → IsPrismAdjacent π π'' → π' = π''

namespace CentralAt

/-! ### Private helpers -/

/-- Two facets in the same antipodal pair that both contain a nonempty set `C` are equal, since
`H ∩ -H = ∅`. -/
private theorem eq_of_mk_eq (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    {C : Set E} (hC : C.Nonempty) {H H' : {F : Face X // F.rank = 5}} (hH : C ⊆ H.val)
    (hH' : C ⊆ H'.val) (h : Quotient.mk (antipodalSetoid X 5) H = Quotient.mk _ H') : H = H' := by
  have h' : (H'.val : Set E) = H.val ∨ (H'.val : Set E) = -(H.val : Set E) := Quotient.exact h
  rcases h' with h' | h'
  · exact Subtype.ext (SetLike.coe_injective h'.symm)
  · obtain ⟨x, hx⟩ := hC
    have hx' : x ∈ (H.val : Set E) ∩ -(H.val : Set E) := ⟨hH hx, by rw [← h']; exact hH' hx⟩
    have hd : finrank ℝ (vectorSpan ℝ X) = 5 := by
      rw [← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top, h5]
    exact (eq_empty_iff_forall_notMem.1 (hc.inter_neg_eq_empty H.val.isFaceOf
      (H.val.coe_ne_of_rank_eq_finrank (H.property.trans hd.symm) (by omega))) x hx').elim

/-- In `ZMod q`, `i + k ≠ i` for `0 < k < q`. -/
private theorem add_ne_self_of_lt {q : ℕ} (i : ZMod q) {k : ℕ} (hk : 0 < k)
    (hk' : k < q) : i + k ≠ i := by
  intro h
  have h0 : ((k : ℕ) : ZMod q) = 0 := by simpa using h
  rw [ZMod.natCast_eq_zero_iff] at h0
  exact absurd (Nat.le_of_dvd hk h0) (by omega)

/-! ### Step 6: the matching bound for one square orbit -/

/-- **Source ledger (f)**, Step 6: if `Γ(𝒜)` is a matching, a source-square orbit `σ` with
`q_σ ≥ 4` has `m_σ ≤ 2 (q_σ - 3)`, with equality only if `q_σ = 4` and `m_σ = 2`. Label the facets
through a lift `C` cyclically by `ZMod q_σ` (`PolytopeSet.exists_polygonLink`) and mark the
selected ones; there are `m_σ` marks (source square (b)). Three consecutive marks are
impossible: the middle facet is a source, its ridges through the square `C` have six vertices
(type A ridges (b)), and its node would be prism-adjacent to the two distinct nodes of its
neighbours. Then cycle marks applies. `f₀ X = 18` is not used. -/
theorem squareMult_le_of_isSourceMatching (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) {𝒜 : Set (AntipodalPairs X 5)}
    (h𝒜 : ∀ π ∈ 𝒜, IsSourcePair π) (hmatch : IsSourceMatching 𝒜) {σ : AntipodalPairs X 3}
    (hσ : σ ∈ sourceSquares 𝒜) (hq : 4 ≤ orbitFacetMult σ) :
    (squareMult 𝒜 σ : ℤ) ≤ 2 * ((orbitFacetMult σ : ℤ) - 3) ∧
      ((squareMult 𝒜 σ : ℤ) = 2 * ((orbitFacetMult σ : ℤ) - 3) →
        orbitFacetMult σ = 4 ∧ squareMult 𝒜 σ = 2) := by
  classical
  obtain ⟨-, -, C, -, rfl, -, hC4, -⟩ := hσ
  have hd : finrank ℝ (vectorSpan ℝ X) = 5 := by
    rw [← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top, h5]
  obtain ⟨-, -, e, he⟩ := hX.exists_polygonLink hd (C := C.val) (by rw [C.property])
  rw [orbitFacetMult_mk hc, facetMult_coe] at hq ⊢
  generalize Nat.card {H : Face X // C.val ≤ H ∧ H.rank = 5} = q at e he hq ⊢
  have : NeZero q := ⟨by omega⟩
  have hCne : (C.val : Set E).Nonempty := C.val.nonempty_of_rank_eq_add_one (k := 2) C.property
  -- the facet `H i` of the cyclic labelling, and its node
  let H : ZMod q → {F : Face X // F.rank = 5} := fun i ↦ ⟨(e i).val, (e i).property.2⟩
  have hCH : ∀ i, (C.val : Set E) ⊆ (H i).val := fun i ↦ (e i).property.1
  have hinj : ∀ i j, Quotient.mk (antipodalSetoid X 5) (H i) = Quotient.mk _ (H j) → i = j :=
    fun i j h ↦ e.injective (Subtype.ext (congrArg (fun G : {F : Face X // F.rank = 5} ↦ G.val)
      (eq_of_mk_eq hfull hc h5 hCne (hCH i) (hCH j) h)))
  -- the marks: the selected nodes
  let S : Finset (ZMod q) := Finset.univ.filter fun i ↦ Quotient.mk _ (H i) ∈ 𝒜
  have hS : S.card = squareMult 𝒜 (Quotient.mk _ C) := by
    have himg : {π | π ∈ 𝒜 ∧ SquareIn (Quotient.mk _ C) π} =
        (fun i ↦ (Quotient.mk (antipodalSetoid X 5) (H i) : AntipodalPairs X 5)) ''
          (S : Set (ZMod q)) := by
      ext π
      constructor
      · rintro ⟨hπ, C', F', hC', rfl, -, hC'F'⟩
        -- a facet of the pair `π` contains `C`
        obtain ⟨G, hG, hCG⟩ : ∃ G : {F : Face X // F.rank = 5},
            Quotient.mk (antipodalSetoid X 5) G = Quotient.mk _ F' ∧ (C.val : Set E) ⊆ G.val := by
          have h' : (C.val : Set E) = C'.val ∨ (C.val : Set E) = -(C'.val : Set E) :=
              Quotient.exact hC'
          rcases h' with h' | h'
          · exact ⟨F', rfl, h' ▸ hC'F'⟩
          · refine ⟨⟨⟨-(F'.val : Set E), hc.isFaceOf_neg F'.val.isFaceOf⟩,
              (Face.rank_eq_of_coe_eq_neg rfl).trans F'.property⟩,
              Quotient.sound (Or.inr (neg_neg _).symm), ?_⟩
            rw [h']
            exact Set.neg_subset_neg.2 hC'F'
        obtain ⟨i, hi⟩ := e.surjective ⟨G.val, hCG, G.property⟩
        have hHi : H i = G :=
          Subtype.ext (congrArg (fun G : {H : Face X // C.val ≤ H ∧ H.rank = 5} ↦ G.val) hi)
        refine ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, by simp only [hHi, hG]⟩
        show Quotient.mk _ (H i) ∈ 𝒜
        rw [hHi, hG]
        exact hπ
      · rintro ⟨i, hi, rfl⟩
        exact ⟨(Finset.mem_filter.1 hi).2, C, H i, rfl, rfl, hC4, hCH i⟩
    change S.card = Set.ncard {π | π ∈ 𝒜 ∧ SquareIn (Quotient.mk _ C) π}
    rw [himg]
    exact ((Set.ncard_image_of_injective (S : Set (ZMod q)) fun i j h ↦ hinj i j h).trans
      (Set.ncard_coe_finset S)).symm
  -- no three consecutive marks
  have hno : ∀ i : ZMod q, ¬(i ∈ S ∧ i + 1 ∈ S ∧ i + 2 ∈ S) := by
    rintro i ⟨h0, h1, h2⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1 h2
    rw [← one_add_one_eq_two, ← add_assoc] at h2
    have hA := (isSourcePair_mk_iff (H (i + 1))).1 (h𝒜 _ h1)
    have hpF : PolytopeSet ((H (i + 1)).val : Set E) := (H (i + 1)).val.isFaceOf.polytopeSet hX
    -- a ridge of the source `H (i + 1)` through the square `C` has six vertices
    have h6 : ∀ R : Face X, C.val ≤ R → R.rank + 1 = 5 → (R : Set E) ⊆ (H (i + 1)).val →
        (extremePoints ℝ (R : Set E)).ncard = 6 := by
      intro R hCR hR hRH
      obtain ⟨C', hC'⟩ := Face.exists_ofFace_eq (H (i + 1)).val C.val (hCR.trans hRH)
      obtain ⟨R', hR'⟩ := Face.exists_ofFace_eq (H (i + 1)).val R hRH
      have := (CombEquiv.typeA_ridges hpF hA).2.2.1 C' R' (by rw [← Face.rank_ofFace, hC',
                                                                C.property])
        (by rw [← Face.coe_ofFace, hC', hC4])
        (fun x hx ↦ by
          have hx' : x ∈ (R : Set E) := hCR (by rw [← hC']; exact hx)
          rw [← hR'] at hx'
          exact hx')
        (by rw [← Face.rank_ofFace, hR']; omega)
      rwa [← Face.coe_ofFace, hR'] at this
    obtain ⟨R₁, hCR₁, hR₁, hR₁eq⟩ := he i
    obtain ⟨R₂, hCR₂, hR₂, hR₂eq⟩ := he (i + 1)
    have hadj₁ : IsPrismAdjacent (Quotient.mk _ (H (i + 1))) (Quotient.mk _ (H i)) :=
      ⟨fun h ↦ add_ne_self_of_lt i (k := 1) (by omega) (by omega) (by
          simpa using hinj _ _ h),
        H (i + 1), H i, rfl, rfl, R₁, by omega,
        h6 R₁ hCR₁ hR₁ (fun x hx ↦ by rw [← hR₁eq] at hx; exact hx.2),
        ((inter_comm _ _).trans hR₁eq).symm⟩
    have hadj₂ : IsPrismAdjacent (Quotient.mk _ (H (i + 1))) (Quotient.mk _ (H (i + 1 + 1))) :=
      ⟨fun h ↦ add_ne_self_of_lt (i + 1) (k := 1) (by omega) (by omega) (by
          simpa using (hinj _ _ h).symm),
        H (i + 1), H (i + 1 + 1), rfl, rfl, R₂, by omega,
        h6 R₂ hCR₂ hR₂ (fun x hx ↦ by rw [← hR₂eq] at hx; exact hx.1), hR₂eq.symm⟩
    have h02 := hinj _ _ (hmatch _ h1 _ h0 _ h2 hadj₁ hadj₂)
    exact add_ne_self_of_lt i (k := 2) (by omega) (by omega) (by
      have h11 : ((2 : ℕ) : ZMod q) = 1 + 1 := by norm_num
      rw [h11, ← add_assoc]
      exact h02.symm)
  refine ⟨hS ▸ card_le_two_mul_sub_three_of_not_three_consecutive S hno hq, fun heq ↦ ?_⟩
  rw [← hS] at heq ⊢
  exact eq_four_of_card_eq_two_mul_sub_three_of_not_three_consecutive S hno hq heq

/-! ### Step 7: the double count of the triples `(π, π', σ)` -/

/-- **Source ledger (f)**, Step 7: the double count of the triples `(π, π', σ)` with
`π ≠ π'` selected and `σ` a square orbit contained in both. By orbits it is
`∑_σ m_σ (m_σ - 1)`; by ordered pairs it is `∑_{π ≠ π'} c(π, π')`, where `c = 3` on the `2M`
prism-adjacent pairs (common squares (a)) and `c ∈ {0, 2}` otherwise (common squares
(c)). The ordered pairs with `c = 2` are the darts of a simple graph, so they number `2g`. -/
private theorem finsum_squareMult_mul_sub_one (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h18 : (extremePoints ℝ X).ncard = 18) {𝒜 : Set (AntipodalPairs X 5)}
    (h𝒜 : ∀ π ∈ 𝒜, IsSourcePair π) :
    ∃ g : ℤ, ∑ᶠ σ : AntipodalPairs X 3, (squareMult 𝒜 σ : ℤ) * ((squareMult 𝒜 σ : ℤ) - 1) =
      3 * (sourceEdges 𝒜).ncard + 4 * g := by
  classical
  have := hX.finite_face
  have : Finite (AntipodalPairs X 3) := Quotient.finite _
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  have := Fintype.ofFinite (AntipodalPairs X 3)
  have := Fintype.ofFinite (AntipodalPairs X 5)
  -- `b σ π = [π ∈ 𝒜 ∧ σ ⊆ π]`, so that `m_σ = ∑_π b σ π`
  let b : AntipodalPairs X 3 → AntipodalPairs X 5 → ℤ := fun σ π ↦
    if π ∈ 𝒜 ∧ SquareIn σ π then 1 else 0
  have hm : ∀ σ, (squareMult 𝒜 σ : ℤ) = ∑ π, b σ π := fun σ ↦ by
    rw [squareMult, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Finset.natCast_card_filter]
  have hcs : ∀ π π' : AntipodalPairs X 5, ((commonSquares π π').ncard : ℤ) =
      ∑ σ, if SquareIn σ π ∧ SquareIn σ π' then 1 else 0 := fun π π' ↦ by
    change ((Set.ncard {σ | SquareIn σ π ∧ SquareIn σ π'} : ℕ) : ℤ) = _
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred,
      Finset.natCast_card_filter]
  -- the ordered pairs sharing two orbits are the darts of a simple graph
  let G : SimpleGraph (AntipodalPairs X 5) :=
    { Adj := fun π π' ↦ π ≠ π' ∧ π ∈ 𝒜 ∧ π' ∈ 𝒜 ∧ (commonSquares π π').ncard = 2
      symm := ⟨fun π π' ⟨h, h1, h2, h3⟩ ↦
        ⟨h.symm, h2, h1, by rwa [show commonSquares π' π = commonSquares π π' from
          Set.ext fun _ ↦ and_comm]⟩⟩
      loopless := ⟨fun π h ↦ h.1 rfl⟩ }
  have hdeg : ∑ π, ∑ π', (if G.Adj π π' then (1 : ℤ) else 0) = 2 * (G.edgeFinset.card : ℤ) := by
    have := G.sum_degrees_eq_twice_card_edges
    simp only [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
      at this
    rw [Finset.sum_congr rfl fun π _ ↦ (Finset.natCast_card_filter _ _).symm]
    exact_mod_cast this
  -- the orbit side
  have horb : ∀ σ, (squareMult 𝒜 σ : ℤ) * ((squareMult 𝒜 σ : ℤ) - 1) =
      ∑ π, ∑ π', if π ≠ π' then b σ π * b σ π' else 0 := fun σ ↦ by
    have hsplit : ∀ π π', (if π ≠ π' then b σ π * b σ π' else 0) =
        b σ π * b σ π' - if π = π' then b σ π * b σ π' else 0 := fun π π' ↦ by
      by_cases h : π = π' <;> simp [h]
    have hbb : ∀ π, b σ π * b σ π = b σ π := fun π ↦ by simp only [b]; split_ifs <;> simp
    simp only [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, hbb,
      ← Finset.mul_sum, ← Finset.sum_mul, hm]
    ring
  -- the pair side
  have hpair : ∀ π π' : AntipodalPairs X 5, (∑ σ, if π ≠ π' then b σ π * b σ π' else 0) =
      3 * (if (π, π') ∈ sourceEdges 𝒜 then 1 else 0) + 2 * (if G.Adj π π' then 1 else 0) := by
    intro π π'
    by_cases hne : π = π'
    · subst hne
      have h1 : (π, π) ∉ sourceEdges 𝒜 := fun h ↦ h.2.2.1 rfl
      have h2 : ¬ G.Adj π π := fun h ↦ h.1 rfl
      simp only [ne_eq, not_true_eq_false, ite_false, Finset.sum_const_zero, ite_eq_right h1,
        ite_eq_right h2]
      norm_num
    have hb : ∀ σ, b σ π * b σ π' = if π ∈ 𝒜 ∧ π' ∈ 𝒜 then
        (if SquareIn σ π ∧ SquareIn σ π' then 1 else 0) else 0 := fun σ ↦ by
      simp only [b]
      by_cases h1 : π ∈ 𝒜 <;> by_cases h2 : π' ∈ 𝒜 <;> by_cases h3 : SquareIn σ π <;>
        by_cases h4 : SquareIn σ π' <;> simp [h1, h2, h3, h4]
    simp only [ne_eq, hne, not_false_eq_true, ite_true, hb]
    by_cases hA : π ∈ 𝒜 ∧ π' ∈ 𝒜
    · simp only [hA, and_self, ite_true, ← hcs]
      by_cases hadj : IsPrismAdjacent π π'
      · have h3 := ncard_commonSquares_of_isPrismAdjacent hX hfull hc h5 (h𝒜 π hA.1) hadj
        have hG : ¬ G.Adj π π' := fun h ↦ by have := h.2.2.2; omega
        rw [ite_eq_left ⟨hA.1, hA.2, hadj⟩, ite_eq_right hG, h3]
        norm_num
      · have hE : (π, π') ∉ sourceEdges 𝒜 := fun h ↦ hadj h.2.2
        rcases ncard_commonSquares_of_not_isPrismAdjacent hX hfull hc h5 h18 (h𝒜 π hA.1)
          (h𝒜 π' hA.2) hne hadj with h0 | h2
        · have hG : ¬ G.Adj π π' := fun h ↦ by have := h.2.2.2; omega
          rw [ite_eq_right hE, ite_eq_right hG, h0]
          norm_num
        · rw [ite_eq_right hE, ite_eq_left ⟨hne, hA.1, hA.2, h2⟩, h2]
          norm_num
    · have hE : (π, π') ∉ sourceEdges 𝒜 := fun h ↦ hA ⟨h.1, h.2.1⟩
      have hG : ¬ G.Adj π π' := fun h ↦ hA ⟨h.2.1, h.2.2.1⟩
      simp [hA, hE, hG]
  have hE : ((sourceEdges 𝒜).ncard : ℤ) =
      ∑ π, ∑ π', if (π, π') ∈ sourceEdges 𝒜 then 1 else 0 := by
    rw [Set.ncard_eq_toFinset_card', ← Fintype.sum_prod_type']
    simp only [Prod.mk.eta, Finset.sum_boole]
    congr 2
    ext p
    simp
  refine ⟨G.edgeFinset.card, ?_⟩
  rw [finsum_eq_sum_of_fintype, Finset.sum_congr rfl fun σ _ ↦ horb σ, Finset.sum_comm]
  simp only [fun π ↦ Finset.sum_comm (s := (Finset.univ : Finset (AntipodalPairs X 3)))
    (t := (Finset.univ : Finset (AntipodalPairs X 5))) (f := fun σ π' ↦
      if π ≠ π' then b σ π * b σ π' else 0), hpair, Finset.sum_add_distrib, ← Finset.mul_sum,
    hdeg, ← hE]
  ring

/-! ### Step 7 and clause (f) -/

/-- **Source ledger (f)**, first inequality: if `Γ(𝒜)` is a matching, then
`6 A ≤ D + V_𝒮 - [V_𝒮 ≢ 2M (mod 4)]`, with `2M = |sourceEdges 𝒜|`. By source square (a) and
source ledger (a), `6 A = D + ∑_{q_σ ≥ 4} m_σ`, and Step 6 bounds the sum by `V_𝒮`. In the
equality case every nontriangular orbit has `q_σ = 4` and `m_σ = 2`, so
`V_𝒮 = 2 |𝒪_{≥4}| = ∑_σ m_σ (m_σ - 1)`, which is `3 · 2M + 4g` by the double count of Step 7;
since `V_𝒮` is even, `2M` is even and `V_𝒮 ≡ 2M (mod 4)`. -/
theorem source_ledger_matching [FiniteDimensional ℝ E] (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard = 18)
    {𝒜 : Set (AntipodalPairs X 5)} (h𝒜 : ∀ π ∈ 𝒜, IsSourcePair π)
    (hmatch : IsSourceMatching 𝒜) :
    6 * (𝒜.ncard : ℤ) ≤ (selectedQP 𝒜).ncard + sourceSquareDefect 𝒜 -
      (if sourceSquareDefect 𝒜 ≡ ((sourceEdges 𝒜).ncard : ℤ) [ZMOD 4] then 0 else 1) := by
  classical
  have := hX.finite_face
  have : Finite (AntipodalPairs X 3) := Quotient.finite _
  have := Fintype.ofFinite (AntipodalPairs X 3)
  have h3 : ∀ σ ∈ sourceSquares 𝒜, 3 ≤ orbitFacetMult σ := fun σ hσ ↦
    three_le_orbitFacetMult hX hfull hc h5 hσ
  -- the finite sets: `𝒪`, its nontriangular part `T` and its triangular part `U`
  set S : Finset (AntipodalPairs X 3) := (sourceSquares 𝒜).toFinset with hS
  set T : Finset (AntipodalPairs X 3) := S.filter fun σ ↦ 4 ≤ orbitFacetMult σ with hTdef
  set U : Finset (AntipodalPairs X 3) := S.filter fun σ ↦ ¬ 4 ≤ orbitFacetMult σ with hUdef
  have hT4 : ∀ σ ∈ T, σ ∈ sourceSquares 𝒜 ∧ 4 ≤ orbitFacetMult σ := fun σ hσ ↦
    ⟨Set.mem_toFinset.1 (Finset.mem_filter.1 hσ).1, (Finset.mem_filter.1 hσ).2⟩
  have hU1 : ∀ σ ∈ U, squareMult 𝒜 σ = 1 := fun σ hσ ↦ by
    obtain ⟨hσS, hσ4⟩ := Finset.mem_filter.1 hσ
    have hσ' := Set.mem_toFinset.1 hσS
    exact squareMult_eq_one_of_orbitFacetMult_eq_three hX hfull hc h5 h18 h𝒜 hσ'
      (by have := h3 σ hσ'; omega)
  have hUcard : (U.card : ℤ) = (selectedQP 𝒜).ncard := by
    rw [ncard_selectedQP_eq hX hfull hc h5 h18 h𝒜, ← Set.ncard_coe_finset]
    congr 2
    ext σ
    simp only [hUdef, hS, Finset.coe_filter, Set.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h, h4⟩ ↦ ⟨h, by have := h3 σ h; omega⟩, fun ⟨h, h4⟩ ↦ ⟨h, by omega⟩⟩
  have hUsum : ∑ σ ∈ U, (squareMult 𝒜 σ : ℤ) = (selectedQP 𝒜).ncard := by
    rw [← hUcard, Finset.card_eq_sum_ones, Nat.cast_sum]
    exact Finset.sum_congr rfl fun σ hσ ↦ by rw [hU1 σ hσ]
  -- `6 A = D + ∑_{𝒪≥4} m_σ`
  have hA := finsum_squareMult hX hfull hc h5 𝒜 h𝒜
  rw [finsum_mem_eq_toFinset_sum, ← hS, ← Finset.sum_filter_add_sum_filter_not S
    (fun σ ↦ 4 ≤ orbitFacetMult σ), ← hTdef, ← hUdef, hUsum] at hA
  -- Step 6 and `V_𝒮 = ∑_{𝒪≥4} 2 (q_σ - 3)`
  have hle := fun σ (hσ : σ ∈ T) ↦
    squareMult_le_of_isSourceMatching hX hfull hc h5 h𝒜 hmatch (hT4 σ hσ).1 (hT4 σ hσ).2
  have hVS : sourceSquareDefect 𝒜 = ∑ σ ∈ T, 2 * ((orbitFacetMult σ : ℤ) - 3) := by
    have hTset : {σ ∈ sourceSquares 𝒜 | 4 ≤ orbitFacetMult σ} = ↑T := by
      ext σ
      simp [hTdef, hS]
    rw [sourceSquareDefect, hTset, finsum_mem_coe_finset, Finset.mul_sum]
  have hsum : ∑ σ ∈ T, (squareMult 𝒜 σ : ℤ) ≤ sourceSquareDefect 𝒜 := by
    rw [hVS]
    exact Finset.sum_le_sum fun σ hσ ↦ (hle σ hσ).1
  -- Step 7: in the equality case, `V_𝒮 ≡ 2M (mod 4)`
  have hpar : 6 * (𝒜.ncard : ℤ) = (selectedQP 𝒜).ncard + sourceSquareDefect 𝒜 →
      sourceSquareDefect 𝒜 ≡ ((sourceEdges 𝒜).ncard : ℤ) [ZMOD 4] := by
    intro heq
    have hall : ∀ σ ∈ T, orbitFacetMult σ = 4 ∧ squareMult 𝒜 σ = 2 := by
      rw [hVS] at heq
      have := (Finset.sum_eq_sum_iff_of_le fun σ hσ ↦ (hle σ hσ).1).1 (by linarith)
      exact fun σ hσ ↦ (hle σ hσ).2 (this σ hσ)
    have hVT : sourceSquareDefect 𝒜 = 2 * T.card := by
      rw [hVS, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ hσ ↦ by rw [(hall σ hσ).1]; norm_num
    obtain ⟨g, hg⟩ := finsum_squareMult_mul_sub_one hX hfull hc h5 h18 h𝒜
    have hmm : ∑ᶠ σ : AntipodalPairs X 3, (squareMult 𝒜 σ : ℤ) * ((squareMult 𝒜 σ : ℤ) - 1) =
        2 * T.card := by
      -- orbits outside `𝒪` lie in no selected pair
      have hout : ∀ σ ∉ S, (squareMult 𝒜 σ : ℤ) * ((squareMult 𝒜 σ : ℤ) - 1) = 0 := by
        intro σ hσ
        have h0 : squareMult 𝒜 σ = 0 := by
          unfold squareMult
          have hempty : {π ∈ 𝒜 | SquareIn σ π} = ∅ :=
            Set.eq_empty_of_forall_notMem fun π h ↦ hσ (Set.mem_toFinset.2 ⟨π, h⟩)
          rw [hempty, Set.ncard_empty]
        simp [h0]
      rw [finsum_eq_sum_of_fintype, ← Finset.sum_subset (Finset.subset_univ S)
        fun σ _ hσ ↦ hout σ hσ, ← Finset.sum_filter_add_sum_filter_not S (fun σ ↦ 4 ≤
          orbitFacetMult σ), ← hTdef,
        ← hUdef]
      have hT2 : ∑ σ ∈ T, (squareMult 𝒜 σ : ℤ) * ((squareMult 𝒜 σ : ℤ) - 1) = 2 * T.card := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun σ hσ ↦ by rw [(hall σ hσ).2]; norm_num
      have hU0 : ∑ σ ∈ U, (squareMult 𝒜 σ : ℤ) * ((squareMult 𝒜 σ : ℤ) - 1) = 0 :=
        Finset.sum_eq_zero fun σ hσ ↦ by rw [hU1 σ hσ]; norm_num
      rw [hT2, hU0, add_zero]
    rw [hmm] at hg
    rw [Int.ModEq]
    omega
  split_ifs with hmod
  · linarith
  · have hne : 6 * (𝒜.ncard : ℤ) ≠ (selectedQP 𝒜).ncard + sourceSquareDefect 𝒜 :=
      fun h ↦ hmod (hpar h)
    omega

end CentralAt

end KalaiD5
