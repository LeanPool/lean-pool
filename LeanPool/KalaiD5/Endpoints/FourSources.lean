/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.SourceEnvelope
public import LeanPool.KalaiD5.Endpoints.SourcePath

/-!
# Four sources cost sixteen, and the source--defect envelope (c)

Notation: `t = Nat.card (AntipodalPairs X 5)`, `V = polygonDefect X`, a selection `𝒜` is a set of
source pairs and `A = 𝒜.ncard`. `X` is a full-dimensional five-polytope centred at `0` with `18`
vertices.

* `CentralAt.sixteen_le_polygonDefect_of_four_le_ncard`: on `t ≤ 9`, four selected source
  pairs give `V ≥ 16`. If `V < 16`, the source graph of `𝒜` is a matching, it has no edge (an
  edge `uv` would need six residual targets outside `𝒜`), and the source ledger with `M = 0` and
  `D ≤ C(K, 2) ≤ 10` contradicts `V_𝒮 ≤ V < 16` even.
* `CentralAt.source_envelope_four_mul` and `CentralAt.source_envelope_four_mul_sourcePairs`:
  the source envelope (c), `V ≥ 4A` for `t ≤ 9` and `A ≥ 3`, for a selection and for the set of
  all source pairs.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace CentralAt

/-- On at most nine nodes, a selection of at least four source pairs gives `V ≥ 16`. -/
theorem sixteen_le_polygonDefect_of_four_le_ncard [FiniteDimensional ℝ E] (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h18 : (extremePoints ℝ X).ncard = 18) (ht : Nat.card (AntipodalPairs X 5) ≤ 9)
    {𝒜 : Set (AntipodalPairs X 5)} (h𝒜 : ∀ π ∈ 𝒜, IsSourcePair π) :
    4 ≤ 𝒜.ncard → 16 ≤ polygonDefect X := by
  intro h4
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  by_contra hV
  rw [not_le] at hV
  have hmatch := isSourceMatching_of_polygonDefect_lt_sixteen hX hfull hc h5 h18 h𝒜 hV
  have hcompl := Set.ncard_add_ncard_compl 𝒜
  -- `Γ(𝒜)` has no edge: an edge `uv` would need six residual targets outside `𝒜`
  have hM : sourceEdges 𝒜 = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ⟨u, v⟩ ⟨hu, hv, huv⟩ ↦ ?_
    have hN : ∀ w ∈ 𝒜, {ν : AntipodalPairs X 5 | IsPrismAdjacent w ν}.ncard = 4 := fun w hw ↦ by
      obtain ⟨F, rfl, hA⟩ := h𝒜 w hw
      rw [← Nat.card_coe_set_eq]
      exact (prismNeighbours_of_source hX hfull hc h5 h18 F.property hA).1
    have hNu : ({ν | IsPrismAdjacent u ν} \ {v}).ncard = 3 := by
      rw [Set.ncard_sdiff_singleton_of_mem (s := {ν | IsPrismAdjacent u ν}) (a := v) huv,
        hN u hu]
    have hNv : ({ν | IsPrismAdjacent v ν} \ {u}).ncard = 3 := by
      rw [Set.ncard_sdiff_singleton_of_mem (s := {ν | IsPrismAdjacent v ν}) (a := u) huv.symm,
        hN v hv]
    have hdisj : Disjoint ({ν | IsPrismAdjacent u ν} \ {v}) ({ν | IsPrismAdjacent v ν} \ {u}) :=
      Set.disjoint_left.2 fun ν h1 h2 ↦
        not_isPrismAdjacent_of_common hX hfull hc h5 h18 (h𝒜 u hu) h1.1 h2.1 huv
    have hsub : ({ν | IsPrismAdjacent u ν} \ {v}) ∪ ({ν | IsPrismAdjacent v ν} \ {u}) ⊆ 𝒜ᶜ := by
      rintro ν (⟨h1, h1'⟩ | ⟨h2, h2'⟩) hν
      · exact h1' (hmatch u hu v hv ν hν huv h1).symm
      · exact h2' (hmatch v hv u hu ν hν huv.symm h2).symm
    have hu' := Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    omega
  -- the ledger with `M = 0`, `D ≤ C(K, 2) ≤ 10` and `V_𝒮 ≤ V < 16` even
  have hL := source_ledger_matching hX hfull hc h5 h18 h𝒜 hmatch
  rw [hM, Set.ncard_empty] at hL
  have hVS := (source_ledger hX hfull hc h5 h18 h𝒜).2.1
  have hD := ncard_selectedQP_le_choose hX hfull hc h5 h18 h𝒜
  have hK : (qpTargets 𝒜).ncard ≤ 𝒜ᶜ.ncard :=
    Set.ncard_le_ncard (fun π hπ hπ𝒜 ↦ (qpTargets_eligible hX hfull hc h5 h18 h𝒜 hπ).1
      (h𝒜 π hπ𝒜)) (Set.toFinite _)
  have hC : (qpTargets 𝒜).ncard.choose 2 ≤ 10 :=
    (Nat.choose_le_choose 2 (by omega : (qpTargets 𝒜).ncard ≤ 5)).trans (by decide)
  obtain ⟨s, hs⟩ : ∃ s, sourceSquareDefect 𝒜 = 2 * s := ⟨_, rfl⟩
  have hA : (24 : ℤ) ≤ 6 * 𝒜.ncard := by
    have : (4 : ℤ) ≤ 𝒜.ncard := by exact_mod_cast h4
    linarith
  have hD' : ((selectedQP 𝒜).ncard : ℤ) ≤ 10 := by exact_mod_cast hD.trans hC
  split_ifs at hL with hmod
  · rw [hs] at hmod hL hVS
    unfold Int.ModEq at hmod
    push_cast at hmod
    omega
  · rw [hs] at hL hVS
    omega

/-- **Source envelope (c)**, for a selection `𝒜`. -/
theorem source_envelope_four_mul [FiniteDimensional ℝ E] (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h18 : (extremePoints ℝ X).ncard = 18) (ht : Nat.card (AntipodalPairs X 5) ≤ 9)
    {𝒜 : Set (AntipodalPairs X 5)} (h𝒜 : ∀ π ∈ 𝒜, IsSourcePair π) :
    3 ≤ 𝒜.ncard → 4 * (𝒜.ncard : ℤ) ≤ polygonDefect X := by
  intro h3
  have h4 := (source_envelope_three_mul hX hfull hc h5 h18 ht h𝒜).1
  rcases (by omega : 𝒜.ncard = 3 ∨ 𝒜.ncard = 4) with h | h
  · have h12 := twelve_le_polygonDefect_of_three_le_ncard hX hfull hc h5 h18 (by omega) h𝒜 h.ge
    rw [h]
    push_cast
    linarith
  · have h16 := sixteen_le_polygonDefect_of_four_le_ncard hX hfull hc h5 h18 ht h𝒜 h.ge
    rw [h]
    push_cast
    linarith

/-- **Source envelope (c)** for the set of all source pairs. -/
theorem source_envelope_four_mul_sourcePairs [FiniteDimensional ℝ E] (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h18 : (extremePoints ℝ X).ncard = 18) (ht : Nat.card (AntipodalPairs X 5) ≤ 9) :
    3 ≤ {π : AntipodalPairs X 5 | IsSourcePair π}.ncard →
      4 * ({π : AntipodalPairs X 5 | IsSourcePair π}.ncard : ℤ) ≤ polygonDefect X :=
  source_envelope_four_mul hX hfull hc h5 h18 ht fun _ h ↦ h

end CentralAt

end KalaiD5
