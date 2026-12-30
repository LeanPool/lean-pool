/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Recognition.FullProducts

/-!
# Endpoint zero sets at equality for products of two simplices

In the setting (S) of `FullProducts.lean`, with facets indexed by `ρ : Fin (p + 1) ⊕ Fin (q + 1) ≃
{G : Face F // G.rank = p + q}`, a vertex map `ω` and `ν k = facetNormal F (ρ k)`:

* `PolytopeSet.add_one_le_faceCount_sub_self_of_zeroSet_eq_inl` (a): if a proper nonempty `R_S`
  is an exact zero set of the dependency body, then `s(F - F) ≥ (U_r + 1) (U_s + 1) + 1`;
* `PolytopeSet.add_one_le_faceCount_sub_self_of_zeroSet_eq_inr` (b): the same for a proper
  nonempty `C_{S'}`;
* `PolytopeSet.exists_zeroSet_eq_range_of_faceCount_sub_self_eq` (c): at equality
  `s(F - F) = (U_r + 1) (U_s + 1)`, the whole `R`-group and the whole `C`-group are exact zero
  sets.

The proof extends the injection of the families (i)-(iii) of Step 4 of
`le_faceCount_sub_self_of_combEquiv_simplexModel_prod` by one extra pair of faces, indexed through
`Option`: `(A_{S ∪ {i₀}, {j₁}}, A_{S, {j₂}})` for (a), `(A_{{i₁}, S' ∪ {j₀}}, A_{{i₂}, S'})` for
(b). The extra pair is shown to lie outside the three families by `productPairIndices`. The
shared argument is `add_one_le_faceCount_sub_self_of_extra_pair`. In (a) the hypothesis
`1 ≤ q` is needed to choose `j₁ ≠ j₂`; in (b) the hypothesis `1 ≤ p` is needed to choose
`i₁ ≠ i₂`. Part (c) combines `exists_zeroSet_eq_inl` and `exists_zeroSet_eq_inr` with (a) and (b):
the nonempty sets they produce cannot be proper, so they are full. No dimension hypothesis beyond
`hW` is taken.
-/

@[expose] public section

open Module Set Pointwise

namespace KalaiD5

namespace PolytopeSet

variable {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] {F : Set W}

/-- The index type of the three families (i)-(iii) in the count of the
strictly antipodal pairs of a full simplex product. -/
private abbrev FamilyIndex (m n : ℕ) : Type :=
  (DisjointNonemptyPairs m × DisjointNonemptyPairs n) ⊕
    (DisjointNonemptyPairs n ⊕ DisjointNonemptyPairs m)

/-- A pair of faces `(A_{IJ}, A_{I'J'})` that is outside the families (i)-(iii) adds one to the
count of the strict-pair count: if `(I, J, I', J')` has nonempty index sets, neither face
is `F`, `R_{I ∩ I'} ∪ C_{J ∩ J'}` is an exact zero set of the dependency body, and the quadruple is
not of the form `productPairIndices S S' x`, where `R_S` and `C_{S'}` are exact zero sets, then
`s(F - F) ≥ (U_r + 1) (U_s + 1) + 1`. -/
private theorem add_one_le_faceCount_sub_self_of_extra_pair (hF : PolytopeSet F)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F) {p q : ℕ} (hW : finrank ℝ W = p + q)
    {ρ : Fin (p + 1) ⊕ Fin (q + 1) ≃ {G : Face F // G.rank = p + q}}
    {ω : Fin (p + 1) × Fin (q + 1) ≃ extremePoints ℝ F}
    (hρω : ∀ i j k, (ω (i, j) : W) ∉ ((ρ k : Face F) : Set W) ↔ k = Sum.inl i ∨ k = Sum.inr j)
    {S : Finset (Fin (p + 1))} {S' : Finset (Fin (q + 1))} (hS : S.Nonempty) (hS' : S'.Nonempty)
    (hzS : ∃ z ∈ depBody fun k ↦ facetNormal F ((ρ k : Face F) : Set W),
      {k | z k = 0} = Sum.inl '' (S : Set (Fin (p + 1))))
    (hzS' : ∃ z ∈ depBody fun k ↦ facetNormal F ((ρ k : Face F) : Set W),
      {k | z k = 0} = Sum.inr '' (S' : Set (Fin (q + 1))))
    (π : (Finset (Fin (p + 1)) × Finset (Fin (q + 1))) ×
      (Finset (Fin (p + 1)) × Finset (Fin (q + 1))))
    (hπ : (π.1.1.Nonempty ∧ π.1.2.Nonempty) ∧ (π.2.1.Nonempty ∧ π.2.2.Nonempty))
    (hπ1 : ∃ k, k ∉ Sum.inl '' (π.1.1 : Set (Fin (p + 1))) ∪ Sum.inr '' (π.1.2 : Set (Fin (q + 1))))
    (hπ2 : ∃ k, k ∉ Sum.inl '' (π.2.1 : Set (Fin (p + 1))) ∪ Sum.inr '' (π.2.2 : Set (Fin (q + 1))))
    (hπz : ∃ z ∈ depBody fun k ↦ facetNormal F ((ρ k : Face F) : Set W),
      {k | z k = 0} = Sum.inl '' ((π.1.1 ∩ π.2.1 : Finset (Fin (p + 1))) : Set (Fin (p + 1))) ∪
        Sum.inr '' ((π.1.2 ∩ π.2.2 : Finset (Fin (q + 1))) : Set (Fin (q + 1))))
    (hπnew : ∀ x, productPairIndices S S' x ≠ π) :
    (3 ^ (p + 1) - 2 ^ (p + 2) + 2) * (3 ^ (q + 1) - 2 ^ (q + 2) + 2) + 1 ≤
      (faceCount (F - F) : ℤ) := by
  classical
  let e : Fin (p + 1) ⊕ Fin (q + 1) ≃ {G : Face F // G.rank = finrank ℝ W} :=
    ρ.trans (Equiv.subtypeEquivRight fun G ↦ by rw [hW])
  have hρω' : ∀ i j k, (ω (i, j) : W) ∉ ((e k : Face F) : Set W) ↔
      k = Sum.inl i ∨ k = Sum.inr j := hρω
  -- the faces `A_{IJ}` (junk values for empty index sets)
  have hA : ∀ IJ : Finset (Fin (p + 1)) × Finset (Fin (q + 1)), ∃ A : Face F,
      IJ.1.Nonempty → IJ.2.Nonempty → (A : Set W).Nonempty ∧
        {k | ¬ (A : Set W) ⊆ ((e k : Face F) : Set W)} =
          Sum.inl '' (IJ.1 : Set (Fin (p + 1))) ∪ Sum.inr '' (IJ.2 : Set (Fin (q + 1))) := by
    intro IJ
    by_cases h : IJ.1.Nonempty ∧ IJ.2.Nonempty
    · obtain ⟨A, hA⟩ := hF.exists_face_missing_eq hρω h.1 h.2
      exact ⟨A, fun _ _ ↦ hA⟩
    · exact ⟨⟨F, IsFaceOf.self hF.convex⟩, fun h1 h2 ↦ (h ⟨h1, h2⟩).elim⟩
  choose A hA using hA
  -- a face inside a facet is not `F`: every facet misses the core point `0`
  have hAne : ∀ IJ : Finset (Fin (p + 1)) × Finset (Fin (q + 1)), IJ.1.Nonempty →
      IJ.2.Nonempty →
      (∃ k, k ∉ Sum.inl '' (IJ.1 : Set (Fin (p + 1))) ∪ Sum.inr '' (IJ.2 : Set (Fin (q + 1)))) →
      (A IJ : Set W) ≠ F := by
    rintro IJ h1 h2 ⟨k, hk⟩ hAF
    have hsub : (A IJ : Set W) ⊆ ((e k : Face F) : Set W) := by
      by_contra h
      exact hk (by rw [← (hA IJ h1 h2).2]; exact h)
    rw [hAF] at hsub
    have := (coe_eq_setOf_facetNormal hF h0 (e k).property).subset (hsub (zero_mem_of_core h0))
    simp at this
  obtain ⟨z0, hz0, hpos⟩ := exists_pos_mem_depBody e hF h0
  -- `A` is injective on pairs of nonempty index sets
  have hAinj : ∀ IJ IJ' : Finset (Fin (p + 1)) × Finset (Fin (q + 1)), IJ.1.Nonempty →
      IJ.2.Nonempty → IJ'.1.Nonempty → IJ'.2.Nonempty → A IJ = A IJ' → IJ = IJ' := by
    intro IJ IJ' h1 h2 h1' h2' hAA
    have := (hA IJ h1 h2).2
    rw [hAA, (hA IJ' h1' h2').2] at this
    obtain ⟨ha, hb⟩ := image_inl_union_image_inr_inj this
    exact Prod.ext ha.symm hb.symm
  -- the index data: the three families, and the extra quadruple for `none`
  let idx : Option (FamilyIndex (p + 1) (q + 1)) →
      (Finset (Fin (p + 1)) × Finset (Fin (q + 1))) ×
        (Finset (Fin (p + 1)) × Finset (Fin (q + 1))) :=
    fun o ↦ o.elim π (productPairIndices S S')
  have hspec : ∀ o, ((idx o).1.1.Nonempty ∧ (idx o).1.2.Nonempty) ∧
      ((idx o).2.1.Nonempty ∧ (idx o).2.2.Nonempty) ∧
      (∃ k, k ∉ Sum.inl '' ((idx o).1.1 : Set (Fin (p + 1))) ∪
        Sum.inr '' ((idx o).1.2 : Set (Fin (q + 1)))) ∧
      (∃ k, k ∉ Sum.inl '' ((idx o).2.1 : Set (Fin (p + 1))) ∪
        Sum.inr '' ((idx o).2.2 : Set (Fin (q + 1)))) ∧
      ∃ z ∈ depBody fun k ↦ facetNormal F ((e k : Face F) : Set W),
        {k | z k = 0} =
          Sum.inl '' (((idx o).1.1 ∩ (idx o).2.1 : Finset (Fin (p + 1))) : Set (Fin (p + 1))) ∪
            Sum.inr '' (((idx o).1.2 ∩ (idx o).2.2 : Finset (Fin (q + 1))) :
              Set (Fin (q + 1))) := by
    rintro (_ | x)
    · exact ⟨hπ.1, hπ.2, hπ1, hπ2, hπz⟩
    · obtain ⟨hx1, hx2, hk, hk', hcase⟩ := productPairIndices_spec hS hS' x
      refine ⟨hx1, hx2, hk, hk', ?_⟩
      obtain ⟨zS, hzSm, hzSeq⟩ := hzS
      obtain ⟨zS', hzSm', hzSeq'⟩ := hzS'
      change ∃ z ∈ depBody fun k ↦ facetNormal F ((e k : Face F) : Set W),
        {k | z k = 0} = Sum.inl '' (((productPairIndices S S' x).1.1 ∩
          (productPairIndices S S' x).2.1 : Finset (Fin (p + 1))) : Set (Fin (p + 1))) ∪
          Sum.inr '' (((productPairIndices S S' x).1.2 ∩ (productPairIndices S S' x).2.2 :
            Finset (Fin (q + 1))) : Set (Fin (q + 1)))
      rcases hcase with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb]
      · refine ⟨z0, hz0, ?_⟩
        ext k
        simp [(hpos k).ne']
      · exact ⟨zS, hzSm, by simpa using hzSeq⟩
      · exact ⟨zS', hzSm', by simpa using hzSeq'⟩
  have := hF.finite_face
  rw [faceCount_sub_self_eq_one_add_natCard_exists_mem_depBody e hF h0]
  refine le_trans ?_ (Nat.cast_le.2 (Nat.add_le_add_left (Nat.card_le_card_of_injective
    (fun o ↦ ⟨(A (idx o).1, A (idx o).2), ?mem⟩) ?inj) 1))
  case mem =>
    obtain ⟨⟨h1, h2⟩, ⟨h1', h2'⟩, hk, hk', hz⟩ := hspec o
    refine ⟨⟨(hA _ h1 h2).1, hAne _ h1 h2 hk⟩, ⟨(hA _ h1' h2').1, hAne _ h1' h2' hk'⟩, ?_⟩
    rw [(hA _ h1 h2).2, (hA _ h1' h2').2, inter_image_inl_union_image_inr]
    exact hz
  case inj =>
    intro o o' h
    have h := congrArg Subtype.val h
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2⟩, ⟨h1', h2'⟩, -⟩ := hspec o
    obtain ⟨⟨g1, g2⟩, ⟨g1', g2'⟩, -⟩ := hspec o'
    have hidx : idx o = idx o' :=
      Prod.ext (hAinj _ _ h1 h2 g1 g2 h.1) (hAinj _ _ h1' h2' g1' g2' h.2)
    rcases o with _ | x <;> rcases o' with _ | y
    · rfl
    · exact (hπnew y hidx.symm).elim
    · exact (hπnew x hidx).elim
    · exact congrArg some (productPairIndices_injective hS hS' hidx)
  rw [Finite.card_option, Nat.card_sum, Nat.card_sum, Nat.card_prod]
  push_cast
  rw [natCard_disjointNonemptyPairs, natCard_disjointNonemptyPairs]
  apply le_of_eq
  ring

/-- In the setting (S) with `s ≥ 2`
(`1 ≤ q`), if `R_S` for a proper nonempty `S` is an exact zero set of the dependency body, then
`s(F - F) ≥ (U_r + 1) (U_s + 1) + 1`, where `U_r + 1 = 3 ^ (p + 1) - 2 ^ (p + 2) + 2`. The extra
pair of faces is `(A_{S ∪ {i₀}, {j₁}}, A_{S, {j₂}})`. -/
theorem add_one_le_faceCount_sub_self_of_zeroSet_eq_inl (hF : PolytopeSet F)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F) {p q : ℕ} (hW : finrank ℝ W = p + q)
    {ρ : Fin (p + 1) ⊕ Fin (q + 1) ≃ {G : Face F // G.rank = p + q}}
    {ω : Fin (p + 1) × Fin (q + 1) ≃ extremePoints ℝ F}
    (hρω : ∀ i j k, (ω (i, j) : W) ∉ ((ρ k : Face F) : Set W) ↔ k = Sum.inl i ∨ k = Sum.inr j)
    (hq : 1 ≤ q) {S : Finset (Fin (p + 1))} (hS : S.Nonempty) (hSu : S ≠ Finset.univ)
    (hz : ∃ z ∈ depBody fun k ↦ facetNormal F ((ρ k : Face F) : Set W),
      {k | z k = 0} = Sum.inl '' (S : Set (Fin (p + 1)))) :
    (3 ^ (p + 1) - 2 ^ (p + 2) + 2) * (3 ^ (q + 1) - 2 ^ (q + 2) + 2) + 1 ≤
      (faceCount (F - F) : ℤ) := by
  classical
  let e : Fin (p + 1) ⊕ Fin (q + 1) ≃ {G : Face F // G.rank = finrank ℝ W} :=
    ρ.trans (Equiv.subtypeEquivRight fun G ↦ by rw [hW])
  have hρω' : ∀ i j k, (ω (i, j) : W) ∉ ((e k : Face F) : Set W) ↔
      k = Sum.inl i ∨ k = Sum.inr j := hρω
  obtain ⟨S', hS', hz'⟩ := exists_zeroSet_eq_inr hF h0 e (ω := fun x ↦ ω x) hρω'
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, i₀ ∉ S := by
    by_contra h
    push Not at h
    exact hSu (Finset.eq_univ_iff_forall.2 h)
  obtain ⟨j₁, j₂, hj⟩ : ∃ j₁ j₂ : Fin (q + 1), j₁ ≠ j₂ :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
  have hSS : ¬ Disjoint S S := by simpa using hS.ne_empty
  refine add_one_le_faceCount_sub_self_of_extra_pair hF h0 hW hρω hS hS' hz hz'
    ((S ∪ {i₀}, {j₁}), (S, {j₂})) ⟨⟨⟨i₀, by simp⟩, by simp⟩, hS, by simp⟩
    ⟨Sum.inr j₂, by simp [hj.symm]⟩ ⟨Sum.inr j₁, by simp [hj]⟩ ?_ ?_
  · obtain ⟨z, hzm, hzeq⟩ := hz
    refine ⟨z, hzm, ?_⟩
    rw [hzeq]
    ext k
    rcases k with i | j
    · simp [hj]
    · simp [hj]
  · rintro (⟨a, b⟩ | b | a) hx <;> simp only [productPairIndices, Prod.mk.injEq] at hx
    · exact hSS (a.property.2.2.mono_left (hx.1.1 ▸ Finset.subset_union_left) |>.mono_right
        hx.2.1.ge)
    · exact hi₀ (by simpa using (Finset.ext_iff.1 hx.1.1 i₀).2 (by simp))
    · exact hj (by simpa using hx.1.2.symm.trans hx.2.2)

/-- The strict-pair count with the groups exchanged: in the setting (S) with
`r ≥ 2` (`1 ≤ p`), if `C_{S'}` for a proper nonempty `S'` is an exact zero set of the dependency
body, then `s(F - F) ≥ (U_r + 1) (U_s + 1) + 1`. The extra pair of faces is
`(A_{{i₁}, S' ∪ {j₀}}, A_{{i₂}, S'})`. -/
theorem add_one_le_faceCount_sub_self_of_zeroSet_eq_inr (hF : PolytopeSet F)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F) {p q : ℕ} (hW : finrank ℝ W = p + q)
    {ρ : Fin (p + 1) ⊕ Fin (q + 1) ≃ {G : Face F // G.rank = p + q}}
    {ω : Fin (p + 1) × Fin (q + 1) ≃ extremePoints ℝ F}
    (hρω : ∀ i j k, (ω (i, j) : W) ∉ ((ρ k : Face F) : Set W) ↔ k = Sum.inl i ∨ k = Sum.inr j)
    (hp : 1 ≤ p) {S' : Finset (Fin (q + 1))} (hS' : S'.Nonempty) (hSu' : S' ≠ Finset.univ)
    (hz : ∃ z ∈ depBody fun k ↦ facetNormal F ((ρ k : Face F) : Set W),
      {k | z k = 0} = Sum.inr '' (S' : Set (Fin (q + 1)))) :
    (3 ^ (p + 1) - 2 ^ (p + 2) + 2) * (3 ^ (q + 1) - 2 ^ (q + 2) + 2) + 1 ≤
      (faceCount (F - F) : ℤ) := by
  classical
  let e : Fin (p + 1) ⊕ Fin (q + 1) ≃ {G : Face F // G.rank = finrank ℝ W} :=
    ρ.trans (Equiv.subtypeEquivRight fun G ↦ by rw [hW])
  have hρω' : ∀ i j k, (ω (i, j) : W) ∉ ((e k : Face F) : Set W) ↔
      k = Sum.inl i ∨ k = Sum.inr j := hρω
  obtain ⟨S, hS, hz'⟩ := exists_zeroSet_eq_inl hF h0 e (ω := fun x ↦ ω x) hρω'
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, j₀ ∉ S' := by
    by_contra h
    push Not at h
    exact hSu' (Finset.eq_univ_iff_forall.2 h)
  obtain ⟨i₁, i₂, hi⟩ : ∃ i₁ i₂ : Fin (p + 1), i₁ ≠ i₂ :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
  have hSS : ¬ Disjoint S' S' := by simpa using hS'.ne_empty
  refine add_one_le_faceCount_sub_self_of_extra_pair hF h0 hW hρω hS hS' hz' hz
    (({i₁}, S' ∪ {j₀}), ({i₂}, S')) ⟨⟨by simp, ⟨j₀, by simp⟩⟩, by simp, hS'⟩
    ⟨Sum.inl i₂, by simp [hi.symm]⟩ ⟨Sum.inl i₁, by simp [hi]⟩ ?_ ?_
  · obtain ⟨z, hzm, hzeq⟩ := hz
    refine ⟨z, hzm, ?_⟩
    rw [hzeq]
    ext k
    rcases k with i | j
    · simp [hi]
    · simp [hi]
  · rintro (⟨a, b⟩ | b | a) hx <;> simp only [productPairIndices, Prod.mk.injEq] at hx
    · exact hSS (b.property.2.2.mono_left (hx.1.2 ▸ Finset.subset_union_left) |>.mono_right
        hx.2.2.ge)
    · exact hi (by simpa using hx.1.1.symm.trans hx.2.1)
    · exact hj₀ (by simpa using (Finset.ext_iff.1 hx.1.2 j₀).2 (by simp))

/-- **Endpoint zero sets at equality**: in the
setting (S) with `p, q ≥ 1`, if `s(F - F) = (U_r + 1) (U_s + 1)`, then the dependency body has a
point whose exact zero set is the whole `R`-group `Sum.inl` and a point whose exact zero set is the
whole `C`-group `Sum.inr`. -/
theorem exists_zeroSet_eq_range_of_faceCount_sub_self_eq (hF : PolytopeSet F)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F) {p q : ℕ} (hW : finrank ℝ W = p + q)
    {ρ : Fin (p + 1) ⊕ Fin (q + 1) ≃ {G : Face F // G.rank = p + q}}
    {ω : Fin (p + 1) × Fin (q + 1) ≃ extremePoints ℝ F}
    (hρω : ∀ i j k, (ω (i, j) : W) ∉ ((ρ k : Face F) : Set W) ↔ k = Sum.inl i ∨ k = Sum.inr j)
    (hp : 1 ≤ p) (hq : 1 ≤ q)
    (heq : (faceCount (F - F) : ℤ) =
      (3 ^ (p + 1) - 2 ^ (p + 2) + 2) * (3 ^ (q + 1) - 2 ^ (q + 2) + 2)) :
    (∃ z ∈ depBody fun k ↦ facetNormal F ((ρ k : Face F) : Set W),
        {k | z k = 0} = Set.range Sum.inl) ∧
      ∃ z ∈ depBody fun k ↦ facetNormal F ((ρ k : Face F) : Set W),
        {k | z k = 0} = Set.range Sum.inr := by
  classical
  let e : Fin (p + 1) ⊕ Fin (q + 1) ≃ {G : Face F // G.rank = finrank ℝ W} :=
    ρ.trans (Equiv.subtypeEquivRight fun G ↦ by rw [hW])
  have hρω' : ∀ i j k, (ω (i, j) : W) ∉ ((e k : Face F) : Set W) ↔
      k = Sum.inl i ∨ k = Sum.inr j := hρω
  obtain ⟨S, hS, hzS⟩ := exists_zeroSet_eq_inl hF h0 e (ω := fun x ↦ ω x) hρω'
  obtain ⟨S', hS', hzS'⟩ := exists_zeroSet_eq_inr hF h0 e (ω := fun x ↦ ω x) hρω'
  have hSu : S = Finset.univ := by
    by_contra hSu
    have := add_one_le_faceCount_sub_self_of_zeroSet_eq_inl hF h0 hW hρω hq hS hSu hzS
    omega
  have hSu' : S' = Finset.univ := by
    by_contra hSu'
    have := add_one_le_faceCount_sub_self_of_zeroSet_eq_inr hF h0 hW hρω hp hS' hSu' hzS'
    omega
  subst hSu hSu'
  obtain ⟨z, hzm, hzeq⟩ := hzS
  obtain ⟨z', hzm', hzeq'⟩ := hzS'
  exact ⟨⟨z, hzm, by simpa using hzeq⟩, ⟨z', hzm', by simpa using hzeq'⟩⟩

end PolytopeSet

end KalaiD5
