/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Rigidity.Complete

/-!
# Basis exchange that keeps protected bars

Let `B` be a finite framework, `S ⊆ B` a set of protected bars, and `C` a framework whose rows lie
in `Row(B)` and are linearly independent modulo `Row(S)`. Then some `B'` with
`S ∪ C ⊆ B' ⊆ B ∪ C` has the same rowspace and the same number of bars as `B`.

The proof works in the quotient `Q = (E →₀ E) ⧸ Row(S)`, with `v e` the image of the row of `e`.
Mathlib's `exists_linearIndepOn_extension`, stated for index sets, extends the independent family
`v|C` to an independent family `v|b` with `C ⊆ b ⊆ B ∪ C` whose span contains every `v e`,
`e ∈ B ∪ C`; so coinciding images cause no difficulty. The new bars `b \ C` are original and
unprotected (`v` vanishes on `S`), and `|b| ≤ |B \ S|` because the `v e`, `e ∈ B \ S`, span the
image of `Row(B)` in `Q`. The set `b \ C` is then padded with further unprotected original bars up
to `|B| - |S| - |C|` elements. This replaces a split `Π' = Π ∪ (C ∩ B)`,
`C' = C \ B` by the single extension step; `C ∩ S = ∅` holds since `v` vanishes on `S`.

Everything here is general linear algebra over an arbitrary real vector space.
-/

@[expose] public section

open Module Set Submodule

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The rowspace of `B ∪ C` is that of `B` when every row of `C` lies in `Row(B)`. -/
private theorem rowspace_union_eq_of_barRow_mem {B C : Set (Sym2 E)}
    (hCrow : ∀ c ∈ C, barRow c ∈ rowspace B) : rowspace (B ∪ C) = rowspace B := by
  refine le_antisymm (span_le.2 ?_) (rowspace_mono subset_union_left)
  rintro _ ⟨e, he | he, rfl⟩
  · exact subset_span ⟨e, he, rfl⟩
  · exact hCrow e he

/-- The image of `Row(X)` in a quotient is spanned by the images of the rows of `X`. -/
private theorem map_mkQ_rowspace (N : Submodule ℝ (E →₀ E)) (X : Set (Sym2 E)) :
    (rowspace X).map N.mkQ = span ℝ ((fun e => N.mkQ (barRow e)) '' X) := by
  rw [rowspace, ← Submodule.span_image, Set.image_image]

/-- Basis exchange that keeps protected bars. Let `B` be a finite
framework, `S ⊆ B` a set of protected bars and `C` a framework with every row in `Row(B)`, whose
rows are linearly independent modulo `Row(S)`. Then there is a framework `B'` with
`S ∪ C ⊆ B' ⊆ B ∪ C`, `Row(B') = Row(B)` and `|B'| = |B|`. The set `C` may meet `B`; it is finite
by `hind`. -/
theorem exists_protected_exchange {B S C : Set (Sym2 E)} (hB : B.Finite) (hS : S ⊆ B)
    (hCrow : ∀ c ∈ C, barRow c ∈ rowspace B)
    (hind : LinearIndependent ℝ (fun c : C => (rowspace S).mkQ (barRow (c : Sym2 E)))) :
    ∃ B' : Set (Sym2 E), S ∪ C ⊆ B' ∧ B' ⊆ B ∪ C ∧ rowspace B' = rowspace B ∧
      B'.ncard = B.ncard := by
  classical
  set N := rowspace S
  set v : Sym2 E → (E →₀ E) ⧸ N := fun e => N.mkQ (barRow e) with hv_def
  have hv0 : ∀ e ∈ S, v e = 0 := fun e he =>
    (Submodule.Quotient.mk_eq_zero N).2 (subset_span ⟨e, he, rfl⟩)
  have hindOn : LinearIndepOn ℝ v C := hind
  have hSC : Disjoint S C := Set.disjoint_left.2 fun e heS heC =>
    hindOn.zero_notMem_image ⟨e, heC, hv0 e heS⟩
  -- the images of the rows of `B ∪ C` span the same space as those of `B \ S`
  have hBS : span ℝ (v '' (B ∪ C)) = span ℝ (v '' (B \ S)) := by
    refine le_antisymm (span_le.2 ?_) (span_mono (image_mono (sdiff_subset.trans
      subset_union_left)))
    rintro _ ⟨e, he, rfl⟩
    have hrow : barRow e ∈ rowspace B := by
      rcases he with he | he
      · exact subset_span ⟨e, he, rfl⟩
      · exact hCrow e he
    have hmem : v e ∈ (rowspace B).map N.mkQ := ⟨barRow e, hrow, rfl⟩
    rw [map_mkQ_rowspace] at hmem
    refine span_le.2 ?_ hmem
    rintro _ ⟨e', he', rfl⟩
    by_cases h : e' ∈ S
    · change v e' ∈ _
      rw [hv0 e' h]
      exact zero_mem _
    · exact subset_span ⟨e', ⟨he', h⟩, rfl⟩
  have hBSfin : (B \ S).Finite := hB.sdiff
  have : Finite (v '' (B \ S)) := (hBSfin.image v).to_subtype
  have hCfin : C.Finite := by
    have := LinearIndependent.finite_of_le_span_finite (fun c : C => v c) hind (v '' (B \ S))
      (by
        rintro _ ⟨c, rfl⟩
        rw [← hBS]
        exact subset_span ⟨c, Or.inr c.property, rfl⟩)
    exact Set.toFinite C
  obtain ⟨b, hbt, hCb, hspan, hbli⟩ :=
    exists_linearIndepOn_extension hindOn (subset_union_right : C ⊆ B ∪ C)
  have hbfin : b.Finite := (hB.union hCfin).subset hbt
  -- the new bars of `b` are original and unprotected
  have hbC : b \ C ⊆ B \ (S ∪ C) := by
    rintro e ⟨heb, heC⟩
    refine ⟨(hbt heb).resolve_right heC, ?_⟩
    rintro (heS | heC')
    · exact hbli.zero_notMem_image ⟨e, heb, hv0 e heS⟩
    · exact heC heC'
  -- `|b| ≤ |B \ S|`
  have hbcard : b.ncard ≤ (B \ S).ncard := by
    have : Fintype b := hbfin.fintype
    have : Fintype (v '' (B \ S)) := (hBSfin.image v).fintype
    have h1 := finrank_span_eq_card (R := ℝ) (b := fun x : b => v x) hbli
    rw [← Set.image_eq_range] at h1
    have : FiniteDimensional ℝ (span ℝ (v '' (B \ S))) :=
      FiniteDimensional.span_of_finite ℝ (hBSfin.image v)
    have h2 : finrank ℝ (span ℝ (v '' b)) ≤ finrank ℝ (span ℝ (v '' (B \ S))) := by
      refine Submodule.finrank_mono ?_
      rw [← hBS]
      exact span_mono (image_mono hbt)
    have h3 := finrank_span_le_card (R := ℝ) (v '' (B \ S))
    rw [← Set.ncard_eq_toFinset_card'] at h3
    have h4 : (v '' (B \ S)).ncard ≤ (B \ S).ncard := Set.ncard_image_le hBSfin
    rw [Set.ncard_eq_toFinset_card' b, ← Set.toFinset_card] at *
    omega
  have hbsplit : (b \ C).ncard + C.ncard = b.ncard :=
    Set.ncard_sdiff_add_ncard_of_subset hCb hbfin
  have hBSc : (B \ S).ncard = B.ncard - S.ncard := Set.ncard_sdiff hS (hB.subset hS)
  have hSle : S.ncard ≤ B.ncard := Set.ncard_le_ncard hS hB
  -- pad `b \ C` with unprotected original bars
  have hpad : B.ncard - S.ncard - C.ncard ≤ (B \ (S ∪ C)).ncard := by
    rw [← Set.sdiff_sdiff]
    have := Set.le_ncard_sdiff C (B \ S) hCfin
    omega
  obtain ⟨D, hD1, hD2, hDcard⟩ := Set.exists_subsuperset_card_eq hbC (by omega) hpad
  have hDfin : D.Finite := hB.sdiff.subset hD2
  have hDSC : Disjoint (S ∪ C) D := Set.disjoint_left.2 fun e he heD => (hD2 heD).2 he
  refine ⟨S ∪ C ∪ D, subset_union_left, ?_, ?_, ?_⟩
  · exact union_subset (union_subset_union_left C hS) (hD2.trans
      (sdiff_subset.trans subset_union_left))
  · refine le_antisymm ?_ ?_
    · rw [← rowspace_union_eq_of_barRow_mem hCrow]
      refine rowspace_mono (union_subset (union_subset_union_left C hS) ?_)
      exact hD2.trans (sdiff_subset.trans subset_union_left)
    · have hle : (rowspace B).map N.mkQ ≤ (rowspace (C ∪ D)).map N.mkQ := by
        rw [map_mkQ_rowspace, map_mkQ_rowspace]
        refine span_le.2 fun _ hx => ?_
        have hx' := hspan (image_mono subset_union_left hx)
        refine span_mono (image_mono ?_) hx'
        intro e heb
        by_cases heC : e ∈ C
        · exact Or.inl heC
        · exact Or.inr (hD1 ⟨heb, heC⟩)
      have h := Submodule.map_le_iff_le_comap.1 hle
      rw [Submodule.comap_map_mkQ] at h
      refine h.trans (sup_le (rowspace_mono ?_) (rowspace_mono ?_))
      · exact subset_union_left.trans subset_union_left
      · exact union_subset_union_left D subset_union_right
  · rw [Set.ncard_union_eq hDSC ((hB.subset hS).union hCfin) hDfin,
      Set.ncard_union_eq hSC (hB.subset hS) hCfin, hDcard]
    omega

end KalaiD5
