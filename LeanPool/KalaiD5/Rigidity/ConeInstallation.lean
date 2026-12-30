/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Rigidity.AntipodalSectors
public import LeanPool.KalaiD5.Rigidity.AntipodalSkeleton
public import LeanPool.KalaiD5.Rigidity.CoverData
public import LeanPool.KalaiD5.Rigidity.Induced
public import LeanPool.KalaiD5.Rigidity.PolygonIsostatic
public import LeanPool.KalaiD5.Rigidity.ProtectedExchange
public import LeanPool.KalaiD5.Rigidity.Whiteley

/-!
# Installing the cone bars

Let `A` be a face of a polytope `P` centred at `0`, with `dim A = r`, `2 ≤ r ≤ d - 2`, let `R_i` be
distinct `(r+1)`-faces containing `A` (any injective family, not necessarily all of them) and
`w_i ∈ V(R_i) \ V(A)`. Then `PolytopeSet.exists_cone_installation` gives an antipodal framework
`G'` with `|G'| = |B_P|`, `Row(G') = Row(B_P)`, containing the core `H = B_A ∪ ⋃ C_i`, and with
`dim S^-(G') = dim S^-(B_P)`.

* Local exchange (`exists_cone_exchange`): in `R_i`, `Row(B_{R_i}) = Eq(V(R_i))`
  (`whiteley_rigidity`) contains the cone rows (`barRow_mem_eqLoads`), which are independent modulo
  `Row(Π_i)` (`linearIndependent_barRow_cone` with `Y = V(A)`). `exists_protected_exchange` gives
  `B'_i ⊇ Π_i ∪ C_i`; the part `X_i = B'_i ∩ Ξ_i` satisfies `Row(Π_i ∪ X_i) = Row(B_{R_i})` and
  `|X_i| = |B_{R_i} ∩ Ξ_i|`.
* Global assembly: `G' = K_0 ∪ ⋃ (X_i ∪ -X_i)`, with `K_0 = B_P \ ⋃ (Ξ_i ∪ -Ξ_i)`. The sets
  `Ξ_i ∪ -Ξ_i` are pairwise disjoint (`disjoint_crossPairs`, `CentralAt.disjoint_crossPairs_neg`),
  and `B_P ∩ Ξ_i = B_{R_i} ∩ Ξ_i` (`twoSkeleton_restrict`), which gives the bar count. The protected
  bars `Π_i` and `B_A` lie in `K_0` (`disjoint_protected_crossPairs`,
  `CentralAt.disjoint_twoSkeleton_neg_crossPairs`), which gives the rowspace, using that rowspaces
  of negation-closed frameworks are `J`-invariant (`rowspace_image_map_neg`).
* The sector count (`IsAntipodal.finrank_negStressSpace`) applied to `G'` and to `B_P`
  (`ApexChoice.IsAntipodal.isAntipodal_twoSkeleton`) gives equal negative sectors.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E}

/-- A vertex of a face `A` is a vertex of every face `R ≥ A`. -/
private theorem mem_extremePoints_of_le' {A R : Face P} (hAR : A ≤ R) {x : E}
    (hx : x ∈ Set.extremePoints ℝ (A : Set E)) : x ∈ Set.extremePoints ℝ (R : Set E) := by
  have hA : Set.extremePoints ℝ (A : Set E) = (A : Set E) ∩ Set.extremePoints ℝ P :=
    A.isFaceOf.extremePoints_eq
  have hR : Set.extremePoints ℝ (R : Set E) = (R : Set E) ∩ Set.extremePoints ℝ P :=
    R.isFaceOf.extremePoints_eq
  rw [hR]
  exact ⟨hAR hx.1, (hA ▸ hx).2⟩

omit [Module ℝ E] in
/-- Bar negation is injective. -/
private theorem map_neg_injective : Function.Injective (Sym2.map (Neg.neg : E → E)) :=
  Function.LeftInverse.injective map_neg_map_neg

/-- The rowspace of a framework closed under bar negation is `J`-invariant. -/
private theorem barRow_map_neg_mem_rowspace {S : Set (Sym2 E)}
    (hS : ∀ e ∈ S, e.map Neg.neg ∈ S) {e : Sym2 E} (he : barRow e ∈ rowspace S) :
    barRow (e.map Neg.neg) ∈ rowspace S := by
  have h : rowspace (Sym2.map Neg.neg '' S) ≤ rowspace S :=
    rowspace_mono (by rintro _ ⟨e', he', rfl⟩; exact hS e' he')
  rw [barRow_map_neg]
  exact h (by rw [rowspace_image_map_neg]; exact Submodule.mem_map_of_mem he)

/-- No cross pair of `A` in a proper face `R ≥ A` of a polytope centred at `0` is its own
negative. -/
private theorem map_neg_ne_of_mem_crossPairs (hc : CentralAt 0 P) {A R : Face P} (hAR : A ≤ R)
    (hRP : (R : Set E) ≠ P) {e : Sym2 E} (he : e ∈ crossPairs (A : Set E) R) :
    e.map Neg.neg ≠ e := by
  obtain ⟨v, hv, x, ⟨hx, -⟩, rfl⟩ := he
  intro h
  rw [Sym2.map_mk, Sym2.eq_iff] at h
  have hv' : -v ∈ (R : Set E) := by
    rcases h with ⟨h1, -⟩ | ⟨h1, -⟩
    · rw [h1]; exact hAR hv.1
    · rw [h1]; exact hx.1
  exact hRP (hc.eq_of_mem_of_neg_mem R.isFaceOf (hAR hv.1) hv')

omit [Module ℝ E] in
/-- `|S ∪ -S| = 2 |S|` for a finite bar set `S` disjoint from its negative. -/
private theorem ncard_union_image_map_neg {S : Set (Sym2 E)} (hS : S.Finite)
    (hSN : Disjoint S (Sym2.map Neg.neg '' S)) :
    (S ∪ Sym2.map Neg.neg '' S).ncard = 2 * S.ncard := by
  rw [ncard_union_eq hSN hS (hS.image _), ncard_image_of_injective _ map_neg_injective]
  ring

/-- Local exchange in a cover `R` of `A`. With
`Π = B_R \ Ξ` and `X = B' ∩ Ξ` for the framework `B'` of `exists_protected_exchange`:
`X ⊆ Ξ` contains the cone bars `C`, `Row(Π ∪ X) = Row(B_R)` and `|X| = |B_R ∩ Ξ|`. -/
private theorem exists_cone_exchange (hP : PolytopeSet P) (a : ApexChoice P) {A R : Face P}
    (hA : 3 ≤ A.rank) (hAR : A ≤ R) (hRr : R.rank = A.rank + 1) {w : E}
    (hw : w ∈ Set.extremePoints ℝ (R : Set E) \ Set.extremePoints ℝ (A : Set E)) :
    ∃ X ⊆ crossPairs (A : Set E) R, coneBars (A : Set E) w ⊆ X ∧ X.Finite ∧
      rowspace ((twoSkeleton (R : Set E) (a.restrict R) \ crossPairs (A : Set E) R) ∪ X) =
        rowspace (twoSkeleton (R : Set E) (a.restrict R)) ∧
      X.ncard = (twoSkeleton (R : Set E) (a.restrict R) ∩ crossPairs (A : Set E) R).ncard := by
  set T := twoSkeleton (R : Set E) (a.restrict R) with hT
  set Ξ := crossPairs (A : Set E) R with hΞ
  set C := coneBars (A : Set E) w with hC
  have hRpoly : PolytopeSet (R : Set E) := R.isFaceOf.polytopeSet hP
  have hRne : (R : Set E).Nonempty := ne_empty_iff_nonempty.1 fun h ↦ by
    rw [(Face.rank_eq_zero_iff R).2 h] at hRr
    omega
  have hdim : finrank ℝ (vectorSpan ℝ (R : Set E)) = A.rank := by
    have := Face.rank_eq_finrank_vectorSpan_add_one R hRne
    omega
  have hrow := whiteley_rigidity hRpoly hA hdim (a.restrict R)
  have hTfin : T.Finite := hRpoly.finite_twoSkeleton _
  have hCimg : C = (fun y ↦ s(y, w)) '' Set.extremePoints ℝ (A : Set E) := by
    ext e
    simp only [hC, coneBars, mem_ofPred_eq, mem_image]
    exact exists_congr fun v ↦ and_congr_right fun _ ↦ eq_comm
  have hCfin : C.Finite := by
    rw [hCimg]
    exact ((A.isFaceOf.polytopeSet hP).extremePoints_finite).image _
  have hCΞ : C ⊆ Ξ := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨v, hv, w, hw, rfl⟩
  -- the cone rows are independent modulo `Row(Π)`
  have hind : LinearIndependent ℝ
      (fun c : C ↦ (rowspace (T \ Ξ)).mkQ (barRow (c : Sym2 E))) := by
    have hwA : w ∉ affineSpan ℝ (Set.extremePoints ℝ (A : Set E)) := fun h ↦
      Face.notMem_affineSpan_of_mem_extremePoints hw.1 hw.2
        (affineSpan_mono ℝ (extremePoints_subset) h)
    have hli := linearIndependent_barRow_cone hwA (B := T \ Ξ) (by
      rintro e ⟨he, hne⟩ z hz hzA z' hz'
      by_contra hz'A
      obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hz
      rcases Sym2.mem_iff.1 hz' with rfl | rfl
      · exact hz'A hzA
      · exact hne ⟨z, hzA, z', ⟨mem_extremePoints_of_mem_twoSkeleton he
          (Sym2.mem_mk_right z z'), hz'A⟩, rfl⟩)
    change LinearIndepOn ℝ (fun e ↦ (rowspace (T \ Ξ)).mkQ (barRow e)) C
    rw [hCimg]
    exact LinearIndepOn.image_of_comp _ _ hli
  obtain ⟨B', hB'1, hB'2, hB'3, hB'4⟩ := exists_protected_exchange hTfin sdiff_subset
    (by
      rintro _ ⟨v, hv, rfl⟩
      rw [hrow]
      exact barRow_mem_eqLoads (mem_extremePoints_of_le' hAR hv) hw.1) hind
  have hB'eq : B' = (T \ Ξ) ∪ (B' ∩ Ξ) := by
    refine Subset.antisymm (fun e he ↦ ?_) (union_subset (subset_union_left.trans hB'1)
      inter_subset_left)
    by_cases heΞ : e ∈ Ξ
    · exact Or.inr ⟨he, heΞ⟩
    · refine Or.inl ⟨?_, heΞ⟩
      rcases hB'2 he with heT | heC
      · exact heT
      · exact absurd (hCΞ heC) heΞ
  have hB'fin : B'.Finite := (hTfin.union hCfin).subset hB'2
  refine ⟨B' ∩ Ξ, inter_subset_right, subset_inter (subset_union_right.trans hB'1) hCΞ,
    hB'fin.inter_of_left _, by rw [← hB'eq]; exact hB'3, ?_⟩
  have h1 := ncard_union_eq (disjoint_sdiff_left.mono_right inter_subset_right)
    hTfin.sdiff (hB'fin.inter_of_left Ξ)
  have h2 := ncard_union_eq (disjoint_sdiff_inter (s := T) (t := Ξ)) hTfin.sdiff
    (hTfin.inter_of_left Ξ)
  rw [← hB'eq] at h1
  rw [sdiff_union_inter] at h2
  omega

/-- **Installing the cone bars.** Let `P` be a polytope centred at `0`
of dimension `d` with an antipodal apex choice, `A` a face with `dim A = r`, `2 ≤ r ≤ d - 2`, and
`R_i` an injective family of `(r+1)`-faces containing `A` (not necessarily all of them), with
chosen vertices `w_i ∈ V(R_i) \ V(A)`. Then there is a finite antipodal framework `G'` with
`|G'| = |B_P|` and `Row(G') = Row(B_P)` containing the core `H = B_A ∪ ⋃ C_i`, and
`dim S^-(G') = dim S^-(B_P)`. -/
theorem PolytopeSet.exists_cone_installation {P : Set E} (hP : PolytopeSet P)
    (hc : CentralAt 0 P) {a : ApexChoice P} (ha : a.IsAntipodal) (A : Face P) (hA : 3 ≤ A.rank)
    (hAd : A.rank + 1 ≤ Module.finrank ℝ (vectorSpan ℝ P)) {ι : Type*} (R : ι → Face P)
    (hR : Function.Injective R) (hAR : ∀ i, A ≤ R i) (hRr : ∀ i, (R i).rank = A.rank + 1)
    (w : ι → E)
    (hw : ∀ i, w i ∈ Set.extremePoints ℝ (R i : Set E) \ Set.extremePoints ℝ (A : Set E)) :
    ∃ G' : Set (Sym2 E), G'.Finite ∧ IsAntipodal G' ∧ G'.ncard = (twoSkeleton P a).ncard ∧
      rowspace G' = rowspace (twoSkeleton P a) ∧
      (twoSkeleton (A : Set E) (a.restrict A) ∪ ⋃ i, coneBars (A : Set E) (w i)) ⊆ G' ∧
      Module.finrank ℝ (negStressSpace G') =
        Module.finrank ℝ (negStressSpace (twoSkeleton P a)) := by
  classical
  have := hP.finite_face
  have : Finite ι := Finite.of_injective R hR
  set B := twoSkeleton P a with hB
  obtain ⟨Ξ, hΞ⟩ : ∃ Ξ : ι → Set (Sym2 E), ∀ i, Ξ i = crossPairs (A : Set E) (R i) :=
    ⟨_, fun _ ↦ rfl⟩
  -- the covers and `A` are proper faces; `B_P` is antipodal
  have hPne : P.Nonempty := by
    rw [← ne_empty_iff_nonempty]
    rintro rfl
    rw [vectorSpan_empty, finrank_bot] at hAd
    omega
  have hproper : ∀ F : Face P, F.rank ≤ finrank ℝ (vectorSpan ℝ P) → (F : Set E) ≠ P := by
    intro F hF h
    have := Face.rank_eq_finrank_vectorSpan_add_one F (by rw [h]; exact hPne)
    rw [h] at this
    omega
  have hRP : ∀ i, (R i : Set E) ≠ P := fun i ↦ hproper _ (by rw [hRr]; exact hAd)
  have hAP : (A : Set E) ≠ P := hproper _ (by omega)
  have hBanti : IsAntipodal B := ha.isAntipodal_twoSkeleton hc (by omega)
  have hBfin : B.Finite := hP.finite_twoSkeleton a
  have hBNimg : Sym2.map Neg.neg '' B = B := ha.image_neg_twoSkeleton hc
  have hTB : ∀ F : Face P, twoSkeleton (F : Set E) (a.restrict F) ⊆ B := fun F e he ↦ by
    rw [twoSkeleton_restrict hP a F] at he
    exact he.1
  -- `B_P ∩ Ξ_i = B_{R_i} ∩ Ξ_i`
  have hBΞ : ∀ i, B ∩ Ξ i = twoSkeleton (R i : Set E) (a.restrict (R i)) ∩ Ξ i := by
    intro i
    rw [twoSkeleton_restrict hP a (R i), inter_assoc]
    congr 1
    ext e
    refine ⟨fun he ↦ ⟨?_, he⟩, fun he ↦ he.2⟩
    rw [hΞ] at he
    obtain ⟨v, hv, x, ⟨hx, -⟩, rfl⟩ := he
    intro z hz
    rcases Sym2.mem_iff.1 hz with rfl | rfl
    · exact hAR i hv.1
    · exact hx.1
  -- local exchange in each cover
  choose X hXΞ hCX hXfin hXrow hXcard using
    fun i ↦ exists_cone_exchange hP a hA (hAR i) (hRr i) (hw i)
  simp only [← hΞ] at hXΞ hXrow hXcard
  -- separation of the cross pairs
  have hdisjΞ : ∀ i j, i ≠ j → Disjoint (Ξ i) (Ξ j) := fun i j hij ↦ by
    rw [hΞ, hΞ]
    exact disjoint_crossPairs hP (hAR i) (hAR j) (hRr i) (hRr j) (hR.ne hij)
  have hdisjΞN : ∀ i j, Disjoint (Ξ i) (Sym2.map Neg.neg '' Ξ j) := fun i j ↦ by
    rw [hΞ, hΞ]
    exact hc.disjoint_crossPairs_neg (hAR j) (hRP j)
  have hdisjY : Pairwise (Function.onFun Disjoint fun i ↦ Ξ i ∪ Sym2.map Neg.neg '' Ξ i) :=
    fun i j hij ↦ Disjoint.union_left (Disjoint.union_right (hdisjΞ i j hij) (hdisjΞN i j))
      (Disjoint.union_right (hdisjΞN j i).symm
        ((disjoint_image_iff map_neg_injective).2 (hdisjΞ i j hij)))
  -- the remaining bars `K₀ = B_P \ ⋃ (Ξ_i ∪ -Ξ_i)` contain the protected bars and `B_A`
  set K₀ := B \ ⋃ j, (Ξ j ∪ Sym2.map Neg.neg '' Ξ j) with hK₀
  have hK₀B : K₀ ⊆ B := sdiff_subset
  have hTK : ∀ F : Face P, A ≤ F → (F : Set E) ≠ P →
      twoSkeleton (F : Set E) (a.restrict F) \ crossPairs (A : Set E) F ⊆ K₀ := by
    intro F hAF hFP e he
    refine ⟨hTB F he.1, fun h ↦ ?_⟩
    obtain ⟨j, hj | hj⟩ := mem_iUnion.1 h
    · rw [hΞ] at hj
      exact disjoint_left.1 (disjoint_protected_crossPairs a) he hj
    · rw [hΞ] at hj
      exact disjoint_left.1 (hc.disjoint_twoSkeleton_neg_crossPairs a hAF hFP) he.1 hj
  have hK₀N : ∀ e ∈ K₀, Sym2.map Neg.neg e ∈ K₀ := by
    rintro e ⟨heB, he⟩
    refine ⟨hBanti.map_neg_mem e heB, fun h ↦ he ?_⟩
    obtain ⟨j, hj | ⟨e', he', hee'⟩⟩ := mem_iUnion.1 h
    · exact mem_iUnion.2 ⟨j, Or.inr ⟨_, hj, map_neg_map_neg e⟩⟩
    · rw [map_neg_injective hee'] at he'
      exact mem_iUnion.2 ⟨j, Or.inl he'⟩
  -- the new framework `G' = K₀ ∪ ⋃ (X_i ∪ -X_i)`
  set G' := K₀ ∪ ⋃ i, (X i ∪ Sym2.map Neg.neg '' X i) with hG'
  have hXG : ∀ i, X i ⊆ G' := fun i e he ↦ Or.inr (mem_iUnion.2 ⟨i, Or.inl he⟩)
  have hPiG : ∀ i, twoSkeleton (R i : Set E) (a.restrict (R i)) \ Ξ i ⊆ G' := fun i ↦ by
    rw [hΞ]
    exact (hTK _ (hAR i) (hRP i)).trans subset_union_left
  have hUfin : (⋃ i, (X i ∪ Sym2.map Neg.neg '' X i)).Finite :=
    finite_iUnion fun i ↦ (hXfin i).union ((hXfin i).image _)
  have hG'fin : G'.Finite := (hBfin.subset hK₀B).union hUfin
  have hG'N : ∀ e ∈ G', Sym2.map Neg.neg e ∈ G' := by
    rintro e (he | he)
    · exact Or.inl (hK₀N e he)
    · obtain ⟨i, he | ⟨e', he', rfl⟩⟩ := mem_iUnion.1 he
      · exact Or.inr (mem_iUnion.2 ⟨i, Or.inr ⟨e, he, rfl⟩⟩)
      · rw [map_neg_map_neg]
        exact hXG i he'
  have hXne : ∀ i, ∀ e ∈ X i, e.map Neg.neg ≠ e := fun i e he ↦
    map_neg_ne_of_mem_crossPairs hc (hAR i) (hRP i) (by rw [← hΞ]; exact hXΞ i he)
  have hG'anti : IsAntipodal G' := by
    refine ⟨hG'N, ?_⟩
    rintro e (he | he)
    · exact hBanti.map_neg_ne e (hK₀B he)
    · obtain ⟨i, he | ⟨e', he', rfl⟩⟩ := mem_iUnion.1 he
      · exact hXne i e he
      · rw [map_neg_map_neg]
        exact (hXne i e' he').symm
  -- the bar count
  have hU : (⋃ i, (X i ∪ Sym2.map Neg.neg '' X i)).ncard = ∑ᶠ i, 2 * (X i).ncard := by
    rw [ncard_iUnion_of_finite (fun i ↦ (hXfin i).union ((hXfin i).image _))
      (fun i j hij ↦ (hdisjY hij).mono (union_subset_union (hXΞ i) (image_mono (hXΞ i)))
        (union_subset_union (hXΞ j) (image_mono (hXΞ j))))]
    exact finsum_congr fun i ↦ ncard_union_image_map_neg (hXfin i)
      ((hdisjΞN i i).mono (hXΞ i) (image_mono (hXΞ i)))
  have hBY : (B ∩ ⋃ i, (Ξ i ∪ Sym2.map Neg.neg '' Ξ i)).ncard = ∑ᶠ i, 2 * (X i).ncard := by
    rw [inter_iUnion, ncard_iUnion_of_finite (fun i ↦ hBfin.inter_of_left _)
      (fun i j hij ↦ (hdisjY hij).mono inter_subset_right inter_subset_right)]
    refine finsum_congr fun i ↦ ?_
    have h1 : B ∩ (Ξ i ∪ Sym2.map Neg.neg '' Ξ i) =
        (B ∩ Ξ i) ∪ Sym2.map Neg.neg '' (B ∩ Ξ i) := by
      rw [inter_union_distrib_left, image_inter map_neg_injective, hBNimg]
    rw [h1, ncard_union_image_map_neg (hBfin.inter_of_left _)
      ((hdisjΞN i i).mono inter_subset_right (image_mono inter_subset_right)), hXcard i, ← hBΞ i]
  have hcard : G'.ncard = B.ncard := by
    have hdisj : Disjoint K₀ (⋃ i, (X i ∪ Sym2.map Neg.neg '' X i)) :=
      disjoint_sdiff_left.mono_right
        (iUnion_mono fun i ↦ union_subset_union (hXΞ i) (image_mono (hXΞ i)))
    have h1 := ncard_union_eq hdisj (hBfin.subset hK₀B) hUfin
    have h2 := ncard_union_eq
      (disjoint_sdiff_inter (s := B) (t := ⋃ i, (Ξ i ∪ Sym2.map Neg.neg '' Ξ i)))
      hBfin.sdiff (hBfin.inter_of_left _)
    rw [sdiff_union_inter] at h2
    rw [hG', h1, h2, hU, hBY]
  -- the rowspace
  have hcross : ∀ i, ∀ e ∈ B ∩ Ξ i, barRow e ∈ rowspace G' := by
    intro i e he
    rw [hBΞ i] at he
    have h : barRow e ∈ rowspace (twoSkeleton (R i : Set E) (a.restrict (R i))) :=
      Submodule.subset_span (mem_image_of_mem _ he.1)
    rw [← hXrow i] at h
    exact rowspace_mono (union_subset (hPiG i) (hXG i)) h
  have hrow : rowspace G' = rowspace B := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨e, he | he, rfl⟩
      · exact Submodule.subset_span (mem_image_of_mem _ (hK₀B he))
      · have hX : ∀ i, ∀ e ∈ X i, barRow e ∈ rowspace B := fun i e he ↦ by
          have h : barRow e ∈ rowspace (twoSkeleton (R i : Set E) (a.restrict (R i))) := by
            rw [← hXrow i]
            exact Submodule.subset_span (mem_image_of_mem _ (Or.inr he))
          exact rowspace_mono (hTB _) h
        obtain ⟨i, he | ⟨e', he', rfl⟩⟩ := mem_iUnion.1 he
        · exact hX i e he
        · exact barRow_map_neg_mem_rowspace hBanti.map_neg_mem (hX i e' he')
    · rintro _ ⟨e, heB, rfl⟩
      by_cases h : e ∈ ⋃ j, (Ξ j ∪ Sym2.map Neg.neg '' Ξ j)
      · obtain ⟨i, hi | ⟨e', he', rfl⟩⟩ := mem_iUnion.1 h
        · exact hcross i e ⟨heB, hi⟩
        · have he'B : e' ∈ B := by
            have := hBanti.map_neg_mem _ heB
            rwa [map_neg_map_neg] at this
          exact barRow_map_neg_mem_rowspace hG'N (hcross i e' ⟨he'B, he'⟩)
      · exact Submodule.subset_span (mem_image_of_mem _ (Or.inl ⟨heB, h⟩))
  -- the core
  have hcore : twoSkeleton (A : Set E) (a.restrict A) ∪ ⋃ i, coneBars (A : Set E) (w i) ⊆ G' := by
    refine union_subset (fun e he ↦ Or.inl (hTK A le_rfl hAP ⟨he, ?_⟩))
      (iUnion_subset fun i ↦ (hCX i).trans (hXG i))
    rintro ⟨v, -, x, ⟨hx1, hx2⟩, -⟩
    exact hx2 hx1
  -- the negative sectors
  refine ⟨G', hG'fin, hG'anti, hcard, hrow, hcore, ?_⟩
  have h1 := hG'anti.finrank_negStressSpace hG'fin
  have h2 := hBanti.finrank_negStressSpace hBfin
  rw [hrow, hcard] at h1
  omega

end KalaiD5
