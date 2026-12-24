/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Extension.OddThreePartition
public import LeanPool.ErdosNesetril.Samplers.Potential
public import LeanPool.ErdosNesetril.Samplers.BinProcess
public import LeanPool.ErdosNesetril.Rounding.Iteration

/-! The missing-singleton estimate in Hall's condition in Section 7.4. -/

@[expose] public section

/- EN.Extension.FromInitial -/
section
/- EN.Extension.OddThreeUncovered -/
section


namespace EN.Extension

open EN.Stability
open scoped BigOperators

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {D : ℕ} (r : NearlySaturatedRegion G D)

theorem externalNeighbor_card_le_one (hD : 0 < D) (hmax : G.maxDegree ≤ D)
    (hm : missingPrescribed G (enlargedPart G r) = 0)
    {i : Fin 5} (hi : partDeficit (enlargedSize G r) D i ≤ 1) {v : V}
    (hv : v ∈ enlargedPart G r i) :
    (G.neighborFinset v ∩ (Finset.univ \ enlargedRegionVertices G r)).card ≤ 1 := by
  have hSub : G.neighborFinset v ∩ (Finset.univ \ enlargedRegionVertices G r) ⊆
      G.neighborFinset v \ prescribedParts (enlargedPart G r) i := by
    intro x hx
    obtain ⟨hxN, hxE⟩ := Finset.mem_inter.mp hx
    refine Finset.mem_sdiff.mpr ⟨hxN, fun h => (Finset.mem_sdiff.mp hxE).2 ?_⟩
    rcases Finset.mem_union.mp h with h | h <;> exact enlarged_mem_core G r h
  refine (Finset.card_le_card hSub).trans ?_
  exact_mod_cast (extraDegree_le_of_noMissing G r hD hmax hm hv).trans hi

variable {C : Type*} [DecidableEq C]

theorem coveredEndpoint_of_forbidden_singleton (colour : Edge G → C)
    {e : Edge G} (he : e ∈ presentPrescribedEdges G r)
    {c : C} (hc : c ∈ forbiddenPalette G (Finset.univ \ enlargedRegionVertices G r) colour {e}) :
    let R := enlargedRegionVertices G r
    let E := Finset.univ \ R
    ∃ v ∈ e.val, v ∈ neighbourCover G R E (exteriorColoursAt G E colour) c := by
  classical
  obtain ⟨i, v, hv, w, hw, heq⟩ := presentPrescribed_origin G r he
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨hfE, e', he', hC⟩ := (Finset.mem_filter.mp hf).2
  have heq' := Finset.mem_singleton.mp he'
  subst e'
  have hInside : e.val.toFinset ⊆ enlargedRegionVertices G r := heq.symm ▸
    pair_toFinset_subset (enlarged_mem_core G r hv) (enlarged_mem_core G r hw)
  exact conflict_has_covered_endpoint G _ _ Finset.disjoint_sdiff colour hInside hfE hC

theorem not_covered_of_no_external_neighbor (colour : Edge G → C) (c : C) {v : V}
    (h : G.neighborFinset v ∩ (Finset.univ \ enlargedRegionVertices G r) = ∅) :
    let R := enlargedRegionVertices G r
    let E := Finset.univ \ R
    v ∉ neighbourCover G R E (exteriorColoursAt G E colour) c := by
  dsimp only
  intro hv
  obtain ⟨x, hx, hvx⟩ := Finset.mem_biUnion.mp hv
  have hx' := (Finset.mem_filter.mp hx).1
  have ha := ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hvx).1).symm
  have hin := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ha, hx'⟩
  rw [h] at hin
  exact Finset.notMem_empty _ hin

theorem adj_of_noMissing_cycleSide
    (hm : missingPrescribed G (enlargedPart G r) = 0)
    {i j : Fin 5} (hj : j ∈ cycleSides i)
    {v w : V} (hv : v ∈ enlargedPart G r i) (hw : w ∈ enlargedPart G r j) :
    G.Adj v w := by
  simp only [cycleSides, Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have hh : ∀ i : Fin 5, (i - 1) + 1 = i := by decide
    exact (adj_of_noMissing G r hm hw ((hh i).symm ▸ hv)).symm
  · exact adj_of_noMissing G r hm hv hw

/-- Vertices that see every common forbidden colour. -/
noncomputable def allCovered (colour : Edge G → C) (W : Finset C) : Finset V := by
  classical
  let R := enlargedRegionVertices G r
  let E := Finset.univ \ R
  exact R.filter fun v => ∀ c ∈ W, v ∈ neighbourCover G R E (exteriorColoursAt G E colour) c

theorem mem_allCovered (colour : Edge G → C) (W : Finset C) {v : V} :
    v ∈ allCovered G r colour W ↔ v ∈ enlargedRegionVertices G r ∧
      ∀ c ∈ W, v ∈ neighbourCover G (enlargedRegionVertices G r)
        (Finset.univ \ enlargedRegionVertices G r)
        (exteriorColoursAt G (Finset.univ \ enlargedRegionVertices G r) colour) c := by
  classical
  simp [allCovered]

/-- Count unused prescribed pairs from each vertex outside the common cover
to a neighbouring zero-deficit part. Each such edge is missing from S. -/
theorem oddThree_uncovered_bound (hD : 10 ^ 12 ≤ D) (hmax : G.maxDegree ≤ D)
    (hm : missingPrescribed G (enlargedPart G r) = 0)
    {i j : Fin 5} (hj : j ∈ cycleSides i)
    (hZero : partDeficit (enlargedSize G r) D j = 0)
    (used : Finset (Edge G))
    (hUsed : ∀ v, (used.filter (fun e => v ∈ e.val)).card ≤ 10000)
    (S T : Finset (Edge G))
    (hT : presentPrescribedEdges G r \ used ⊆ S ∪ T)
    (colour : Edge G → C) (W : Finset C)
    (hc : ∀ e ∈ S, ∀ c ∈ W,
      c ∈ forbiddenPalette G (Finset.univ \ enlargedRegionVertices G r) colour {e}) :
    let R := enlargedRegionVertices G r
    let _E := Finset.univ \ R
    let J := allCovered G r colour W
    ((enlargedPart G r i \ J).card : ℝ) * ((49 / 100 : ℝ) * D) ≤ T.card := by
  classical
  intro R E J
  have hd : 0 < D := by omega
  have hD' : (1000000000000 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hij : i ≠ j := (by decide : ∀ i j : Fin 5, j ∈ cycleSides i → i ≠ j) i j hj
  let A := enlargedPart G r i \ J
  let B := enlargedPart G r j
  have hAdj (v : A) (w : B) : G.Adj (v : V) (w : V) :=
    adj_of_noMissing_cycleSide G r hm hj (Finset.mem_sdiff.mp v.property).1 w.property
  let f (v : A) (w : B) : Edge G := ⟨s((v : V), (w : V)), G.mem_edgeSet.mpr (hAdj v w)⟩
  have hSide {w : V} (hw : w ∈ B) : w ∈ prescribedParts (enlargedPart G r) i := by
    have hj' : j = i - 1 ∨ j = i + 1 := by simpa [cycleSides] using hj
    exact hj'.elim (fun h => Finset.mem_union_left _ (h ▸ hw))
      (fun h => Finset.mem_union_right _ (h ▸ hw))
  have hInj (v v' : A) (w w' : B) (h : f v w = f v' w') : v = v' ∧ w = w' := by
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with h | h
    · exact ⟨Subtype.ext h.1, Subtype.ext h.2⟩
    · exact (Finset.disjoint_left.mp (enlargedPart_disjoint G r hd hmax hij)
        (Finset.mem_sdiff.mp v.property).1 (h.1.symm ▸ w'.property)).elim
  let F (v : A) := (B.attach.image (f v)) \ used
  have hCard (v : A) : (49 / 100 : ℝ) * D ≤ ((F v).card : ℝ) := by
    let P := B.attach.image (f v)
    have hP : P.card = B.card := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => (hInj _ _ _ _ h).2), Finset.card_attach]
    have hHit : (P ∩ used).card ≤ 10000 := by
      refine (Finset.card_le_card (t := used.filter fun e => v.val ∈ e.val) ?_).trans (hUsed v.val)
      intro e he
      obtain ⟨hp, hu⟩ := Finset.mem_inter.mp he
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_filter.mpr ⟨hu, Sym2.mem_mk_left _ _⟩
    have hEq := Finset.card_sdiff_add_card_eq_card
      (Finset.inter_subset_left : P ∩ used ⊆ P)
    rw [Finset.sdiff_inter_self_left, hP] at hEq
    have hEq' : ((F v).card : ℝ) + ((P ∩ used).card : ℝ) = B.card := by exact_mod_cast hEq
    have hHit' : ((P ∩ used).card : ℝ) ≤ 10000 := by exact_mod_cast hHit
    have hB := enlargedPart_card_lower G r j
    change (1 / 2 - 1 / 10 ^ 8 : ℝ) * D ≤ (B.card : ℝ) at hB
    norm_num at hB ⊢
    linarith only [hB, hHit', hEq', hD']
  have hF (v : A) : F v ⊆ T := by
    intro e he
    obtain ⟨hp, hn⟩ := Finset.mem_sdiff.mp he
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hp
    have hPres := prescribed_edge_mem_present G r (hAdj v w)
      ⟨i, (Finset.mem_sdiff.mp v.property).1, hSide w.property⟩
    rcases Finset.mem_union.mp (hT (Finset.mem_sdiff.mpr ⟨hPres, hn⟩)) with hS | hT'
    · exfalso
      apply (Finset.mem_sdiff.mp v.property).2
      apply (mem_allCovered G r colour W).mpr
      refine ⟨enlarged_mem_core G r (Finset.mem_sdiff.mp v.property).1, ?_⟩
      intro c hc'
      obtain ⟨z, hz, hzJ⟩ := coveredEndpoint_of_forbidden_singleton G r colour hPres (hc _ hS c hc')
      rcases Sym2.mem_iff.mp hz with rfl | rfl
      · exact hzJ
      · exact (not_covered_of_no_external_neighbor G r colour c
          (zeroDeficit_exteriorNeighbors_empty G r hd hmax hm hZero w.property) hzJ).elim
    · exact hT'
  have hDis : ((Finset.univ : Finset A) : Set A).PairwiseDisjoint F := by
    intro v _ v' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro e he he'
    obtain ⟨w, _, hw⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp he).1
    obtain ⟨w', _, hw'⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp he').1
    exact hne (hInj v v' w w' (hw.trans hw'.symm)).1
  calc
    _ = ∑ v : A, ((49 / 100 : ℝ) * D) := by simp [A, nsmul_eq_mul]
    _ ≤ ∑ v : A, ((F v).card : ℝ) := Finset.sum_le_sum fun v _ => hCard v
    _ = (((Finset.univ : Finset A).biUnion F).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion hDis).symm
    _ ≤ T.card := Nat.cast_le.mpr (Finset.card_le_card (Finset.biUnion_subset.mpr fun v _ => hF v))

end EN.Extension
end

/- EN.Extension.OddThreeBoundary -/
section
/- Counting boundary singletons in the last case of Section 7.4. -/

namespace EN.Extension

open EN.Stability
open scoped BigOperators

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {D : ℕ} (r : NearlySaturatedRegion G D)

theorem mem_heavyExteriorVertices {x : V} :
    x ∈ heavyExteriorVertices G r ↔ x ∉ enlargedRegionVertices G r ∧ ∃ i, HeavyPart G r x i := by
  classical
  simp [heavyExteriorVertices]

theorem oddThree_boundary_origin (hD : 0 < D) (hmax : G.maxDegree ≤ D)
    (hm : missingPrescribed G (enlargedPart G r) = 0)
    (hProfile : ∀ i, partDeficit (enlargedSize G r) D i = 0 ∨ partDeficit (enlargedSize G r) D i
      = 1)
    {e : Edge G} (he : e ∈ oddBoundarySingletons G r) :
    ∃ i : Fin 5, ∃ v ∈ enlargedPart G r i, ∃ x ∈ heavyExteriorVertices G r,
      e.val = s(v, x) ∧ G.Adj v x ∧ partDeficit (enlargedSize G r) D i = 1 ∧
        (HeavyPart G r x (i - 2) ∨ HeavyPart G r x (i + 2)) := by
  obtain ⟨i, v, hv, x, hx, heq, hH⟩ := oddBoundarySingleton_origin G r he
  have hAdj : G.Adj v x := G.mem_edgeSet.mp (heq ▸ e.property)
  have hMark : partDeficit (enlargedSize G r) D i = 1 := by
    rcases hProfile i with h | h
    · have hN := neighbors_subset_prescribed_of_zeroDeficit G r hD hmax hm h hv
        ((G.mem_neighborFinset _ _).mpr hAdj)
      exact (hx ((Finset.mem_union.mp hN).elim (enlarged_mem_core G r) (enlarged_mem_core G
        r))).elim
    · exact h
  exact ⟨i, v, hv, x, (mem_heavyExteriorVertices G r).mpr ⟨hx,
    hH.elim (fun h => ⟨i - 2, h⟩) (fun h => ⟨i + 2, h⟩)⟩, heq, hAdj, hMark, hH⟩

theorem oddBoundary_empty_of_no_heavy (h : (heavyExteriorVertices G r).card = 0) :
    oddBoundarySingletons G r = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨i, _, _, x, hx, _, hH⟩ := oddBoundarySingleton_origin G r he
  have hxH := (mem_heavyExteriorVertices G r).mpr
    ⟨hx, hH.elim (fun h => ⟨i - 2, h⟩) (fun h => ⟨i + 2, h⟩)⟩
  rw [Finset.card_eq_zero.mp h] at hxH
  exact Finset.notMem_empty _ hxH

private theorem no_heavy_opposite (hD : 0 < D) (hmax : G.maxDegree ≤ D)
    {i : Fin 5} {x : V} (hx : x ∉ enlargedRegionVertices G r)
    (h : HeavyPart G r x i) : ¬(HeavyPart G r x (i - 2) ∨ HeavyPart G r x (i + 2)) := by
  rintro (hL | hR)
  · exact HeavyPart.not_heavy_two_apart G r hD hmax hx hL (by simpa using h)
  · exact HeavyPart.not_heavy_two_apart G r hD hmax hx h hR

/-- Sum the quadratic bound on the singleton boundary edges. The parameter
b is zero for the class count and the common forbidden count for Hall. -/
theorem odd_boundary_sum (hD : 0 < D) (hmax : G.maxDegree ≤ D)
    (b : ℝ) (hb : b ≤ D)
    (hHeavy : ∀ x ∉ enlargedRegionVertices G r, ∀ i, HeavyPart G r x i →
      b + (G.neighborFinset x ∩ enlargedRegionVertices G r).card ≤ D) :
    ((oddBoundarySingletons G r).card : ℝ) ≤
      (((D : ℝ) - b) / ((8 / 5 : ℝ) * D)) *
        ∑ x ∈ Finset.univ \ enlargedRegionVertices G r,
          ((G.neighborFinset x ∩ enlargedRegionVertices G r).card : ℝ) := by
  classical
  let R := enlargedRegionVertices G r
  let E := Finset.univ \ R
  let A (x : V) := G.neighborFinset x ∩ R
  let T (x : V) := (A x).filter fun v => ∃ i, v ∈ enlargedPart G r i ∧
    (HeavyPart G r x (i - 2) ∨ HeavyPart G r x (i + 2))
  let U (x : V) := (T x).image (fun v => s(v, x))
  have hC : (oddBoundarySingletons G r).image Subtype.val ⊆ E.biUnion U := by
    intro a ha
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨i, v, hv, x, hx, heq, hH⟩ := oddBoundarySingleton_origin G r he
    have ha : G.Adj v x := G.mem_edgeSet.mp (heq ▸ e.property)
    have ht : v ∈ T x := Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr
      ⟨(G.mem_neighborFinset _ _).mpr ha.symm, enlarged_mem_core G r hv⟩, i, hv, hH⟩
    exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩,
      Finset.mem_image.mpr ⟨v, ht, heq.symm⟩⟩
  have hc := (Finset.card_le_card hC).trans Finset.card_biUnion_le
  rw [Finset.card_image_of_injective _ Subtype.val_injective] at hc
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  refine (Nat.cast_le.mpr hc).trans ?_
  rw [Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  have hxR := (Finset.mem_sdiff.mp hx).2
  refine (Nat.cast_le.mpr (Finset.card_image_le : (U x).card ≤ (T x).card)).trans ?_
  by_cases ht : (T x).Nonempty
  · obtain ⟨v, hv⟩ := ht
    obtain ⟨_, i, _, hi⟩ := Finset.mem_filter.mp hv
    obtain ⟨j, hj⟩ : ∃ j, HeavyPart G r x j :=
      hi.elim (fun h => ⟨i - 2, h⟩) (fun h => ⟨i + 2, h⟩)
    let M := G.neighborFinset x ∩ enlargedPart G r j
    have hdis : Disjoint (T x) M := by
      rw [Finset.disjoint_left]
      intro u hu hm
      obtain ⟨_, l, hl, hp⟩ := Finset.mem_filter.mp hu
      have hl' := enlargedPart_index_unique G r hD hmax hl (Finset.mem_inter.mp hm).2
      subst l
      exact no_heavy_opposite G r hD hmax hxR hj hp
    have hsub : T x ∪ M ⊆ A x := Finset.union_subset (Finset.filter_subset _ _)
      (fun u hu => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hu).1,
        enlarged_mem_core G r (Finset.mem_inter.mp hu).2⟩)
    have hsum : ((T x).card : ℝ) + M.card ≤ (A x).card := by
      exact_mod_cast (Finset.card_union_of_disjoint hdis).symm.trans_le (Finset.card_le_card hsub)
    have hm : (995 / 1000 : ℝ) * (enlargedPart G r j).card ≤ M.card := hj
    have hs := enlargedPart_card_lower G r j
    norm_num at hs
    have hσ : ((T x).card : ℝ) ≤ (A x).card - (494 / 1000 : ℝ) * D := by
      linarith only [hs, hm, hsum, hd]
    refine (singleton_quadratic D (A x).card (T x).card hd (Or.inr hσ)).trans ?_
    rw [sq]
    conv_rhs => rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hbx : b + (A x).card ≤ D := hHeavy x hxR j hj
    exact mul_le_mul_of_nonneg_right (by linarith only [hbx]) (Nat.cast_nonneg _)
  · rw [Finset.not_nonempty_iff_eq_empty.mp ht, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (div_nonneg (sub_nonneg.mpr hb) (by positivity)) (Nat.cast_nonneg _)

/-- For T=3 the sum of all exterior degrees and twice the number of
interior extras is below 1.6D. -/
theorem odd_charge (hD : 0 < D) (hmax : G.maxDegree ≤ D)
    (hm : missingPrescribed G (enlargedPart G r) = 0)
    (hT : totalDeficit (enlargedSize G r) D = 3) :
    coreCharge G r ≤ (8 / 5 : ℝ) * D := by
  have hp : positiveDeficit G r = 3 := by
    unfold positiveDeficit
    simp_rw [max_eq_right (deficit_nonnegative_of_noMissing G r hD hmax hm _)]
    exact hT
  have h := core_budget G r hD hmax
  have h' := weightedDeficit_upper G r hD hmax
  rw [hp] at h'
  rw [hm, Nat.cast_zero] at h
  linarith only [h, h', Nat.cast_nonneg D (α := ℝ)]

theorem odd_leftover_bound (hD : 0 < D) (hmax : G.maxDegree ≤ D)
    (hm : missingPrescribed G (enlargedPart G r) = 0)
    (hT : totalDeficit (enlargedSize G r) D = 3)
    (hProfile : ∀ i, partDeficit (enlargedSize G r) D i = 0 ∨ partDeficit (enlargedSize G r) D i
      = 1) :
    (oddLeftover G r).card ≤ D := by
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  have hB := odd_boundary_sum G r hD hmax 0 hd.le (by
    intro x _ i _
    rw [zero_add]
    exact_mod_cast (Finset.card_le_card Finset.inter_subset_left).trans
      ((G.degree_le_maxDegree x).trans hmax))
  rw [show ((D : ℝ) - 0) / (8 / 5 * D) = 5 / 8 by field_simp; ring] at hB
  have hI : ((oddInside G r).card : ℝ) ≤ internalExtraCount G r :=
    Nat.cast_le.mpr (oddInside_le G r hD hmax hm hProfile)
  have h := odd_charge G r hD hmax hm hT
  unfold coreCharge at h
  refine (oddLeftover_le G r).trans ?_
  exact_mod_cast (show ((oddBoundarySingletons G r).card : ℝ) + (oddInside G r).card ≤ D by
    linarith only [h, hI, hB, Nat.cast_nonneg (internalExtraCount G r) (α := ℝ)])

end EN.Extension
end

/- EN.Extension.OddThreeForbidden -/
section
/- Forbidden colours and incidence counts for the final extension case. -/

namespace EN.Extension

open EN.Stability
open scoped BigOperators

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {D : ℕ} (r : NearlySaturatedRegion G D)
variable {C : Type*} [DecidableEq C]

private theorem noMissing_core_external_le_one (hD : 0 < D) (hmax : G.maxDegree ≤ D)
    (hm : missingPrescribed G (enlargedPart G r) = 0)
    (hProfile : ∀ i, partDeficit (enlargedSize G r) D i = 0 ∨ partDeficit (enlargedSize G r) D i
      = 1)
    {v : V} (hv : v ∈ enlargedRegionVertices G r) :
    (G.neighborFinset v ∩ (Finset.univ \ enlargedRegionVertices G r)).card ≤ 1 := by
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hv
  apply externalNeighbor_card_le_one G r hD hmax hm _ hi
  rcases hProfile i with h | h <;> simp [h]

private theorem coreExteriorConflict_card_le (hD : 0 < D) (hmax : G.maxDegree ≤ D)
    (hm : missingPrescribed G (enlargedPart G r) = 0)
    (hProfile : ∀ i, partDeficit (enlargedSize G r) D i = 0 ∨ partDeficit (enlargedSize G r) D i
      = 1)
    {v : V} (hv : v ∈ enlargedRegionVertices G r) :
    (insert v (G.neighborFinset v) ∩ (Finset.univ \ enlargedRegionVertices G r)).card ≤ 1 := by
  have heq : insert v (G.neighborFinset v) ∩ (Finset.univ \ enlargedRegionVertices G r) =
      G.neighborFinset v ∩ (Finset.univ \ enlargedRegionVertices G r) := by
    ext w
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨rfl | h, hr⟩
      · exact (hr hv).elim
      · exact ⟨h, hr⟩
    · tauto
  rw [heq]
  exact noMissing_core_external_le_one G r hD hmax hm hProfile hv

/-- A core-incident singleton forbids at most D²+D colours. -/
theorem oddThree_forbidden_singleton_le (hD : 0 < D) (hmax : G.maxDegree ≤ D)
    (hm : missingPrescribed G (enlargedPart G r) = 0)
    (hProfile : ∀ i, partDeficit (enlargedSize G r) D i = 0 ∨ partDeficit (enlargedSize G r) D i
      = 1)
    (colour : Edge G → C) {e : Edge G} (he : e ∈ interiorEdges G r) :
    (forbiddenPalette G (Finset.univ \ enlargedRegionVertices G r) colour {e}).card ≤ D ^ 2 + D
      := by
  classical
  let R := enlargedRegionVertices G r
  let E := Finset.univ \ R
  let W (v : V) := insert v (G.neighborFinset v) ∩ E
  obtain ⟨v, hv, hvR⟩ := (Finset.mem_filter.mp he).2
  obtain ⟨w, heq⟩ := Sym2.mem_iff_exists.mp hv
  have ha := G.mem_edgeSet.mp (heq ▸ e.property)
  have hWv : (W v).card ≤ 1 := coreExteriorConflict_card_le G r hD hmax hm hProfile hvR
  have hWw : (W w).card ≤ D := by
    by_cases hw : w ∈ R
    · exact (coreExteriorConflict_card_le G r hD hmax hm hProfile hw).trans hD
    have hvN : v ∈ insert w (G.neighborFinset w) :=
      Finset.mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr ha.symm)
    have hSub : W w ⊆ (insert w (G.neighborFinset w)).erase v := by
      intro u hu
      obtain ⟨huN, huE⟩ := Finset.mem_inter.mp hu
      exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp huE).2 (h.symm ▸ hvR), huN⟩
    have hdeg : (G.neighborFinset w).card ≤ D := (G.degree_le_maxDegree w).trans hmax
    have hEq := Finset.card_erase_add_one hvN
    rw [Finset.card_insert_of_notMem ((G.mem_neighborFinset _ _).not.mpr G.irrefl)] at hEq
    exact (Finset.card_le_card hSub).trans (by omega)
  have hFix : exteriorConflictVertices G E {e} = W v ∪ W w := by
    have hpair : s(v, w).toFinset = ({v, w} : Finset V) := by
      ext u
      simp [Sym2.mem_toFinset, Sym2.mem_iff]
    simp [exteriorConflictVertices, heq, hpair, W]
  calc
    _ ≤ (exteriorConflictVertices G E {e}).card * D :=
      forbiddenPalette_card_le_conflictVertices G E colour {e} D hmax
    _ ≤ (1 + D) * D := by
      rw [hFix]
      exact Nat.mul_le_mul_right _ ((Finset.card_union_le _ _).trans (Nat.add_le_add hWv hWw))
    _ = _ := by ring

/-- A prescribed singleton sees exterior colours through at most two
exterior neighbours, one for each endpoint. -/
theorem oddThree_prescribed_forbidden_le (hD : 0 < D) (hmax : G.maxDegree ≤ D)
    (hm : missingPrescribed G (enlargedPart G r) = 0)
    (hProfile : ∀ i, partDeficit (enlargedSize G r) D i = 0 ∨ partDeficit (enlargedSize G r) D i
      = 1)
    (colour : Edge G → C) {e : Edge G} (he : e ∈ presentPrescribedEdges G r) :
    (forbiddenPalette G (Finset.univ \ enlargedRegionVertices G r) colour {e}).card ≤ 2 * D := by
  classical
  let R := enlargedRegionVertices G r
  let E := Finset.univ \ R
  obtain ⟨i, v, hv, w, hw, heq⟩ := presentPrescribed_origin G r he
  have hInside : e.val.toFinset ⊆ R := heq.symm ▸
    pair_toFinset_subset (enlarged_mem_core G r hv) (enlarged_mem_core G r hw)
  have h := forbiddenPalette_card_le_of_inside G R E Finset.disjoint_sdiff colour {e}
    (fun f hf => (Finset.mem_singleton.mp hf).symm ▸ hInside) D hmax
  rw [Finset.sum_singleton] at h
  calc
    _ ≤ _ := h
    _ ≤ ∑ _v ∈ e.val.toFinset, D := Finset.sum_le_sum fun _ hv =>
      (Nat.mul_le_mul_right D (noMissing_core_external_le_one G r hD hmax hm hProfile
        (hInside hv))).trans_eq (Nat.one_mul _)
    _ = _ := by
      simp [Sym2.card_toFinset_of_not_isDiag _ (G.not_isDiag_of_mem_edgeSet e.property)]

theorem forbiddenPalette_pair_card_le (E : Finset V) (colour : Edge G → C) (e f : Edge G) :
    (forbiddenPalette G E colour {e, f}).card ≤
      (forbiddenPalette G E colour {e}).card + (forbiddenPalette G E colour {f}).card := by
  classical
  refine (Finset.card_le_card (t := forbiddenPalette G E colour {e} ∪ forbiddenPalette G E
    colour {f})
    ?_).trans (Finset.card_union_le _ _)
  intro c hc
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨hgE, d, hd, hC⟩ := (Finset.mem_filter.mp hg).2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨g, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hgE, _, Finset.mem_singleton_self _, hC⟩, rfl⟩)
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨g, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hgE, _, Finset.mem_singleton_self _, hC⟩, rfl⟩)

private theorem mem_cover_imp_seen_of_unique (colour : Edge G → C) {v x : V} {c : C}
    (hV : (G.neighborFinset v ∩ (Finset.univ \ enlargedRegionVertices G r)).card ≤ 1)
    (hx : x ∈ G.neighborFinset v ∩ (Finset.univ \ enlargedRegionVertices G r))
    (hc : v ∈ neighbourCover G (enlargedRegionVertices G r)
      (Finset.univ \ enlargedRegionVertices G r)
      (exteriorColoursAt G (Finset.univ \ enlargedRegionVertices G r) colour) c) :
    c ∈ exteriorColoursAt G (Finset.univ \ enlargedRegionVertices G r) colour x := by
  obtain ⟨y, hy, hv⟩ := Finset.mem_biUnion.mp hc
  obtain ⟨hyE, hySeen⟩ := Finset.mem_filter.mp hy
  have hyAdj := ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hv).1).symm
  have hY := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hyAdj, hyE⟩
  exact (Finset.card_le_one_iff.mp hV hx hY).symm ▸ hySeen

/-- If a heavy part has fewer than five uncovered vertices for each common
forbidden colour, the exterior vertex at which it is heavy sees those colours. -/
theorem oddThree_heavy_forbidden_le (hD : 10 ^ 12 ≤ D) (hmax : G.maxDegree ≤ D)
    (hm : missingPrescribed G (enlargedPart G r) = 0)
    (hProfile : ∀ i, partDeficit (enlargedSize G r) D i = 0 ∨ partDeficit (enlargedSize G r) D i
      = 1)
    (colour : Edge G → C) (B : Finset C) {i : Fin 5} {x : V}
    (hx : x ∉ enlargedRegionVertices G r) (hi : HeavyPart G r x i)
    (hCover : ∀ c ∈ B, let R := enlargedRegionVertices G r
      let E := Finset.univ \ R
      (enlargedPart G r i \ neighbourCover G R E (exteriorColoursAt G E colour) c).card < 5) :
    B.card + (G.neighborFinset x ∩ enlargedRegionVertices G r).card ≤ D := by
  let R := enlargedRegionVertices G r
  let E := Finset.univ \ R
  have hd : 0 < D := by omega
  have hD' : (1000000000000 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hSub : B ⊆ exteriorColoursAt G E colour x := by
    intro c hc
    let J := neighbourCover G R E (exteriorColoursAt G E colour) c
    let A := G.neighborFinset x ∩ enlargedPart G r i
    have hA : 5 ≤ A.card := by
      have hs := enlargedPart_card_lower G r i
      change (995 / 1000 : ℝ) * (enlargedPart G r i).card ≤ (A.card : ℝ) at hi
      norm_num at hi hs
      exact_mod_cast (show (5 : ℝ) ≤ (A.card : ℝ) by linarith only [hi, hs, hD'])
    obtain ⟨v, hv, hv'⟩ := Finset.exists_mem_notMem_of_card_lt_card ((hCover c hc).trans_le hA)
    obtain ⟨hvN, hvP⟩ := Finset.mem_inter.mp hv
    have hvJ : v ∈ J := by
      by_contra h
      exact hv' (Finset.mem_sdiff.mpr ⟨hvP, h⟩)
    have hvR := enlarged_mem_core G r hvP
    exact mem_cover_imp_seen_of_unique G r colour
      (noMissing_core_external_le_one G r hd hmax hm hProfile hvR)
      (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp
        hvN).symm,
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩) hvJ
  exact (Nat.add_le_add_right (Finset.card_le_card hSub) _).trans
    (exteriorColoursAt_budget G R colour D hmax x)

/-- A core vertex can be covered by at most D−1 exterior colours in the
unit-deficit case. -/
theorem oddThree_coveredColours_le (hD : 0 < D) (hmax : G.maxDegree ≤ D)
    (hm : missingPrescribed G (enlargedPart G r) = 0)
    (hProfile : ∀ i, partDeficit (enlargedSize G r) D i = 0 ∨ partDeficit (enlargedSize G r) D i
      = 1)
    (colour : Edge G → C) (B : Finset C) {v : V} (hv : v ∈ enlargedRegionVertices G r) :
    let R := enlargedRegionVertices G r
    let E := Finset.univ \ R
    (B.filter fun c => v ∈ neighbourCover G R E (exteriorColoursAt G E colour) c).card ≤ D - 1 := by
  let R := enlargedRegionVertices G r
  let E := Finset.univ \ R
  let J := neighbourCover G R E (exteriorColoursAt G E colour)
  let A := G.neighborFinset v ∩ E
  change (B.filter fun c => v ∈ J c).card ≤ D - 1
  by_cases hA : A.Nonempty
  · obtain ⟨x, hx⟩ := hA
    have hSub : B.filter (fun c => v ∈ J c) ⊆ exteriorColoursAt G E colour x := by
      intro c hc
      exact mem_cover_imp_seen_of_unique G r colour
        (noMissing_core_external_le_one G r hD hmax hm hProfile hv) hx (Finset.mem_filter.mp hc).2
    have hX := exteriorColoursAt_budget G R colour D hmax x
    change (exteriorColoursAt G E colour x).card + (G.neighborFinset x ∩ R).card ≤ D at hX
    have hXR : 0 < (G.neighborFinset x ∩ R).card :=
      Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp
          hx).1).symm, hv⟩⟩
    exact (Finset.card_le_card hSub).trans (by omega)
  · have hEmp := Finset.not_nonempty_iff_eq_empty.mp hA
    have h : (B.filter fun c => v ∈ J c) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro c hc
      exact not_covered_of_no_external_neighbor G r colour c hEmp (Finset.mem_filter.mp hc).2
    rw [h, Finset.card_empty]
    exact Nat.zero_le _

end EN.Extension
end

/- EN.Extension.OddThreeCoverCount -/
section
/- Double counting the incidences of common forbidden colours with a marked part. -/

namespace EN.Extension

open EN.Stability
open scoped BigOperators

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {D : ℕ} (r : NearlySaturatedRegion G D)

theorem oddThree_cover_bound_lt_five (hD : 0 < D) {m ell : ℕ}
    (h : (m : ℝ) * ((49 / 100 : ℝ) * D) ≤ ell) (hell : ell < 2 * D) :
    m < 5 := by
  have hd : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hℓ : (ell : ℝ) < (2 : ℝ) * D := by exact_mod_cast hell
  by_contra hm
  have hM : (5 : ℝ) ≤ m := by exact_mod_cast (show 5 ≤ m by omega)
  have := mul_le_mul_of_nonneg_right hM (by positivity : 0 ≤ (49 / 100 : ℝ) * D)
  linarith

variable {C : Type*} [DecidableEq C]

/-- When a forbidden colour exists, the surplus in Hall covers every
internal singleton. One uncovered endpoint per edge suffices for the count. -/
theorem inside_le_surplus (hD : 10 ^ 12 ≤ D) (hmax : G.maxDegree ≤ D)
    (hm : missingPrescribed G (enlargedPart G r) = 0)
    (hProfile : ∀ i, partDeficit (enlargedSize G r) D i = 0 ∨
      partDeficit (enlargedSize G r) D i = 1)
    (colour : Edge G → C) (W : Finset C) (hw : W.Nonempty) (ell : ℕ)
    (hCover : ∀ i, partDeficit (enlargedSize G r) D i = 1 →
      ((enlargedPart G r i \ allCovered G r colour W).card : ℝ) *
        ((49 / 100 : ℝ) * D) ≤ ell) :
    (oddInside G r).card ≤ ell := by
  classical
  have hd : 0 < D := by omega
  let I := oddInside G r
  let P (i : Fin 5) := if partDeficit (enlargedSize G r) D i = 1 then
    enlargedPart G r i \ allCovered G r colour W else ∅
  choose i v hv x hx hi he ha hn using fun e : ↥I =>
    oddInside_origin G r hd hmax hm hProfile e.property
  have hinj : Function.Injective v := by
    intro e e' h
    have heq := enlargedPart_index_unique G r hd hmax (hv e) (h.symm ▸ hv e' :
      v e ∈ enlargedPart G r (i e'))
    have hxe : x e = x e' := extraNeighbor_unique_of_deficit_one G r hd hmax hm (hi e) (hv e)
      (ha e) (h.symm ▸ ha e') (hn e) (heq.symm ▸ hn e')
    apply Subtype.ext
    apply Subtype.ext
    rw [he e, he e', h, hxe]
  have hsub : Finset.univ.image v ⊆ Finset.univ.biUnion P := by
    intro u hu
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hu
    refine Finset.mem_biUnion.mpr ⟨i e, Finset.mem_univ _, ?_⟩
    rw [show P (i e) = _ from ite_eq_left (hi e)]
    refine Finset.mem_sdiff.mpr ⟨hv e, ?_⟩
    intro hall
    obtain ⟨c, hc⟩ := hw
    exact not_covered_of_no_external_neighbor G r colour c
      (no_exterior_after_unique_extra G r hd hmax hm (hi e) (hv e) (hx e) (ha e) (hn e))
      (((mem_allCovered G r colour W).mp hall).2 c hc)
  have hcnt := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe] at hcnt
  have hP (j : Fin 5) : ((P j).card : ℝ) ≤ (ell : ℝ) / 5 := by
    unfold P
    split_ifs with hj
    · have h₁ : (5 : ℝ) ≤ 49 / 100 * (D : ℝ) := by
        linarith only [show (10 : ℝ) ^ 12 ≤ D by exact_mod_cast hD]
      exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 5)).mpr
        ((mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _)).trans (hCover j hj))
    · simp only [Finset.card_empty, CharP.cast_eq_zero]
      positivity
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hP j)
  rw [← Nat.cast_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  norm_num only [Nat.cast_ofNat] at hsum
  have hu : ((∑ i, (P i).card : ℕ) : ℝ) ≤ ell := by linarith only [hsum]
  exact hcnt.trans (Nat.cast_le.mp hu)

/-- Any one of the many remaining vertices in a marked part sees the
entire forbidden set. A heavy exterior vertex therefore loses b colours. -/
theorem boundary_and_forbidden_le (hD : 10 ^ 12 ≤ D) (hmax : G.maxDegree ≤ D)
    (hm : missingPrescribed G (enlargedPart G r) = 0)
    (hT : totalDeficit (enlargedSize G r) D = 3)
    (hProfile : ∀ i, partDeficit (enlargedSize G r) D i = 0 ∨ partDeficit (enlargedSize G r) D i
      = 1)
    (colour : Edge G → C) (W : Finset C) (k : Fin 5)
    (hk : partDeficit (enlargedSize G r) D k = 1) (ell : ℕ) (hell : ell < 2 * D)
    (hCover : ∀ i, partDeficit (enlargedSize G r) D i = 1 →
      ((enlargedPart G r i \ allCovered G r colour W).card : ℝ) *
        ((49 / 100 : ℝ) * D) ≤ ell) :
    (oddBoundarySingletons G r).card + W.card ≤ D := by
  classical
  let R := enlargedRegionVertices G r
  let E := Finset.univ \ R
  let J := neighbourCover G R E (exteriorColoursAt G E colour)
  have hd : 0 < D := by omega
  have hd' : (0 : ℝ) < D := by exact_mod_cast hd
  have hlarge : 5 ≤ (enlargedPart G r k).card := by
    have h := enlargedPart_card_lower G r k
    norm_num at h
    exact_mod_cast (show (5 : ℝ) ≤ (enlargedPart G r k).card by
      linarith only [h, show (10 : ℝ) ^ 12 ≤ D by exact_mod_cast hD])
  have hw : W.card ≤ D - 1 := by
    have hlt := oddThree_cover_bound_lt_five hd (hCover k hk) hell
    obtain ⟨v, hv, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card (hlt.trans_le hlarge)
    have hv' : v ∈ allCovered G r colour W := by
      by_contra h
      exact hn (Finset.mem_sdiff.mpr ⟨hv, h⟩)
    have hsub : W ⊆ W.filter (fun c => v ∈ J c) := fun c hc =>
      Finset.mem_filter.mpr ⟨hc, ((mem_allCovered G r colour W).mp hv').2 c hc⟩
    exact (Finset.card_le_card hsub).trans (oddThree_coveredColours_le G r hd hmax hm
      hProfile colour W (enlarged_mem_core G r hv))
  have hb : (W.card : ℝ) ≤ D := by exact_mod_cast (show W.card ≤ D by omega)
  have hHeavy (x : V) (hx : x ∉ R) (i) (hi : HeavyPart G r x i) :
      (W.card : ℝ) + (G.neighborFinset x ∩ R).card ≤ D := by
    have hδ := heavyPart_deficit_one G r hd hmax hm hProfile hx hi
    have hlt := oddThree_cover_bound_lt_five hd (hCover i hδ) hell
    have hs (c : C) (hc : c ∈ W) : (enlargedPart G r i \ J c).card < 5 := by
      refine lt_of_le_of_lt (Finset.card_le_card ?_) hlt
      exact Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (fun v hv =>
        ((mem_allCovered G r colour W).mp hv).2 c hc)
    exact_mod_cast oddThree_heavy_forbidden_le G r hD hmax hm hProfile colour W hx hi hs
  have hsum := odd_boundary_sum G r hd hmax W.card hb hHeavy
  have hch := odd_charge G r hd hmax hm hT
  unfold coreCharge at hch
  have hExt : (∑ x ∈ E, ((G.neighborFinset x ∩ R).card : ℝ)) ≤ (8 / 5 : ℝ) * D :=
    (le_add_of_nonneg_left (by positivity : (0 : ℝ) ≤ 2 * internalExtraCount G r)).trans hch
  have hdif : ((oddBoundarySingletons G r).card : ℝ) ≤ (D : ℝ) - W.card := by
    refine (hsum.trans (mul_le_mul_of_nonneg_left hExt (div_nonneg (sub_nonneg.mpr hb)
      (by positivity)))).trans_eq ?_
    exact div_mul_cancel₀ _ (by positivity)
  exact_mod_cast (le_sub_iff_add_le.mp hdif)

end EN.Extension
end

/- EN.Extension.OddThreeColouring -/
section
/- Completing the colouring for three marked parts without consecutive
zero deficits, the last case in Section 7.5. -/

namespace EN.Extension

open EN.Stability

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {D : ℕ} (r : NearlySaturatedRegion G D)

/-- Section 7.5 in the absence of consecutive zero deficits. -/
theorem oddThree_extension_from_exterior (hD : 10 ^ 12 ≤ D) (hmax : G.maxDegree ≤ D)
    (hOdd : D % 2 = 1) (hm : missingPrescribed G (enlargedPart G r) = 0)
    (hT : totalDeficit (enlargedSize G r) D = 3)
    (hn : ∀ i : Fin 5, partDeficit (enlargedSize G r) D i ≠ 0 ∨
      partDeficit (enlargedSize G r) D (i + 1) ≠ 0)
    (exterior : Edge G → Fin (paletteSize D))
    (hExterior : ∀ e f, ¬MeetsVertexSet G (enlargedRegionVertices G r : Set V) e →
      ¬MeetsVertexSet G (enlargedRegionVertices G r : Set V) f →
      Conflict G e f → exterior e ≠ exterior f) :
    ∃ colour : Edge G → Fin (paletteSize D), IsStrongEdgeColouring G colour ∧
      ∀ e, ¬MeetsVertexSet G (enlargedRegionVertices G r : Set V) e → colour e = exterior e := by
  classical
  have hd : 0 < D := by omega
  have hd' : (1000000000000 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  let P := presentPrescribedEdges G r
  let B := oddLeftover G r
  let R := enlargedRegionVertices G r
  let E := Finset.univ \ R
  let F := forbiddenPalette G E exterior
  let δ := partDeficit (enlargedSize G r) D
  obtain ⟨k, hk₀, hk₁, hk₂, hk₃, hk₄⟩ := deficit_three_marked_rotation G r hd hmax hm hT hn
  have hProfile' := (deficit_three_profile_of_no_consecutive_zeros G r hd hmax hm hT hn).1
  have hProfile (i : Fin 5) : δ i = 0 ∨ δ i = 1 := (hProfile' i).imp id And.left
  obtain ⟨f, hfInj, hf, hCapacity⟩ := oddThree_choose_reused_edges G r hD hmax hm hT hProfile
  let p := oddThreePartition G r hd hmax f hfInj hf
  let A := oddThreeRequests G r
  let used := (Finset.univ : Finset A).image f
  let unusedEdges := P \ used
  let single (e : Edge G) : Finset (Edge G) := {e}
  have hSingleInj : Function.Injective single := fun _ _ h => Finset.singleton_inj.mp h
  let regular := unusedEdges.image single
  let special := p.classes \ regular
  let U := p.classes \ special
  let pairs := (Finset.univ : Finset A).image (fun a => ({f a, a.val} : Finset (Edge G)))
  have hUsed e : e ∈ used ↔ e ∈ Set.range f := by simp [used]
  have hRegular : regular ⊆ p.classes := by
    intro κ hκ
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hκ
    obtain ⟨heP, heU⟩ := Finset.mem_sdiff.mp he
    have hEq : oddThreeBaseClass G r f e = {e} := by
      rcases oddThreeBaseClass_shape G r hfInj e with h | ⟨q, hq, _⟩
      · exact h.1
      · exact (heU ((hUsed e).mpr ⟨q, hq⟩)).elim
    change single e ∈ oddThreeClasses G r f
    rw [show single e = oddThreeBaseClass G r f e from hEq.symm]
    exact Finset.mem_image_of_mem _ (Finset.mem_union_left _ heP)
  have hU : U = regular := by
    ext κ
    simp only [U, special, Finset.mem_sdiff]
    exact ⟨fun ⟨hc, hn⟩ => not_not.mp (fun hr => hn ⟨hc, hr⟩),
      fun hr => ⟨hRegular hr, fun h => h.2 hr⟩⟩
  have hSpecial : special ⊆ pairs ∪ B.image single := by
    intro κ hκ
    obtain ⟨hc, hr⟩ := Finset.mem_sdiff.mp hκ
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hc
    rcases oddThreeBaseClass_shape G r hfInj e with ⟨heq, hUnused⟩ | ⟨q, hq, heq⟩
    · rw [heq]
      rcases Finset.mem_union.mp he with hp | hb
      · exact (hr (heq.symm ▸ Finset.mem_image_of_mem single
          (Finset.mem_sdiff.mpr ⟨hp, fun h => hUnused ((hUsed e).mp h)⟩))).elim
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem single hb)
    · rw [heq, ← hq]
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ q))
  have hSpecialCard : (special.card : ℝ) ≤ (151 / 100 : ℝ) * D := by
    have hCount := (Finset.card_le_card hSpecial).trans (Finset.card_union_le _ _)
    have hPair : pairs.card ≤ A.card := Finset.card_image_le.trans_eq (by simp)
    have hB : (B.image single).card ≤ B.card := Finset.card_image_le
    have heq : B.card + A.card = (extraEdges G r).card :=
      Finset.card_sdiff_add_card_eq_card (oddThreeRequests_subset_extra G r)
    have h' : special.card ≤ (extraEdges G r).card := by omega
    exact (Nat.cast_le.mpr h').trans (oddThree_extraEdges_card_le G r hd hmax hm hT)
  have hPreCount : (special.card : ℝ) ≤ (3 / 10 : ℝ) * u₀ D * D := by
    have hDmul := mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg D : (0 : ℝ) ≤ D)
    norm_num [u₀]
    nlinarith only [hDmul, hd', hSpecialCard]
  have hPreForbidden (κ : Finset (Edge G)) (hκ : κ ∈ special) :
      ((F κ).card : ℝ) ≤ (102 / 100 : ℝ) * (D : ℝ) ^ 2 := by
    have hBound : (F κ).card ≤ D ^ 2 + 3 * D := by
      rcases Finset.mem_union.mp (hSpecial hκ) with hp | hb
      · obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
        have ha := oddThree_prescribed_forbidden_le G r hd hmax hm hProfile exterior (hf q).1
        have hb' := oddThree_forbidden_singleton_le G r hd hmax hm hProfile exterior
          (extra_mem_interior G r (oddThreeRequests_subset_extra G r q.property))
        have hc := forbiddenPalette_pair_card_le G E exterior (f q) q.val
        change (F {f q, q.val}).card ≤ (F {f q}).card + (F {q.val}).card at hc
        change (F {f q}).card ≤ 2 * D at ha
        change (F {q.val}).card ≤ D ^ 2 + D at hb'
        omega
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hb
        have h := oddThree_forbidden_singleton_le G r hd hmax hm hProfile exterior
          (extra_mem_interior G r (Finset.mem_sdiff.mp he).1)
        exact h.trans (by omega)
    have h' : ((F κ).card : ℝ) ≤ (D : ℝ) ^ 2 + 3 * D := by exact_mod_cast hBound
    have hDmul := mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg D : (0 : ℝ) ≤ D)
    norm_num
    nlinarith only [hDmul, h', hd']
  obtain ⟨pre, hpreInj, hpre⟩ := assign_exceptional_classes hD special F hPreCount hPreForbidden
  have hP : (P.card : ℝ) ≤ (paletteSize D : ℝ) - D := by
    have h' := presentPrescribedEdges_add_missing_le G r
    rw [hm, Nat.cast_zero, add_zero,
      prescribedCount_eq_palette_sub_of_deficit_three G r hd hmax hOdd hm hT hn] at h'
    exact h'
  have hPCount : P.card + D ≤ paletteSize D := by
    exact_mod_cast (show (P.card : ℝ) + D ≤ (paletteSize D : ℝ) by linarith only [hP])
  have hPClasses : p.classes.card ≤ P.card + B.card := oddThreeClasses_card_le G r f
  have hClassCount : p.classes.card ≤ paletteSize D := by
    have hb : B.card ≤ D := odd_leftover_bound G r hd hmax hm hT hProfile
    omega
  let palette : Finset (Fin (paletteSize D)) := Finset.univ
  let unused := palette \ special.attach.image pre
  let hSpecialSub : special ⊆ p.classes := Finset.sdiff_subset
  have hHall (S : Finset U) (hS : S.Nonempty) :
      special.card + S.card + (commonForbidden unused (fun κ : U => F κ.val) S).card ≤
        palette.card := by
    let W := commonForbidden unused (fun κ : U => F κ.val) S
    have hSize : U.card + special.card = p.classes.card :=
      Finset.card_sdiff_add_card_eq_card hSpecialSub
    have hSle : S.card ≤ U.card := by simpa using Finset.card_le_univ S
    have hPal : palette.card = paletteSize D := by simp [palette]
    change special.card + S.card + W.card ≤ palette.card
    obtain ⟨κ, hκS⟩ := hS
    have hGet (κ : U) : ∃ e ∈ unusedEdges, single e = κ.val := by
      have hmem : κ.val ∈ regular := hU ▸ κ.property
      exact Finset.mem_image.mp hmem
    choose e heU heEq using hGet
    have hW : W.card ≤ 2 * D := by
      have hSub : W ⊆ F κ.val := fun c hc => (mem_commonForbidden.mp hc).2 κ hκS
      have hp := (Finset.mem_sdiff.mp (heU κ)).1
      have hBound := oddThree_prescribed_forbidden_le G r hd hmax hm hProfile exterior hp
      rw [← heEq κ] at hSub
      exact (Finset.card_le_card hSub).trans hBound
    by_cases hSmall : special.card + S.card + 2 * D ≤ paletteSize D
    · omega
    let ell := U.card - S.card
    have hEll : ell < 2 * D := by dsimp [ell]; omega
    let SS := S.image e
    let TT := unusedEdges \ SS
    have hInj : Function.Injective e := fun a b h =>
      Subtype.ext ((heEq a).symm.trans ((congrArg single h).trans (heEq b)))
    have hSS : SS ⊆ unusedEdges := by
      intro e' he'
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he'
      exact heU a
    have hTT : TT.card = ell := by
      have hUCard : U.card = unusedEdges.card := by
        rw [hU, Finset.card_image_of_injective _ hSingleInj]
      have hSSCard : SS.card = S.card := Finset.card_image_of_injective _ hInj
      have hEq := Finset.card_sdiff_add_card_eq_card hSS
      change TT.card + SS.card = unusedEdges.card at hEq
      dsimp [ell]
      omega
    have hCover (i : Fin 5) (hi : δ i = 1) :
        ((enlargedPart G r i \ allCovered G r exterior W).card : ℝ) *
          ((49 / 100 : ℝ) * D) ≤ ell := by
      obtain ⟨_, hZero⟩ := (hProfile' i).resolve_left (by simp [δ, hi])
      have hAdj : ∃ j ∈ cycleSides i, δ j = 0 := by
        exact hZero.elim (fun h => ⟨i - 1, by simp [cycleSides], h⟩)
          (fun h => ⟨i + 1, by simp [cycleSides], h⟩)
      obtain ⟨j, hj, hj₀⟩ := hAdj
      have hUsedBound (v : V) : (used.filter (fun e => v ∈ e.val)).card ≤ 10000 := by
        have hEq : used.filter (fun e => v ∈ e.val) =
            (Finset.univ.filter (fun e : A => v ∈ (f e).val)).image f := by
          ext a
          simp only [used, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨⟨q, heq⟩, ha⟩ => ⟨q, heq.symm ▸ ha, heq⟩,
            fun ⟨q, ha, heq⟩ => ⟨⟨q, heq⟩, heq ▸ ha⟩⟩
        rw [hEq]
        exact Finset.card_image_le.trans (hCapacity v)
      have hUnion : P \ used ⊆ SS ∪ TT := by
        intro a ha
        by_cases hs : a ∈ SS
        · exact Finset.mem_union_left _ hs
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ha, hs⟩)
      have hForbid (a : Edge G) (ha : a ∈ SS) (c : _) (hc : c ∈ W) : c ∈ F {a} := by
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
        rw [show ({e b} : Finset (Edge G)) = b.val from heEq b]
        exact (mem_commonForbidden.mp hc).2 b hb
      rw [← hTT]
      exact oddThree_uncovered_bound G r hD hmax hm hj hj₀ used hUsedBound SS TT hUnion
        exterior W hForbid
    by_cases hw : W.Nonempty
    · have hI := inside_le_surplus G r hD hmax hm hProfile exterior W hw ell hCover
      have hB := boundary_and_forbidden_le G r hD hmax hm hT hProfile exterior W k hk₀ ell
        hEll hCover
      have hL : B.card ≤ (oddBoundarySingletons G r).card + (oddInside G r).card :=
        oddLeftover_le G r
      dsimp [ell] at hI
      omega
    · have hWzero : W.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hw)
      omega
  obtain ⟨assign, hInj, hAvoid, _⟩ := assignClassesAfterPrecolouring hSpecialSub palette F pre
    hpreInj (fun κ => ⟨Finset.mem_univ _, hpre κ⟩) hHall
  exact colour_from_class_assignment G r p exterior hExterior assign hInj (fun κ => (hAvoid κ).2)

end EN.Extension
end

/- EN.Extension.FromInitial -/
section
/- Combining the verified cases of the extension argument. -/

namespace EN.Extension

open EN.Stability

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {D : ℕ} (r : NearlySaturatedRegion G D)

/-- Combine the exterior colouring and the extension cases, with the final
odd case supplied by the long-class construction. -/
theorem extension_from_initial_of_last_case (hD : 10 ^ 12 ≤ D) (hmax : G.maxDegree ≤ D)
    (colour : Edge (G.induce (initialExteriorSet G r)) → Fin (paletteSize D))
    (hColour : IsStrongEdgeColouring (G.induce (initialExteriorSet G r)) colour)
    (lastCase : D % 2 = 1 → missingPrescribed G (enlargedPart G r) = 0 →
      totalDeficit (enlargedSize G r) D = 3 →
      (∀ i : Fin 5, partDeficit (enlargedSize G r) D i ≠ 0 ∨
        partDeficit (enlargedSize G r) D (i + 1) ≠ 0) →
      ∀ exterior : Edge G → Fin (paletteSize D),
        (∀ e f, ¬MeetsVertexSet G (enlargedRegionVertices G r : Set V) e →
          ¬MeetsVertexSet G (enlargedRegionVertices G r : Set V) f →
          Conflict G e f → exterior e ≠ exterior f) →
        ∃ c : Edge G → Fin (paletteSize D), IsStrongEdgeColouring G c ∧
          ∀ e, ¬MeetsVertexSet G (enlargedRegionVertices G r : Set V) e → c e = exterior e) :
    ∃ c : Edge G → Fin (paletteSize D), IsStrongEdgeColouring G c ∧
      ∀ e, c ((SimpleGraph.Embedding.induce (G := G) (initialExteriorSet G r)).mapEdgeSet e) =
        colour e := by
  have hd : 0 < D := by omega
  obtain ⟨exterior, hExterior, hOld⟩ := exterior_colouring_of_initial G r hD hmax colour hColour
  have hAll : ∃ c : Edge G → Fin (paletteSize D), IsStrongEdgeColouring G c ∧
      ∀ e, ¬MeetsVertexSet G (enlargedRegionVertices G r : Set V) e → c e = exterior e := by
    rcases general_or_small_odd_deficit G r hd hmax with h | ⟨hOdd, hm, hT | hT⟩
    · exact general_extension_from_exterior G r hD hmax exterior hExterior h
    · exact oddOne_extension_from_exterior G r hD hmax hOdd hm hT exterior hExterior
    · by_cases hZero : ∃ i : Fin 5, partDeficit (enlargedSize G r) D i = 0 ∧
          partDeficit (enlargedSize G r) D (i + 1) = 0
      · obtain ⟨i, hi, hj⟩ := hZero
        exact oddThreeAdjacent_extension_from_exterior G r hD hmax hm hT i hi hj exterior hExterior
      · apply lastCase hOdd hm hT _ exterior hExterior
        intro i
        by_cases hi : partDeficit (enlargedSize G r) D i = 0
        · exact Or.inr (fun hj => hZero ⟨i, hi, hj⟩)
        · exact Or.inl hi
  obtain ⟨c, hc, hKeep⟩ := hAll
  refine ⟨c, hc, fun e => (hKeep _ ?_).trans (hOld e)⟩
  rintro ⟨v, hv, hR⟩
  have hv' : v ∈ e.val.map Subtype.val := hv
  obtain ⟨w, _, rfl⟩ := Sym2.mem_map.mp hv'
  exact initialExteriorSet_subset G r w.val w.property hR

/-- Theorem 7.1. A strong colouring of the exterior of the initial region
and its high-neighbour vertices extends to the whole graph. -/
theorem extension_from_initial (hD : 10 ^ 12 ≤ D) (hmax : G.maxDegree ≤ D)
    (colour : Edge (G.induce (initialExteriorSet G r)) → Fin (paletteSize D))
    (hColour : IsStrongEdgeColouring (G.induce (initialExteriorSet G r)) colour) :
    ∃ c : Edge G → Fin (paletteSize D), IsStrongEdgeColouring G c ∧
      ∀ e, c ((SimpleGraph.Embedding.induce (G := G) (initialExteriorSet G r)).mapEdgeSet e) =
        colour e :=
  extension_from_initial_of_last_case G r hD hmax colour hColour
    (oddThree_extension_from_exterior G r hD hmax)

end EN.Extension
end
end

/- EN.FinalRegion -/
section
/- Induced subgraphs in the final argument of Section 7.5. -/

namespace EN

open Stability Extension Finset

universe u v

variable {V : Type u} {W : Type v} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- A nearly saturated region remains one under an induced graph embedding. -/
def mapNearlySaturatedRegion {D : ℕ} (ι : H ↪g G)
    (r : NearlySaturatedRegion H D) : NearlySaturatedRegion G D where
  part i := (r.part i).map ι.toEmbedding
  disjoint := by
    intro i j hij
    apply disjoint_left.mpr
    intro v hi hj
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hi
    obtain ⟨y, hy, hxy⟩ := mem_map.mp hj
    have h : y = x := ι.injective hxy
    exact disjoint_left.mp (r.disjoint hij) hx (h ▸ hy)
  size_bound i := by simpa using r.size_bound i
  missing_bound i v hv := by
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hv
    have hs : (prescribedParts r.part i \ H.neighborFinset x).map ι.toEmbedding =
        prescribedParts (fun j => (r.part j).map ι.toEmbedding) i \ G.neighborFinset (ι x) := by
      ext y
      constructor
      · rintro hy
        obtain ⟨z, hz, rfl⟩ := mem_map.mp hy
        obtain ⟨h₁, h₂⟩ := mem_sdiff.mp hz
        refine mem_sdiff.mpr ⟨?_, fun h =>
          h₂ ((H.mem_neighborFinset x z).mpr (ι.map_adj_iff.mp ((G.mem_neighborFinset _ _).mp h)))⟩
        change ι z ∈ prescribedParts (fun j => (r.part j).map ι.toEmbedding) i
        simpa only [prescribedParts, map_union] using
          (show ι z ∈ (prescribedParts r.part i).map ι.toEmbedding from mem_map.mpr ⟨z, h₁, rfl⟩)
      · intro hy
        obtain ⟨h₁, h₂⟩ := mem_sdiff.mp hy
        have h₁' : y ∈ (prescribedParts r.part i).map ι.toEmbedding := by
          simpa only [prescribedParts, map_union] using h₁
        obtain ⟨z, hz, rfl⟩ := mem_map.mp h₁'
        exact mem_map.mpr ⟨z, mem_sdiff.mpr ⟨hz, fun h =>
          h₂ ((G.mem_neighborFinset _ _).mpr (ι.map_adj_iff.mpr ((H.mem_neighborFinset _ _).mp
            h)))⟩, rfl⟩
    change ((prescribedParts (fun j => (r.part j).map ι.toEmbedding) i \ G.neighborFinset (ι
      x)).card : ℝ)
      ≤ (D : ℝ) / 10 ^ 9
    rw [← hs, card_map]
    exact r.missing_bound i x hx

variable (G)

/-- The exterior in Theorem 7.1 is a proper induced subgraph. -/
theorem initialExterior_card_lt {D : ℕ} (hD : 0 < D) (r : NearlySaturatedRegion G D)
    [Fintype (initialExteriorSet G r)] :
    Fintype.card (initialExteriorSet G r) < Fintype.card V := by
  have ht : (0 : ℝ) < (1 / 2 - 1 / (10 : ℝ) ^ 8) * (D : ℝ) :=
    mul_pos (by norm_num) (Nat.cast_pos.mpr hD)
  have hpart : 0 < (r.part 0).card := Nat.cast_pos.mp (ht.trans_le (r.size_bound 0))
  obtain ⟨v, hv⟩ := card_pos.mp hpart
  apply Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
  intro hSurj
  obtain ⟨w, rfl⟩ := hSurj v
  exact w.property.1 (mem_biUnion.mpr ⟨0, mem_univ _, hv⟩)

end EN
end

/- EN.Samplers.WindowAverage -/
section
/- EN.Samplers.BinDrift -/
section
/- The expected loss estimate for each slot in Section 4.3. -/

namespace EN.Samplers

open Rounding Rounding.FiniteLaw Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable (D : ℕ) (params : BinParameters (Edge G)) (rank : Edge G → ℕ)

/-- The expected potential at the start of a slot, using its damped weights. -/
noncomputable def expectedBinPotential (i : ℕ) : ℝ :=
  (binLaw params (conflictGraph G) rank i).mean
    (fun I => binPotential G D I (binWeight params (conflictGraph G) rank i))

/-- The vertices eligible for the bin and contributing to its error bound. -/
noncomputable def binSupport : Finset (Edge G) :=
  open Classical in univ.filter fun v => 0 < params.weight v

omit [DecidableEq V] in
theorem weight_eq_zero_off_binSupport {v : Edge G} (hv : v ∉ binSupport G params) :
    params.weight v = 0 := by
  classical
  apply le_antisymm _ (params.weight_nonneg _)
  simpa [binSupport, not_lt] using hv

omit [DecidableEq V] in
theorem sum_over_binSupport {f : Edge G → ℝ}
    (hf : ∀ v ∉ binSupport G params, f v = 0) :
    (∑ v ∈ binSupport G params, f v) = ∑ v, f v :=
  sum_subset (subset_univ _) fun v _ hv => hf v hv

omit [DecidableEq V] in
/-- Average a weighted sum restricted to the currently available vertices. -/
theorem mean_available (q : FiniteLaw (Finset (Edge G))) (f : Edge G → ℝ) :
    q.mean (fun I => ∑ v, f v * eventIndicator (available (conflictGraph G) I v)) =
      ∑ v, f v * q.chance (fun I => available (conflictGraph G) I v) := by
  classical
  rw [mean_sum_finset]
  simp only [mean_smul, chance_eq_mean_indicator]

open Classical in
theorem sum_weighted_slot_loss (D : ℕ) (Λ : ℝ) (hLoss : WeightedLossBound G D Λ)
    (I : Finset (Edge G)) (g : Edge G → ℝ) (hg : ∀ v, 0 ≤ g v)
    (c : ℝ) (hc : 0 ≤ c) :
    (∑ v, if available (conflictGraph G) I v then
      (c * g v) * (binPotential G D I g - binPotential G D (insert v I) g) else 0) ≤
      (Λ * (D : ℝ) ^ 2) * ∑ v, (c * g v) * g v * eventIndicator (available (conflictGraph G) I v)
        := by
  classical
  have h := mul_le_mul_of_nonneg_left (binPotential_weighted_drop_le G D Λ hLoss I g hg) hc
  calc
    _ = c * ∑ v, if available (conflictGraph G) I v then
      g v * (binPotential G D I g - binPotential G D (insert v I) g) else 0 := by
        rw [mul_sum]
        exact sum_congr rfl fun v _ => by split <;> simp [mul_assoc]
    _ ≤ _ := h
    _ = _ := by
      rw [← mul_assoc, mul_comm c (Λ * (D : ℝ) ^ 2), mul_assoc]
      congr 1
      rw [mul_sum]
      exact sum_congr rfl fun v _ => by
        by_cases hv : available (conflictGraph G) I v
        · simp [hv, eventIndicator]
          ring
        · simp [hv, eventIndicator]

/-- Expected decrease in a single slot including damping and multiple flags. -/
theorem bin_potential_drift (Λ : ℝ) (hΛ : 0 ≤ Λ) (hLoss : WeightedLossBound G D Λ)
    (hD : G.maxDegree ≤ D) (hN : params.scale = (D : ℝ) ^ 2)
    (w : Edge G → ℝ) (hw : ∀ v, 0 ≤ w v) (ha : ∀ v, params.weight v ≤ w v) (i : ℕ) :
    expectedBinPotential G D params rank i - expectedBinPotential G D params rank (i + 1) ≤
      (Λ + 12 / params.cap) * params.scale *
        ((∑ v, w v * binProbability params (conflictGraph G) rank (i + 1) v) -
          ∑ v, w v * binProbability params (conflictGraph G) rank i v) +
      (Λ * params.scale * (Fintype.card (Edge G) : ℝ) * (params.step / params.scale) ^ 2 +
        ((Fintype.card (Edge G) : ℝ) + 1) * 12 *
          ((Fintype.card (Edge G) : ℝ) ^ 2 * (params.step / params.scale) ^ 2)) *
        ∑ v ∈ binSupport G params, w v := by
  classical
  let X := conflictGraph G
  let μ := binLaw params X rank i
  let ν := binLaw params X rank (i + 1)
  let q := binFlags params X rank i
  let g := binWeight params X rank i
  let g' := binWeight params X rank (i + 1)
  let Z := binSupport G params
  let W := ∑ v ∈ Z, w v
  let s := params.step / params.scale
  let n : ℝ := Fintype.card (Edge G)
  let r := binRate params μ
  let b := binAvailability params X rank i
  let dp (v : Edge G) := binProbability params X rank (i + 1) v -
    binProbability params X rank i v
  let P (I : Finset (Edge G)) := binPotential G D I g
  let P' (I : Finset (Edge G)) := binPotential G D I g'
  let e₁ := (n + 1) * (12 * W) * (n ^ 2 * s ^ 2)
  have hW : 0 ≤ W := sum_nonneg fun v _ => hw v
  have hs : 0 ≤ s := div_nonneg params.step_nonneg params.scale_pos.le
  have hg : ∀ v, 0 ≤ g v := binWeight_nonneg params X rank i
  have hgw (v : Edge G) : g v ≤ w v := (binWeight_le params X rank i v).trans (ha v)
  have hg₀ (v : Edge G) (hv : v ∉ Z) : g v = 0 := by
    exact le_antisymm ((binWeight_le params X rank i v).trans_eq
      (weight_eq_zero_off_binSupport G params hv)) (hg v)
  have hsumg : ∑ v, g v ≤ W := by
    rw [← sum_over_binSupport G params hg₀]
    exact sum_le_sum fun v _ => hgw v
  have hP (I : Finset (Edge G)) : 0 ≤ P I ∧ P I ≤ 12 * W :=
    ⟨binPotential_nonneg G D I hD g hg, (binPotential_le_sum G D I hD g hg).trans
      (mul_le_mul_of_nonneg_left hsumg (by norm_num))⟩
  have hr (v : Edge G) : r v = (params.step / (params.scale * params.upper)) * g v := by
    unfold r binRate g binWeight binProbability μ
    ring
  have hLoc (I : Finset (Edge G)) :
      q.mean (fun f => P I - P (slotUpdate X I f rank)) ≤
        (Λ * params.scale) * (∑ v, (w v * r v) * eventIndicator (available X I v)) + e₁ := by
    have hSlot := slot_drop_le X P I rank (12 * W) s hP (by positivity) hs r
      (binRate_nonneg params μ) (binRate_le_one params μ) (binRate_le_step_div_scale params μ)
    apply hSlot.trans
    apply add_le_add_left
    have hh := sum_weighted_slot_loss G D Λ hLoss I g hg
      (params.step / (params.scale * params.upper))
      (div_nonneg params.step_nonneg (mul_nonneg params.scale_pos.le params.upper_pos.le))
    rw [← hN] at hh
    simp_rw [← hr] at hh
    refine hh.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun v _ => ?_)
      (mul_nonneg hΛ params.scale_pos.le))
    have hpos (A : Prop) : 0 ≤ eventIndicator A := by unfold eventIndicator; split <;> norm_num
    rw [mul_comm (w v) (r v)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hgw v) (binRate_nonneg params μ v))
      (hpos _)
  have hFrozen : μ.mean P - ν.mean P ≤ (Λ * params.scale) * (∑ v, (w v * r v) * b v) + e₁ := by
    have hh := μ.mean_mono hLoc
    simp_rw [mean_sub, mean_const] at hh
    rw [mean_add, mean_smul, mean_const, mean_available G] at hh
    rw [show ν = (μ.pair q).map (fun x => slotUpdate X x.1 x.2 rank) from
      binLaw_succ params X rank i,
      mean_map, mean_pair_iter μ q (fun I f => P (slotUpdate X I f rank))]
    exact hh
  have hpw (v : Edge G) : 0 ≤ dp v := sub_nonneg.mpr
    (binProbability_mono params X rank v (Nat.le_succ _))
  have hDiff (v : Edge G) : r v * b v - dp v ≤ if v ∈ Z then n * s ^ 2 else 0 := by
    by_cases hv : v ∈ Z
    · simpa only [ite_eq_left hv] using bin_increment_error params X rank i v
    · have hr₀ : r v = 0 := by rw [hr, hg₀ v hv, mul_zero]
      simp [hv, hr₀, hpw v]
  have hSum : (∑ v, (w v * r v) * b v) ≤ (∑ v, w v * dp v) + n * s ^ 2 * W := by
    have he (v : Edge G) :
        (w v * r v) * b v ≤ w v * dp v + (if v ∈ Z then n * s ^ 2 * w v else 0) := by
      have h := mul_le_mul_of_nonneg_left (hDiff v) (hw v)
      by_cases hv : v ∈ Z <;> simp only [hv, ite_true, ite_false] at h ⊢ <;>
        (ring_nf at h ⊢; linarith only [h])
    have h := sum_le_sum (s := (univ : Finset (Edge G))) (fun v _ => he v)
    rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter, ← mul_sum] at h
    exact h
  have hReweight : ν.mean P - ν.mean P' ≤ (12 * (params.scale / params.cap)) * ∑ v, w v * dp v := by
    rw [← mean_sub]
    refine (ν.mean_mono (g := fun _ => (12 * (params.scale / params.cap)) *
      ∑ v, w v * dp v) fun I => ?_).trans_eq (ν.mean_const _)
    refine (binPotential_change_le G D I hD g g' fun v =>
      binWeight_mono params X rank v (Nat.le_succ _)).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [mul_sum]
    refine sum_le_sum fun v _ => ?_
    refine (dampedWeight_drop_le (params.weight_nonneg v) params.scale_pos.le params.cap_pos.le
      (binProbability_mono params X rank v (Nat.le_succ _))).trans ?_
    change (params.scale / params.cap) * params.weight v * dp v ≤
      (params.scale / params.cap) * (w v * dp v)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (ha v) (hpw v))
      (div_nonneg params.scale_pos.le params.cap_pos.le)
  have hFrozen' := hFrozen.trans (add_le_add_left
    (mul_le_mul_of_nonneg_left hSum (mul_nonneg hΛ params.scale_pos.le)) e₁)
  change μ.mean P - ν.mean P' ≤ (Λ + 12 / params.cap) * params.scale *
    ((∑ v, w v * binProbability params X rank (i + 1) v) -
      ∑ v, w v * binProbability params X rank i v) + (Λ * params.scale * n * s ^ 2 +
    (n + 1) * 12 * (n ^ 2 * s ^ 2)) * W
  rw [← sum_sub_distrib]
  simp_rw [← mul_sub]
  change μ.mean P - ν.mean P' ≤ (Λ + 12 / params.cap) * params.scale *
    (∑ v, w v * dp v) + (Λ * params.scale * n * s ^ 2 + (n + 1) * 12 * (n ^ 2 * s ^ 2)) * W
  dsimp only [e₁] at hFrozen'
  ring_nf at hFrozen' hReweight ⊢
  linarith only [hFrozen', hReweight]

end EN.Samplers
end

/- EN.Samplers.BinGain -/
section
/- The weighted gain in part (c) of the single-bin lemma in Section 4.3. -/

namespace EN.Samplers

open Rounding Rounding.FiniteLaw Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable (D : ℕ) (params : BinParameters (Edge G)) (rank : Edge G → ℕ)

theorem expectedBinPotential_zero_le (hD : G.maxDegree ≤ D) :
    2 * ∑ v, params.weight v ≤ expectedBinPotential G D params rank 0 := by
  classical
  rw [expectedBinPotential, binLaw, mean_point]
  have hh := (binPotential_bounds G D ∅ hD _ (params.weight_nonneg)).1
  rw [show binWeight params (conflictGraph G) rank 0 = params.weight from
    funext (binWeight_zero params (conflictGraph G) rank)]
  simpa [available] using hh

theorem expectedBinPotential_le (hD : G.maxDegree ≤ D) (i : ℕ) :
    expectedBinPotential G D params rank i ≤
      12 * ∑ v ∈ binSupport G params, params.weight v * binAvailability params (conflictGraph G)
        rank i v := by
  classical
  let X := conflictGraph G
  let μ := binLaw params X rank i
  let g := binWeight params X rank i
  have h (I : Finset (Edge G)) : binPotential G D I g ≤ 12 *
      ∑ v, params.weight v * eventIndicator (available X I v) := by
    refine (binPotential_bounds G D I hD g (binWeight_nonneg params X rank i)).2.trans ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine sum_le_sum fun v _ => ?_
    change (if available X I v then g v else 0) ≤
      params.weight v * eventIndicator (available X I v)
    by_cases hv : available X I v
    · simpa [hv, eventIndicator] using binWeight_le params X rank i v
    · simp [hv, eventIndicator]
  have hh := μ.mean_mono h
  rw [mean_smul, mean_available G, ← sum_over_binSupport G params
    (fun v hv => by rw [weight_eq_zero_off_binSupport G params hv, zero_mul])] at hh
  exact hh

/-- Weighted acceptance in one bin after m slots, with the complete
finite-step error from Section 4.3. -/
theorem bin_gain (Λ : ℝ) (hΛ : 0 ≤ Λ) (hLoss : WeightedLossBound G D Λ)
    (hD : G.maxDegree ≤ D) (hN : params.scale = (D : ℝ) ^ 2)
    (w : Edge G → ℝ) (hw : ∀ v, 0 ≤ w v) (ha : ∀ v, params.weight v ≤ w v)
    (R T ε₀ : ℝ) (hT : 0 < T) (m : ℕ) (hm : (m : ℝ) * params.step = T)
    (hUpper : ∀ v ∈ binSupport G params, params.upper ≤ R * w v)
    (hError : (m : ℝ) * (Λ * params.scale * (Fintype.card (Edge G) : ℝ) *
        (params.step / params.scale) ^ 2 + ((Fintype.card (Edge G) : ℝ) + 1) * 12 *
          ((Fintype.card (Edge G) : ℝ) ^ 2 * (params.step / params.scale) ^ 2)) ≤ ε₀) :
    2 * (∑ v, params.weight v) - (12 * params.cap * R / T + ε₀) *
      (∑ v ∈ binSupport G params, w v) ≤
      (Λ + 36 / params.cap) * params.scale *
      ∑ v, w v * binProbability params (conflictGraph G) rank m v := by
  let X := conflictGraph G
  let Z := binSupport G params
  let W := ∑ v ∈ Z, w v
  let E := Λ * params.scale * (Fintype.card (Edge G) : ℝ) * (params.step / params.scale) ^ 2 +
    ((Fintype.card (Edge G) : ℝ) + 1) * 12 * ((Fintype.card (Edge G) : ℝ) ^ 2 * (params.step /
      params.scale) ^ 2)
  have hGain := bin_gain_of_slot_bounds Z w params.weight (binProbability params X rank)
    (binAvailability params X rank) (expectedBinPotential G D params rank)
    m params.scale params.cap 12 Λ R params.upper T (E * W)
    params.scale_pos params.cap_pos (by norm_num) params.upper_pos hT
    (fun v hv => ⟨params.weight_nonneg v, ha v, hUpper v hv⟩)
    hw (binProbability_zero params X rank) (fun v => chance_nonneg _ _)
    (fun v => chance_le_one _ _)
    (expectedBinPotential_zero_le G D params rank hD)
    (expectedBinPotential_le G D params rank hD m)
    (fun v _ hp => by simpa only [hm] using bin_terminal_trial params X rank m v hp.le)
    (fun i _ => bin_potential_drift G D params rank Λ hΛ hLoss hD hN w hw ha i)
  have hW : 0 ≤ W := sum_nonneg fun v _ => hw v
  have hLe := mul_le_mul_of_nonneg_right hError hW
  change (m : ℝ) * E * W ≤ ε₀ * W at hLe
  refine le_trans ?_ (by simpa only [show (3 : ℝ) * 12 = 36 by norm_num] using hGain)
  change 2 * (∑ v, params.weight v) - (12 * params.cap * R / T + ε₀) * W ≤
    2 * (∑ v, params.weight v) - (12 * params.cap * R / T * W + (m : ℝ) * (E * W))
  linarith only [hLe, show (m : ℝ) * (E * W) = (m : ℝ) * E * W by ring,
    show (12 * params.cap * R / T + ε₀) * W =
      12 * params.cap * R / T * W + ε₀ * W by ring]

end EN.Samplers
end

/- EN.Samplers.ShiftBins -/
section
/- Combining the independently sampled clocks of bins within one shift. -/

namespace EN.Rounding.FiniteLaw

variable {A B : Type*} [Fintype A] [Fintype B]

theorem map_const_point (p : FiniteLaw A) (b : B) :
    p.map (fun _ => b) = point b := by
  apply ext_of_mean
  intro f
  rw [mean_map, mean_point, mean_const]

end EN.Rounding.FiniteLaw

namespace EN.Samplers

open Rounding Rounding.FiniteLaw Finset

variable {V Z : Type*} [Fintype V] [DecidableEq V] [LinearOrder Z]
variable (X : SimpleGraph V) [DecidableRel X.Adj]

omit [DecidableRel X.Adj] in
theorem vertexClockLaw_of_weight_zero (p : BinParameters V) (rank : V → ℕ) (m : ℕ) (v : V)
    (hv : p.weight v = 0) : vertexClockLaw X p rank m v = point none := by
  classical
  let μ := vertexClockLaw X p rank m v
  have hSome (i : Fin m) : μ.mass (some i) = 0 := by
    refine le_antisymm ?_ (μ.nonneg _)
    unfold μ
    rw [mass_eq_chance, vertexClockLaw, chance_map]
    refine ((vertexFlagLaw X p rank m v).chance_mono
      (fun _ h => (clock_eq_some_iff _ _).mp h |>.1)).trans_eq ?_
    rw [vertexFlag_chance]
    simp [binRate, dampedWeight, hv]
  have hNone : μ.mass none = 1 := by
    have h := μ.total
    simpa [Fintype.sum_option, hSome] using h
  apply ext_of_mean
  intro f
  change μ.mean f = (point none).mean f
  rw [mean_point]
  simp [mean, Fintype.sum_option, hSome, hNone]

/-- A vertex uses the clock from its unique bin, or stays inactive when it
belongs to none. -/
noncomputable def selectedClockLaw (p : Z → BinParameters V) (bin : V → WithBot Z)
    (rank : V → ℕ) (m : ℕ) (v : V) : FiniteLaw (Option (Fin m)) :=
  if h : bin v ≠ ⊥ then vertexClockLaw X (p ((bin v).unbot h)) rank m v else point none

omit [DecidableRel X.Adj] in
theorem selectedClockLaw_coe (p : Z → BinParameters V) (bin : V → WithBot Z)
    (rank : V → ℕ) (m : ℕ) {v : V} {z : Z} (h : bin v = z) :
    selectedClockLaw X p bin rank m v = vertexClockLaw X (p z) rank m v := by
  classical
  unfold selectedClockLaw
  simp [h]

omit [DecidableRel X.Adj] in
theorem selectedClockLaw_bot (p : Z → BinParameters V) (bin : V → WithBot Z)
    (rank : V → ℕ) (m : ℕ) {v : V} (h : bin v = ⊥) :
    selectedClockLaw X p bin rank m v = point none := by
  classical
  simp [selectedClockLaw, h]

omit [DecidableRel X.Adj] in
theorem selectedClock_acceptance {n m : ℕ} (p : Z → BinParameters V) (bin : V → WithBot Z)
    (r : V → Fin n) (hr : Function.Injective r) (v : V) (z : Z)
    (hv : bin v = z) (hZero : ∀ u, bin u ≠ z → (p z).weight u = 0) :
    (independent (selectedClockLaw X p bin (fun u => (r u).val) m)).chance
      (fun a => shiftAccepted X bin r a v) =
      binProbability (p z) X (fun u => (r u).val) m v := by
  classical
  let rank (u : V) := (r u).val
  let q := selectedClockLaw X p bin rank m
  let clip (u : V) (a : Option (Fin m)) := if bin u = z then a else none
  let A (a : V → Option (Fin m)) :=
    accepted X (fun u => (a u).isSome = true) (clockKey r a) v
  have hSame (a : V → Option (Fin m)) : shiftAccepted X bin r a v ↔ A (fun u => clip u (a u)) := by
    unfold shiftAccepted A
    have hp :
        (fun u => (a u).isSome = true ∧ bin u ≠ ⊥ ∧ bin u = bin v) =
          (fun u => (clip u (a u)).isSome = true) := by
      funext u
      by_cases hu : bin u = z <;> simp [clip, hu, hv]
    rw [hp]
    apply accepted_congr_eligible X _ v
    intro u hu
    have hu' : bin u = z := by
      by_contra hn
      simp [clip, hn] at hu
    simp [clockKey, timeKey, clip, hu']
  change (independent q).chance _ = _
  rw [FiniteLaw.chance_congr (independent q) hSame,
    ← chance_map (independent q) (fun a u => clip u (a u)) A, independent_map]
  have hLaw (u : V) : (q u).map (clip u) = vertexClockLaw X (p z) rank m u := by
    by_cases hu : bin u = z
    · rw [show q u = vertexClockLaw X (p z) rank m u from selectedClockLaw_coe X p bin rank m hu]
      apply ext_of_mean
      intro f
      rw [mean_map]
      simp [clip, hu]
    · rw [vertexClockLaw_of_weight_zero X (p z) rank m u (hZero u hu)]
      simpa [clip, hu] using map_const_point (q u) (none : Option (Fin m))
  simp_rw [hLaw]
  exact clock_acceptance_probability X (p z) r hr m v

omit [DecidableEq V] [DecidableRel X.Adj] [Fintype V] [LinearOrder Z] in
theorem shiftAccepted_bot {n m : ℕ} (bin : V → WithBot Z) (r : V → Fin n)
    (a : V → Option (Fin m)) (v : V) (h : bin v = ⊥) : ¬shiftAccepted X bin r a v :=
  fun hA => ((accepted_iff X _ _ v).mp hA).1.2.1 h

omit [DecidableRel X.Adj] in
theorem binProbability_of_weight_zero {m n : ℕ} (p : BinParameters V)
    (r : V → Fin n) (hr : Function.Injective r) (v : V) (hv : p.weight v = 0) :
    binProbability p X (fun u => (r u).val) m v = 0 := by
  classical
  let q := vertexClockLaw X p (fun u => (r u).val) m
  rw [← clock_acceptance_probability X p r hr m v]
  refine le_antisymm ((FiniteLaw.chance_mono _ (B := fun a => (a v).isSome = true)
    (fun _ h => ((accepted_iff X _ _ v).mp h).1)).trans_eq ?_) (chance_nonneg _ _)
  rw [chance_eq_mean_indicator,
    coordinate_mean q v (fun a : Option (Fin m) => eventIndicator (a.isSome = true)),
    show q v = point none from vertexClockLaw_of_weight_zero X p _ _ _ hv, mean_point]
  simp [eventIndicator]

omit [DecidableRel X.Adj] in
/-- A shift's accepted weight is the sum of its bin acceptance weights. -/
theorem shiftAccepted_sum_bins [Fintype Z] {m n : ℕ} (p : Z → BinParameters V)
    (bin : V → WithBot Z) (r : V → Fin n) (hr : Function.Injective r)
    (hZero : ∀ (z : Z) (u : V), bin u ≠ ↑z → (p z).weight u = 0) (w : V → ℝ) :
    (∑ v, w v * (independent (selectedClockLaw X p bin (fun u => (r u).val) m)).chance
      (fun a => shiftAccepted X bin r a v)) =
      ∑ z, ∑ v, w v * binProbability (p z) X (fun u => (r u).val) m v := by
  classical
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [← mul_sum]
  congr 1
  by_cases hv : bin v = ⊥
  · have hA (a : V → Option (Fin m)) : shiftAccepted X bin r a v ↔ False :=
      iff_false_intro (shiftAccepted_bot X bin r a v hv)
    rw [FiniteLaw.chance_congr _ hA]
    simp only [chance_eq_mean_indicator, eventIndicator, ite_false, mean_const]
    symm
    exact sum_eq_zero fun z _ => binProbability_of_weight_zero X (p z) r hr v
      (hZero z v (fun he => WithBot.coe_ne_bot (he.symm.trans hv)))
  · let z := (bin v).unbot hv
    have hz : bin v = (z : WithBot Z) := (WithBot.coe_unbot _ _).symm
    rw [selectedClock_acceptance X p bin r hr v z hz (hZero z), sum_eq_single z]
    · intro z' _ hne
      exact binProbability_of_weight_zero X (p z') r hr v
        (hZero z' v fun h => hne (WithBot.coe_injective (h.symm.trans hz)))
    · simp

end EN.Samplers
end

/- EN.Samplers.ShiftContinuity -/
section
/- Representing the output event by all bin clocks, so it stays fixed when
the weights change which bin a vertex belongs to. -/

namespace EN.Samplers

open Rounding Rounding.FiniteLaw Finset

variable {V Z : Type*} [Fintype V] [DecidableEq V] [LinearOrder Z] [Fintype Z]
variable (X : SimpleGraph V) [DecidableRel X.Adj]
variable {n m : ℕ}

omit [DecidableEq V] [DecidableRel X.Adj] [Fintype V] in
theorem descending_congr_eligible {P : V → Prop} {key key' : V → ℕ}
    (hkey : ∀ u, P u → key u = key' u) (v : V) (L : ℕ) :
    descending X P key v L ↔ descending X P key' v L := by
  classical
  induction L generalizing v with
  | zero => exact Iff.rfl
  | succ L ih =>
    rw [descending, descending]
    apply and_congr_right
    intro hv
    apply exists_congr
    intro u
    apply and_congr_right
    intro _
    have hs (k : V → ℕ) (h : descending X P k u L) : P u := by
      cases L with
      | zero => exact h
      | succ L => exact h.1
    constructor
    · rintro ⟨hk, hp⟩
      rw [← hkey u (hs key hp), ← hkey v hv]
      exact ⟨hk, (ih u).mp hp⟩
    · rintro ⟨hk, hp⟩
      rw [hkey u (hs key' hp), hkey v hv]
      exact ⟨hk, (ih u).mpr hp⟩

/-- Project the array of all bin clocks onto the selected clock at each vertex. -/
def selectClocks (bin : V → WithBot Z) (a : Z → V → Option (Fin m)) (u : V) : Option (Fin m) :=
  if h : bin u ≠ ⊥ then a ((bin u).unbot h) u else none

omit [DecidableEq V] [Fintype V] [Fintype Z] in
theorem selectClocks_coe (bin : V → WithBot Z) (a : Z → V → Option (Fin m))
    {u : V} {z : Z} (h : bin u = z) : selectClocks bin a u = a z u := by
  classical
  simp [selectClocks, h]

/-- The event determining a vertex's output, expressed in terms of the
whole clock array. It does not refer to bin assignment. -/
def familyOutput (r : V → Fin n) (L : ℕ) (v : V) (a : Z → V → Option (Fin m)) : Prop :=
  let G (z : Z) (u : V) := good X (fun w => (a z w).isSome = true) (clockKey r (a z)) u L
  ∃ z, G z v ∧ ∀ z' > z, ∀ u, X.Adj v u → ¬G z' u

omit [DecidableEq V] [DecidableRel X.Adj] [Fintype V] [Fintype Z] in
theorem shiftGood_selectClocks [Finite V] [Finite Z] (r : V → Fin n) (L : ℕ) (bin : V → WithBot Z)
    (a : Z → V → Option (Fin m)) (hS : ∀ (z : Z) u, bin u ≠ z → a z u = none)
    (z : Z) (v : V) (hv : bin v = z) :
    shiftGood X bin r (selectClocks bin a) L v ↔
      good X (fun u => (a z u).isSome = true) (clockKey r (a z)) v L := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite Z
  unfold shiftGood
  have he : (fun u => (selectClocks bin a u).isSome = true ∧ bin u ≠ ⊥ ∧ bin u = bin v) =
      (fun u => (a z u).isSome = true) := by
    funext u
    by_cases hu : bin u = z
    · simp [hu, hv, selectClocks_coe bin a hu]
    · simp [hv, hu, hS z u hu]
  rw [he]
  have hkey (u : V) (hu : (a z u).isSome = true) :
      clockKey r (selectClocks bin a) u = clockKey r (a z) u := by
    have hb : bin u = z := by
      by_contra hn
      simp [hS z u hn] at hu
    simp [clockKey, timeKey, selectClocks_coe bin a hb]
  exact and_congr (accepted_congr_eligible X hkey v)
    (not_congr (descending_congr_eligible X hkey v L))

omit [Fintype Z] in
theorem shift_output_selectClocks [Inhabited (Fin m)] [Finite Z] (hdefault : (default : Fin
  m).val = 0)
    (r : V → Fin n) (hr : Function.Injective r) (L : ℕ) (bin : V → WithBot Z)
    (q : V → FiniteLaw (Option (Fin m))) (v : V) (a : Z → V → Option (Fin m))
    (hS : ∀ (z : Z) u, bin u ≠ z → a z u = none) :
    v ∈ (shiftClockRule X L bin r hr q).output univ (selectClocks bin a) ↔
      familyOutput X r L v a := by
  let _ := Fintype.ofFinite Z
  rw [shiftClockRule_output_iff X hdefault]
  let G (z : Z) (u : V) := good X (fun w => (a z w).isSome = true) (clockKey r (a z)) u L
  have hBelongs (z : Z) (u : V) (h : G z u) : bin u = z := by
    by_contra hn
    have he := (accepted_iff X _ _ u).mp h.1 |>.1
    simp [hS z u hn] at he
  constructor
  · rintro ⟨hv, h⟩
    have hb : bin v ≠ ⊥ := ((accepted_iff X _ _ v).mp hv.1).1.2.1
    let z := (bin v).unbot hb
    have hz : bin v = (z : WithBot Z) := (WithBot.coe_unbot _ _).symm
    refine ⟨z, (shiftGood_selectClocks X r L bin a hS z v hz).mp hv, ?_⟩
    intro z' hlt u hadj hu
    have hu' := hBelongs z' u hu
    exact h u hadj (by simpa only [hz, hu', WithBot.coe_lt_coe] using hlt)
      ((shiftGood_selectClocks X r L bin a hS z' u hu').mpr hu)
  · rintro ⟨z, hv, h⟩
    have hz := hBelongs z v hv
    refine ⟨(shiftGood_selectClocks X r L bin a hS z v hz).mpr hv, ?_⟩
    intro u hadj hlt hu
    have hb : bin u ≠ ⊥ := ((accepted_iff X _ _ u).mp hu.1).1.2.1
    let z' := (bin u).unbot hb
    have hu' : bin u = (z' : WithBot Z) := (WithBot.coe_unbot _ _).symm
    exact h z' (by simpa only [hz, hu', WithBot.coe_lt_coe] using hlt) u hadj
      ((shiftGood_selectClocks X r L bin a hS z' u hu').mp hu)

theorem shift_output_chance_eq_family [Inhabited (Fin m)] (hdefault : (default : Fin m).val = 0)
    (r : V → Fin n) (hr : Function.Injective r) (L : ℕ) (bin : V → WithBot Z)
    (p : Z → BinParameters V) (hZero : ∀ (z : Z) (v : V), bin v ≠ ↑z → (p z).weight v = 0)
    (v : V) :
    (shiftClockRule X L bin r hr (selectedClockLaw X p bin (fun u => (r u).val)
      m)).outputProbability univ v =
      (independent fun z : Z => independent (vertexClockLaw X (p z) (fun u => (r u).val) m)).chance
        (familyOutput X r L v) := by
  classical
  let q (z : Z) := vertexClockLaw X (p z) (fun u => (r u).val) m
  let σ := independent fun z : Z => independent (q z)
  let τ := independent fun u : V => independent fun z : Z => q z u
  let q' := selectedClockLaw X p bin (fun u => (r u).val) m
  let R := shiftClockRule X L bin r hr q'
  let A (a : V → Option (Fin m)) := v ∈ R.output univ a
  let g (u : V) (a : Z → Option (Fin m)) : Option (Fin m) :=
    if h : bin u ≠ ⊥ then a ((bin u).unbot h) else none
  have hQ (u : V) : (independent fun z => q z u).map (g u) = q' u := by
    by_cases hu : bin u = ⊥
    · rw [show q' u = point none from selectedClockLaw_bot X p bin _ _ hu]
      simpa [g, hu] using map_const_point (independent fun z => q z u) (none : Option (Fin m))
    · let z := (bin u).unbot hu
      have hz : bin u = (z : WithBot Z) := (WithBot.coe_unbot _ _).symm
      rw [show q' u = q z u from selectedClockLaw_coe X p bin _ _ hz]
      apply ext_of_mean
      intro f
      rw [mean_map]
      simpa only [g, dite_eq_left hu] using coordinate_mean (fun z => q z u) z f
  have hProj : τ.map (fun a u => g u (a u)) = independent q' := by
    unfold τ
    rw [independent_map]
    simp_rw [hQ]
  change R.outputProbability univ v = σ.chance (familyOutput X r L v)
  unfold LocalRule.outputProbability R
  rw [shiftClockRule_draw]
  change (independent q').chance A = _
  rw [← hProj, chance_map]
  simp only [chance_eq_mean_indicator]
  change (independent fun u : V => independent fun z : Z => q z u).mean
    (fun a => eventIndicator (A (selectClocks bin (fun i j => a j i)))) = _
  rw [← independent_transpose q (fun a => eventIndicator (A (selectClocks bin a)))]
  change σ.mean (fun a => eventIndicator (A (selectClocks bin a))) =
    σ.mean (fun a => eventIndicator (familyOutput X r L v a))
  unfold mean
  apply sum_congr rfl
  intro a _
  by_cases ha : ∀ (z : Z) u, bin u ≠ z → a z u = none
  · change σ.mass a * eventIndicator (v ∈ R.output univ (selectClocks bin a)) =
      σ.mass a * eventIndicator (familyOutput X r L v a)
    rw [propext (shift_output_selectClocks X hdefault r hr L bin q' v a ha)]
  · push Not at ha
    obtain ⟨z, u, hbin, hclock⟩ := ha
    have he : (q z u).mass (a z u) = 0 := by
      unfold q
      rw [vertexClockLaw_of_weight_zero X (p z) _ _ _ (hZero z u hbin)]
      simp [point, hclock]
    have hσ : σ.mass a = 0 := by
      change (∏ z, ∏ u, (q z u).mass (a z u)) = 0
      apply prod_eq_zero (mem_univ z)
      exact prod_eq_zero (mem_univ u) he
    simp [hσ]

end EN.Samplers
end

/- EN.Samplers.WeightedShifts -/
section
/- The expected weight of a sampler shift and the average over shifts. -/

namespace EN.Samplers

open Rounding Rounding.FiniteLaw Finset

/-- The finite clock grid chosen for a particular host graph. -/
structure ClockGrid (N C T : ℝ) where
  /-- The last admissible clock index. -/
  last : ℕ
  /-- The time interval represented by one clock increment. -/
  step : ℝ
  scale_pos : 0 < N
  cap_pos : 0 < C
  step_pos : 0 < step
  step_le_scale : step ≤ N
  step_le_cap : step ≤ C
  total_time : ((last + 1 : ℕ) : ℝ) * step = T

variable {V : Type*} [Fintype V] [DecidableEq V] (X : SimpleGraph V) [DecidableRel X.Adj]
variable {Λ K N : ℝ}
variable (P : SamplerParameters Λ K) (g : ClockGrid N P.cap P.duration)

/-- The bin parameters used in one window of a specified shift. -/
noncomputable def shiftWindowParams (J : Finset ℤ) (j : Fin P.shifts) (w : V → ℝ)
    (hw : ∀ v, 0 < w v) (z : (↑J : Type)) : BinParameters V :=
  windowParameters P.spacing j z.val w hw N P.cap g.step g.scale_pos g.cap_pos
    g.step_pos.le g.step_le_scale g.step_le_cap

/-- The finite-mark local rule assembled from all bins of one shift. -/
noncomputable def windowShift (J : Finset ℤ) (j : Fin P.shifts) (w : V → ℝ)
    (hw : ∀ v, 0 < w v) : LocalRule X (Fin (g.last + 1)) (P.radius + 1) :=
  let r := Fintype.equivFin V
  let bin := vertexBin P.spacing J j w
  let p := shiftWindowParams P g J j w hw
  shiftClockRule X P.radius bin r r.injective (selectedClockLaw X p bin (fun u => (r u).val)
    (g.last + 1))

omit [DecidableEq V] [Fintype V] in
theorem shiftWindowParams_zero_off_bin (J : Finset ℤ) (j : Fin P.shifts) (w : V → ℝ)
    (hw : ∀ v, 0 < w v) (z : (↑J : Type)) (v : V)
    (h : vertexBin P.spacing J j w v ≠ z) :
    (shiftWindowParams P g J j w hw z).weight v = 0 := by
  classical
  have hq : 0 ≤ P.spacing := zero_le_one.trans P.spacing_one
  change taperedWeight P.spacing j z.val (w v) = 0
  exact le_antisymm (le_of_not_gt fun h' => h ((vertexBin_eq_iff P.spacing hq J j w hw v z).mpr h'))
    (taperedWeight_nonneg _ _ _ (hw v).le)

theorem windowShift_activation_le (J : Finset ℤ) (j : Fin P.shifts) (w : V → ℝ)
    (hw : ∀ v, 0 < w v) (v : V) :
    (windowShift X P g J j w hw).activation v ≤ P.duration / N := by
  classical
  let rank (v : V) := (Fintype.equivFin V v).val
  let bin := vertexBin P.spacing J j w
  let p := shiftWindowParams P g J j w hw
  change (selectedClockLaw X p bin rank (g.last + 1) v).activeMass ≤ _
  by_cases hv : bin v = ⊥
  · rw [selectedClockLaw_bot X p bin rank _ hv, activeMass_eq_chance, chance_eq_mean_indicator,
    mean_point]
    simpa [eventIndicator] using div_nonneg P.duration_pos.le g.scale_pos.le
  · let z := (bin v).unbot hv
    have hz : bin v = (z : WithBot (↑J : Type)) := (WithBot.coe_unbot _ _).symm
    rw [selectedClockLaw_coe X p bin rank _ hz, activeMass_eq_chance]
    exact (vertexClock_activation_le X (p z) rank _ v).trans_eq (by
      change ((g.last + 1 : ℕ) : ℝ) * (g.step / N) = P.duration / N
      rw [← mul_div_assoc, g.total_time])

omit [DecidableRel X.Adj] in
theorem windowShift_accepted_le (J : Finset ℤ) (j : Fin P.shifts) (w : V → ℝ)
    (hw : ∀ v, 0 < w v) (v : V) :
    let r := Fintype.equivFin V
    let bin := vertexBin P.spacing J j w
    let p := shiftWindowParams P g J j w hw
    (independent (selectedClockLaw X p bin (fun u => (r u).val) (g.last + 1))).chance
      (fun a => shiftAccepted X bin r a v) ≤ P.cap / N := by
  classical
  dsimp only
  let r := Fintype.equivFin V
  let bin := vertexBin P.spacing J j w
  let p := shiftWindowParams P g J j w hw
  let q := selectedClockLaw X p bin (fun u => (r u).val) (g.last + 1)
  change (independent q).chance _ ≤ _
  by_cases hv : bin v = ⊥
  · rw [FiniteLaw.chance_congr _ (B := fun _ => False)
      (fun a => iff_false_intro (shiftAccepted_bot X bin r a v hv))]
    simpa [chance_eq_mean_indicator, eventIndicator] using div_nonneg P.cap_pos.le g.scale_pos.le
  · let z := (bin v).unbot hv
    have hz : bin v = (z : WithBot (↑J : Type)) := (WithBot.coe_unbot _ _).symm
    rw [selectedClock_acceptance X p bin r r.injective v z hz
      (shiftWindowParams_zero_off_bin P g J j w hw z)]
    exact binProbability_le_cap (p z) X (fun u => (r u).val) _ v

theorem windowShift_output_le (J : Finset ℤ) (j : Fin P.shifts) (w : V → ℝ)
    (hw : ∀ v, 0 < w v) (v : V) :
    (windowShift X P g J j w hw).outputProbability univ v ≤ P.cap / N := by
  unfold windowShift LocalRule.outputProbability
  dsimp only
  rw [shiftClockRule_draw]
  refine (FiniteLaw.chance_mono _ (fun a ha => ?_)).trans (windowShift_accepted_le X P g J j w hw v)
  exact ((shiftClockRule_output_iff X rfl _ _ _ _ _ a v).mp ha).1.1

variable {W : Type*} [TopologicalSpace W]

/-- Output marginals of a shift vary continuously with the weight vector. -/
theorem continuous_windowShift_output (J : Finset ℤ) (j : Fin P.shifts) (w : W → V → ℝ)
    (hw : ∀ x v, 0 < w x v) (hCont : ∀ v, Continuous (fun x => w x v)) (v : V) :
    Continuous (fun x => (windowShift X P g J (j := j) (w x) (hw x)).outputProbability univ v) := by
  let _ : DecidableEq (↑J : Type) := LinearOrder.toDecidableEq
  let r := Fintype.equivFin V
  let p (x : W) := shiftWindowParams P g J j (w x) (hw x)
  have he (x : W) : (windowShift X P g J j (w x) (hw x)).outputProbability univ v =
    (independent fun z : (↑J : Type) => independent
      (vertexClockLaw X (p x z) (fun u => (r u).val) (g.last + 1))).chance
      (familyOutput X r P.radius v) :=
    shift_output_chance_eq_family X (m := g.last + 1) rfl r r.injective P.radius _ _
      (shiftWindowParams_zero_off_bin P g J j (w x) (hw x)) v
  simp_rw [he]
  apply continuous_chance
  intro a
  refine continuous_independent_mass _ (fun z f => continuous_independent_mass _
    (fun u b => ?_) f) a
  refine continuous_vertexClockLaw_mass (fun x => p x z) X (fun u => (r u).val)
    (fun u => ?_) continuous_const continuous_const continuous_const continuous_const _ _ _
  exact (taperedWeight_continuousOn P.spacing j z.val).comp_continuous (hCont u) (fun x => hw x u)

variable {U : Type*} [Fintype U] [DecidableEq U]
variable (G : SimpleGraph U) [DecidableRel G.Adj]

theorem conflictGraph_degree_le (D : ℕ) (hD : G.maxDegree ≤ D) (e : Edge G) :
    (conflictGraph G).degree e ≤ 2 * D ^ 2 := by
  obtain ⟨⟨u, v⟩, h⟩ := e
  refine (conflictDegree_le G (G.mem_edgeSet.mp h) D hD).trans ?_
  have hu := (G.degree_le_maxDegree u).trans hD
  have hv := (G.degree_le_maxDegree v).trans hD
  calc
    _ ≤ D * (D + D) := Nat.mul_le_mul_left _ (Nat.add_le_add hu hv)
    _ = _ := by ring

/-- The weighted gain in one shift, including both kinds of rejection. -/
theorem weighted_windowShift (D : ℕ) (hD : G.maxDegree ≤ D) (hN : N = (D : ℝ) ^ 2)
    (hΛ : 0 < Λ) (hLoss : WeightedLossBound G D Λ)
    (hSlots : P.radius + 1 ≤ g.last + 1)
    (hErr : ((g.last + 1 : ℕ) : ℝ) * (Λ * N * (Fintype.card (Edge G) : ℝ) * (g.step / N) ^ 2 +
      ((Fintype.card (Edge G) : ℝ) + 1) * 12 *
        ((Fintype.card (Edge G) : ℝ) ^ 2 * (g.step / N) ^ 2)) ≤ P.slotError)
    (J : Finset ℤ) (j : Fin P.shifts) (w : Edge G → ℝ) (hw : ∀ v, 0 < w v) :
    (1 - 2 * P.cap / Real.exp P.spacing) *
      ((2 * ∑ z : (↑J : Type), ∑ v, taperedWeight P.spacing j z.val (w v)) -
        (12 * P.cap * Real.exp (((P.shifts : ℝ) - 1) * P.spacing) / P.duration + P.slotError) *
          (∑ v, w v)) / (Λ + 36 / P.cap) -
      (2 * P.duration * (4 * P.duration)^P.radius / ((P.radius + 1).factorial : ℝ)) * (∑ v, w v)
    ≤ N * ∑ v, w v * (windowShift (conflictGraph G) P g J j w hw).outputProbability univ v := by
  classical
  let X := conflictGraph G
  let bin := vertexBin P.spacing J j w
  let par := shiftWindowParams P g J j w hw
  let r := Fintype.equivFin (Edge G)
  let rank (u : Edge G) := (r u).val
  let m := g.last + 1
  let q := selectedClockLaw X par bin rank m
  let p (v : Edge G) := (independent q).chance (fun a => shiftAccepted X bin r a v)
  let M := Real.exp P.spacing
  let R := Real.exp (((P.shifts : ℝ) - 1) * P.spacing)
  let F := 1 - 2 * P.cap / M
  let W := ∑ v, w v
  let B := 12 * P.cap * R / P.duration + P.slotError
  let E := 2 * P.duration * (4 * P.duration)^P.radius / ((P.radius + 1).factorial : ℝ)
  let d := 2 * D ^ 2
  let Z := Λ + 36 / P.cap
  have hZ : 0 < Z := by unfold Z; have := P.cap_pos; positivity
  have hB : 0 ≤ B := by
    unfold B R
    have := P.duration_pos
    have := P.slotError_pos
    have := P.cap_pos
    positivity
  have hq₀ : 0 ≤ P.spacing := zero_le_one.trans P.spacing_one
  have hOff := shiftWindowParams_zero_off_bin P g J j w hw
  have hUV (u v : Edge G) (hlt : bin v < bin u) (hp : p v ≠ 0) : M * w v ≤ w u := by
    have hv : bin v ≠ ⊥ := by
      intro h
      apply hp
      rw [show p v = (independent q).chance _ from rfl,
        FiniteLaw.chance_congr _ (B := fun _ => False)
          (fun a => iff_false_intro (shiftAccepted_bot X bin r a v h))]
      simp [chance_eq_mean_indicator, eventIndicator]
    have hu : bin u ≠ ⊥ := ne_of_gt (bot_le.trans_lt hlt)
    let zv := (bin v).unbot hv
    let zu := (bin u).unbot hu
    have hve : bin v = (zv : WithBot (↑J : Type)) := (WithBot.coe_unbot _ _).symm
    have hue : bin u = (zu : WithBot (↑J : Type)) := (WithBot.coe_unbot _ _).symm
    have hz : zv < zu := by simpa only [hve, hue, WithBot.coe_lt_coe] using hlt
    exact taperedWeight_separation P.spacing hq₀ j (hw v) (hw u) hz
      ((vertexBin_eq_iff P.spacing hq₀ J j w hw v zv).mp hve)
      ((vertexBin_eq_iff P.spacing hq₀ J j w hw u zu).mp hue)
  have hDeg : (d : ℝ) = 2 * N := by unfold d; push_cast; rw [hN]
  have hShift := shift_clock_gain X rfl P.radius bin r r.injective q w (fun v => (hw v).le)
    d (conflictGraph_degree_le G D hD) (g.step / N) P.cap N M
    (div_nonneg g.step_pos.le g.scale_pos.le) P.cap_pos.le g.scale_pos (Real.exp_pos _)
    (fun v a => by
      by_cases hv : bin v = ⊥
      · rw [show q v = point none from selectedClockLaw_bot X par bin rank m hv]
        simpa [point] using div_nonneg g.step_pos.le g.scale_pos.le
      · let z := (bin v).unbot hv
        have hz : bin v = (z : WithBot (↑J : Type)) := (WithBot.coe_unbot _ _).symm
        rw [show q v = vertexClockLaw X (par z) rank m v from selectedClockLaw_coe X par bin
          rank m hz]
        exact vertexClock_mass_le X (par z) rank m v a)
    (windowShift_accepted_le X P g J j w hw) hUV
  change _ ≤ ∑ v, w v * (windowShift X P g J j w hw).outputProbability univ v at hShift
  rw [hDeg, show 2 * N * P.cap / (N * M) = 2 * P.cap / M by
    field_simp [g.scale_pos.ne', (Real.exp_pos P.spacing).ne']] at hShift
  have hTail : (d : ℝ)^P.radius * (((m + P.radius).choose (P.radius + 1) : ℝ) *
      (g.step / N)^(P.radius + 1)) ≤ E / N := by
    have hg : g.step = P.duration / (m : ℝ) := by
      apply (eq_div_iff (by positivity : (m : ℝ) ≠ 0)).mpr
      simpa only [mul_comm g.step] using g.total_time
    rw [hg]
    exact slot_tail_bound N P.duration g.scale_pos P.duration_pos.le d m P.radius hDeg.le hSlots
  rw [hDeg] at hTail
  have hW : 0 ≤ W := sum_nonneg fun v _ => (hw v).le
  have hLower (z : (↑J : Type)) :=
    bin_gain G D (par z) rank Λ hΛ.le hLoss hD hN w (fun v => (hw v).le)
      (fun v => taperedWeight_le P.spacing j z.val (hw v).le) R P.duration P.slotError
      P.duration_pos m g.total_time
      (fun v hv => (taperedWeight_bounds P.spacing j z.val (hw v) (mem_filter.mp hv).2).2) hErr
  have hsum := sum_le_sum (s := (univ : Finset (↑J : Type))) (fun z _ => hLower z)
  change (∑ z : (↑J : Type), (2 * (∑ v, taperedWeight P.spacing j z.val (w v)) -
    B * (∑ v ∈ univ.filter (fun v => 0 < taperedWeight P.spacing j z.val (w v)), w v))) ≤
    ∑ z : (↑J : Type), (Z * N * (∑ v, w v * binProbability (par z) X rank m v)) at hsum
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at hsum
  have hh := shiftAccepted_sum_bins X par bin r r.injective hOff w (m := m)
  have hBinW := sum_bin_support_le P.spacing hq₀ J j w hw
  have hBin :
      2 * (∑ z : (↑J : Type), ∑ v, taperedWeight P.spacing j z.val (w v)) - B * W ≤
        Z * N * (∑ v, w v * p v) := by
    have hB' := mul_le_mul_of_nonneg_left hBinW hB
    change _ ≤ _ at hsum
    rw [← hh] at hsum
    ring_nf at hsum hB' ⊢
    linarith only [hsum, hB']
  have hBscaled : (2 * (∑ z : (↑J : Type), ∑ v, taperedWeight P.spacing j z.val (w v)) -
      B * W) / Z ≤ N * (∑ v, w v * p v) := (div_le_iff₀ hZ).mpr (by
    rw [show N * (∑ v, w v * p v) * Z = Z * N * (∑ v, w v * p v) by ring]
    exact hBin)
  have hF := mul_le_mul_of_nonneg_left hBscaled (show 0 ≤ F from P.correction_nonneg)
  have hES := mul_le_mul_of_nonneg_right hTail hW
  change F * (∑ v, w v * p v) -
    (2 * N)^P.radius * (((m + P.radius).choose (P.radius + 1) : ℝ) *
      (g.step / N)^(P.radius + 1)) * W ≤ _ at hShift
  have hS := mul_le_mul_of_nonneg_left hShift g.scale_pos.le
  have hEt := mul_le_mul_of_nonneg_left hES g.scale_pos.le
  have hEN : N * (E / N * W) = E * W := by field_simp [g.scale_pos.ne']
  rw [hEN] at hEt
  change F * (2 * _ - B * W) / Z - E * W ≤
    N * ∑ v, w v * (windowShift X P g J j w hw).outputProbability univ v
  ring_nf at hF hS hEt ⊢
  linarith only [hF, hS, hEt]

end EN.Samplers
end

/- EN.Samplers.WindowAverage -/
section
/- Averaging the gain of the shifted bins, as in Section 4.4. -/

namespace EN.Samplers

open Finset Rounding

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {Λ K N : ℝ}
variable (P : SamplerParameters Λ K) (g : ClockGrid N P.cap P.duration)

theorem sampler_average_gain (D : ℕ) (hD : G.maxDegree ≤ D) (hN : N = (D : ℝ) ^ 2)
    (hΛ : 0 < Λ) (hLoss : WeightedLossBound G D Λ)
    (hSlots : P.radius + 1 ≤ g.last + 1)
    (hErr : ((g.last + 1 : ℕ) : ℝ) * (Λ * N * (Fintype.card (Edge G) : ℝ) * (g.step / N) ^ 2 +
      ((Fintype.card (Edge G) : ℝ) + 1) * 12 *
        ((Fintype.card (Edge G) : ℝ) ^ 2 * (g.step / N) ^ 2)) ≤ P.slotError)
    (J : Finset ℤ) (w : Edge G → ℝ) (hw : ∀ v, 0 < w v)
    (hJ : ∀ (j : Fin P.shifts) z v, 0 < taperedWeight P.spacing j z (w v) → z ∈ J) :
    (P.gain / N) * (∑ v, w v) ≤ ∑ v, w v *
      ((∑ j, (windowShift (conflictGraph G) P g J j w hw).outputProbability univ v) / (P.shifts
        : ℝ)) := by
  classical
  let k := P.shifts
  let q := P.spacing
  let A (j : Fin k) := ∑ z : (↑J : Type), ∑ v, taperedWeight q j z.val (w v)
  let O (j : Fin k) := ∑ v, w v * (windowShift (conflictGraph G) P g J j w hw).outputProbability
    univ v
  let W := ∑ v, w v
  let F := 1 - 2 * P.cap / Real.exp q
  let B := 12 * P.cap * Real.exp (((k : ℝ) - 1) * q) / P.duration + P.slotError
  let E := 2 * P.duration * (4 * P.duration)^P.radius / ((P.radius + 1).factorial : ℝ)
  let Z := Λ + 36 / P.cap
  have hk : 0 < (k : ℝ) := Nat.cast_pos.mpr (by have := P.shifts_gt; dsimp [k]; omega)
  have hW : 0 ≤ W := sum_nonneg fun v _ => (hw v).le
  have hZ : 0 < Z := by unfold Z; have := P.cap_pos; positivity
  have hs (j : Fin k) : F * (2 * A j - B * W) / Z - E * W ≤ N * O j :=
    weighted_windowShift P g G D hD hN hΛ hLoss hSlots hErr J j w hw
  have ha : ((k - 3 : ℕ) : ℝ) * W ≤ ∑ j, A j := by
    unfold W A
    rw [mul_sum, sum_comm]
    simp_rw [sum_comm (s := (univ : Finset (↑J : Type)))]
    rw [sum_comm]
    exact sum_le_sum fun v _ => sum_taperedWeight_ge P.shifts_gt q P.spacing_one J (w v)
      (hw v) (fun j z hz => hJ j z v hz)
  have hsum := sum_le_sum (s := (univ : Finset (Fin k))) (fun j _ => hs j)
  have he (j : Fin k) : F * (2 * A j - B * W) / Z - E * W =
      (F / Z * 2) * A j - (F / Z * B * W + E * W) := by ring
  simp_rw [he] at hsum
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  have haa := mul_le_mul_of_nonneg_left ha (show 0 ≤ F / Z * 2 from
    mul_nonneg (div_nonneg P.correction_nonneg hZ.le) (by norm_num))
  have hP : P.gain ≤ F * ((2 * (((k - 3 : ℕ) : ℝ) / k) - B) / Z) - E := by
    unfold B
    convert P.gain_le using 1
    ring
  have hle : P.gain * ((k : ℝ) * W) ≤ N * ∑ j, O j := by
    ring_nf at hsum haa ⊢
    have hg' : P.gain * ((k : ℝ) * W) ≤
        F / Z * (2 * ((k - 3 : ℕ) : ℝ) * W - (k : ℝ) * B * W) - (k : ℝ) * E * W := by
      have hg'' := mul_le_mul_of_nonneg_right hP (mul_nonneg hk.le hW)
      convert hg'' using 1
      field_simp [hk.ne']
    ring_nf at hg'
    linarith only [hg', hsum, haa]
  have hKN : 0 < (k : ℝ) * N := mul_pos hk g.scale_pos
  have hRes := (div_le_div_of_nonneg_right hle hKN.le)
  have he₁ : P.gain * ((k : ℝ) * W) / ((k : ℝ) * N) = P.gain / N * W := by
    field_simp [hk.ne', g.scale_pos.ne']
  have he₂ : N * (∑ j, O j) / ((k : ℝ) * N) = (∑ j, O j) / (k : ℝ) := by
    field_simp [hk.ne', g.scale_pos.ne']
  rw [he₁, he₂] at hRes
  convert hRes using 1
  unfold O
  rw [sum_comm]
  simp_rw [← mul_div_assoc]
  rw [sum_div]
  simp_rw [Finset.mul_sum]
  rfl

end EN.Samplers
end
end

/- EN.Samplers -/
section
/- Section 4 for the full edge set, the version needed in Section 7.5. -/

namespace EN.Samplers

open Finset Rounding

universe u

/-- The fixed-point theorem used only for the equalization map in Section 4.5. -/
def TruncatedSimplexFixedPoint : Prop :=
  ∀ (V : Type u) [Fintype V] [Nonempty V] (η : ℝ), 0 < η → η < 1 →
    ∀ f : C(truncatedSimplex V η, truncatedSimplex V η), ∃ w, f w = w

/-- Uniform local samplers with exact mean output probability, as in
Section 4, obtained using the fixed-point theorem on the truncated simplex. -/
theorem local_samplers_of_fixed_point (hFix : TruncatedSimplexFixedPoint.{u})
    (Λ K : ℝ) (hΛ : 0 < Λ) (hK : Λ / 2 < K) :
    ∃ k L : ℕ, ∃ A : ℝ, 0 < k ∧ 1 ≤ L ∧ 0 < A ∧
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        [Nonempty (Edge G)] (D : ℕ), G.maxDegree ≤ D → 0 < D →
        WeightedLossBound G D Λ →
          ∃ m : ℕ, ∃ R : Fin k → LocalRule (conflictGraph G) (Fin (m + 1) × Bool) L,
            (∀ j v, (R j).activation v ≤ A / (D : ℝ) ^ 2) ∧
              ∀ v, (∑ j, (R j).outputProbability univ v) = (k : ℝ) / (K * (D : ℝ) ^ 2) := by
  classical
  obtain ⟨P⟩ := exists_samplerParameters Λ K hΛ hK
  refine ⟨P.shifts, P.radius + 1, P.duration, by have := P.shifts_gt; omega, by omega,
    P.duration_pos, ?_⟩
  intro V _ _ G _ _ D hD hD₀ hLoss
  let N := (D : ℝ) ^ 2
  let n : ℝ := Fintype.card (Edge G)
  have hN : 0 < N := pow_pos (Nat.cast_pos.mpr hD₀) 2
  obtain ⟨m, hL, hm₀, hmC, hmN, hmErr⟩ := exists_slot_count N P.cap P.duration P.slotError Λ n
    hN P.cap_pos P.duration_pos P.slotError_pos P.radius
  obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
  have hM₀ : (0 : ℝ) < ((l + 1 : ℕ) : ℝ) := by positivity
  let g : ClockGrid N P.cap P.duration :=
    ⟨l, P.duration / ((l + 1 : ℕ) : ℝ), hN, P.cap_pos, hm₀, hmN, hmC,
      by field_simp [hM₀.ne']⟩
  let p₀ := 1 / (K * N)
  let ε := P.gain / N - p₀
  let B := P.cap / N
  have hK₀ : 0 < K := (by positivity : 0 < Λ / 2).trans hK
  have hp₀ : 0 ≤ p₀ := by unfold p₀; positivity
  have hε : 0 < ε := by
    unfold ε p₀
    rw [← div_div]
    exact sub_pos.mpr (div_lt_div_of_pos_right P.gain_gt hN)
  have hB : 0 < B := div_pos P.cap_pos hN
  let η := min (1 / 2) (ε / (8 * B))
  have hη : 0 < η ∧ η < 1 :=
    ⟨lt_min (by norm_num) (div_pos hε (by positivity)), (min_le_left _ _).trans_lt (by norm_num)⟩
  have hηb : 2 * η * B < ε / 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 8 * B)).mp (min_le_right (1 / 2 : ℝ) (ε / (8 * B)))
    nlinarith only [h, hε]
  let S := truncatedSimplex (Edge G) η
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hpos (w : S) (v : Edge G) : 0 < w.val v :=
    (div_pos hη.1 hn).trans_le (w.property.2 v)
  have hOne (w : S) (v : Edge G) : w.val v ≤ 1 :=
    (single_le_sum (fun u _ => (hpos w u).le) (mem_univ v)).trans_eq w.property.1
  let J := relevantBins P.shifts P.spacing (Real.log (η / n)) 0
  let X := conflictGraph G
  let R (w : S) (j : Fin P.shifts) := windowShift X P g J j w.val (hpos w)
  let p (w : S) (v : Edge G) := (∑ j, (R w j).outputProbability univ v) / (P.shifts : ℝ)
  have hk : 0 < P.shifts := by have := P.shifts_gt; omega
  have hkR : 0 < (P.shifts : ℝ) := Nat.cast_pos.mpr hk
  have hCont (v : Edge G) : Continuous (fun w => p w v) := by
    unfold p
    exact (continuous_finsetSum _ (fun j _ => continuous_windowShift_output X P g J j Subtype.val
      hpos (fun v => (continuous_apply v).comp continuous_subtype_val) v)).div_const _
  have hCap (w : S) (v : Edge G) : p w v ≤ B := by
    apply (div_le_iff₀ hkR).mpr
    have hh := sum_le_sum (s := (univ : Finset (Fin P.shifts)))
      (fun j _ => windowShift_output_le X P g J j w.val (hpos w) v)
    simpa [R, B, nsmul_eq_mul, mul_comm] using hh
  have hGain (w : S) : p₀ + ε ≤ ∑ v, w.val v * p w v := by
    have he : p₀ + ε = P.gain / N := by unfold ε; ring
    rw [he, ← mul_one (P.gain / N), ← w.property.1]
    apply sampler_average_gain G P g D hD rfl hΛ hLoss hL hmErr J w.val (hpos w)
    intro j z v h
    refine mem_relevantBins hk P.spacing (Real.log (η / n)) 0
      (zero_lt_one.trans_le P.spacing_one) j z (w.val v) (hpos w v) ?_ ?_ h
    · exact Real.log_le_log (div_pos hη.1 hn) (w.property.2 v)
    · rw [← Real.log_one]
      exact Real.log_le_log (hpos w v) (hOne w v)
  obtain ⟨w, hw⟩ := equalize_of_fixed_point η p₀ ε B hη hp₀ hε hB.le hηb
    (hFix (Edge G) η hη.1 hη.2) p hCont hCap hGain
  have hMean (v : Edge G) (_ : v ∈ (univ : Finset (Edge G))) :
      (P.shifts : ℝ) * p₀ ≤ ∑ j, (R w j).outputProbability univ v := by
    have h := (le_div_iff₀ hkR).mp (hw v)
    simpa [p, mul_comm p₀] using h
  obtain ⟨θ, hθ₀, hθ₁, hThin⟩ := thin_to_mean P.shifts hk (R w) univ p₀ hp₀ hMean
  refine ⟨l, (fun j => (R w j).thin θ hθ₀ hθ₁), ?_, ?_⟩
  · intro j v
    exact windowShift_activation_le X P g J j w.val (hpos w) v
  · intro v
    simpa only [p₀, N, mul_one_div] using hThin v (mem_univ v)

end EN.Samplers
end
