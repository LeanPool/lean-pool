/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.UpperTree
public import LeanPool.AbstractElementaryCategoricity.Section12.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section12.StepOfShape
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part5RestrictSystems
public import LeanPool.AbstractElementaryCategoricity.Section11.Results
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part3PfRestrict
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part3PfGlue
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part3PfBoundary
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part3PfReadoff

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:153-167
- step: (d1) the lift at one proper face s of the plus child: given coherent pointed strong maps
  Y_t ≃ R'_t on the faces t ⊊ s extending b along the two steps, restrict both steps to the axes of
  s, glue each into an (|s|+1)-axis system (Lemma 11.5), and lift the induced boundary prescription
  by the induction hypothesis (|s|+1 ≤ m axes); its upper vertex gives Y_s ≃ R'_s.
- excerpt: aec.tex 4714 "It remains to extend (14) to the children; merely choosing arbitrary
  isomorphisms of the new worlds would not suffice. First do this for the plus child. Process all
  proper subsets s ⊊ a in increasing cardinality. Consider the restriction of the plus step to the
  axes s ∪ {k} and the corresponding restriction of R_i → R_{i+1}. On the base vertex, the
  prescribed map is (b_η)_s. On every other proper vertex it is either a restriction of that map or
  one of the upper maps already constructed at a proper subset of s. These maps commute on all
  indicated subfaces by construction. The restriction has at most n - 1 axes, so the induction
  hypothesis lifts this boundary prescription onto its upper vertex. This supplies the map at s,
  whether that vertex is active or repeated from a smaller active one. The resulting family is the
  required plus boundary map."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_up_plus` (split into the
  single-face lift, the induction over faces, and the assembly); no hypothesis beyond
  `infra_12_3_up_plus`'s own. Dec 15: split into `infra_12_3_pf_restrict` (restriction to the axes
  of s), `infra_12_3_pf_glue` (Lemma 11.5 glue), `infra_12_3_pf_boundary` (the boundary
  prescription), `infra_12_3_pf_readoff` (the upper vertex of the lift); this file is the assembly
  (REPAIR OF STUB DECOMPOSITION). The face s is the image of all axes under s.orderEmbOfFin; the
  two vertices are identified along the system's own inclusions (`GeometricSystem.leEquiv`), never
  by a cast.
-/
@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- The axes of a face s, in order, cover exactly s. -/
theorem faceAxes_map_univ {m : ℕ} (s : Finset (Fin m)) :
    (Finset.univ : Finset (Fin s.card)).map (s.orderEmbOfFin rfl).toEmbedding = s := by
  ext x
  simp only [Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩
    exact Finset.orderEmbOfFin_mem s rfl j
  · intro hx
    have : x ∈ Set.range (s.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hx
    obtain ⟨j, rfl⟩ := this
    exact ⟨j, rfl⟩

/-- Every subface of a face s is the image of a set of its axes. -/
theorem faceAxes_exists_map {m : ℕ} {s t : Finset (Fin m)} (h : t ⊆ s) :
    ∃ t' : Finset (Fin s.card), t'.map (s.orderEmbOfFin rfl).toEmbedding = t := by
  refine ⟨Finset.univ.filter (fun j => s.orderEmbOfFin rfl j ∈ t), ?_⟩
  ext x
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact hj
  · intro hx
    have : x ∈ Set.range (s.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact h hx
    obtain ⟨j, rfl⟩ := this
    exact ⟨j, hx, rfl⟩

theorem infra_12_3_plus_face (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (_hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    {m : ℕ} {L Q : Set (Finset (Fin m))} (hL : Admissible m L) (hQ : Q ⊆ L)
    (hup : UpwardClosed L Q) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧ ∀ μ ∈ T,
      (∀ m' < m + 1, ∀ L' : Set (Finset (Fin m')), Admissible m' L' →
          ExactBoundaryLiftingAt D m' L' μ) →
      ∀ {C Y R R' : GeometricSystem K m L} (PC : C.IsPointed D) (PY : Y.IsPointed D)
        (PR : R.IsPointed D) (PR' : R'.IsPointed D), C.UniformAt μ → Y.UniformAt μ →
        R.UniformAt μ → R'.UniformAt μ →
        ∀ (i : GeometricArrow K C Y), i.IsPointed PC PY → i.IsStepOfShape Q μ →
        ∀ (r : GeometricArrow K R R'), r.IsPointed PR PR' → r.IsStepOfShape Q μ →
        ∀ (b : PrescribedBoundaryIso K C R), b.IsPointed PC PR →
        ∀ (s : Finset (Fin m)) (hs : s ≠ Finset.univ)
          (β : ∀ t, t ⊂ s → (Y.vertex t).carrier ≃[K.τ] (R'.vertex t).carrier),
          (∀ t ht, K.Strong (β t ht).toEmbedding) →
          (∀ t ht (a : D.M0.carrier), β t ht (PY.copy t a) = PR'.copy t a) →
          (∀ t ht (htu : t ≠ Finset.univ) (x : (C.vertex t).carrier),
            β t ht (i.onVertex t x) = r.onVertex t (b.onFace t htu x)) →
          (∀ t t' (ht : t ⊂ s) (ht' : t' ⊂ s) (htt : t ⊆ t') (y : (Y.vertex t).carrier),
            β t' ht' (Y.le htt y) = R'.le htt (β t ht y)) →
          ∃ βs : (Y.vertex s).carrier ≃[K.τ] (R'.vertex s).carrier,
            K.Strong βs.toEmbedding ∧ (∀ a : D.M0.carrier, βs (PY.copy s a) = PR'.copy s a) ∧
            (∀ x : (C.vertex s).carrier, βs (i.onVertex s x) = r.onVertex s (b.onFace s hs x)) ∧
            ∀ t (ht : t ⊂ s) (y : (Y.vertex t).carrier),
              βs (Y.le ht.subset y) = R'.le ht.subset (β t ht y) := by
  have hTu : EligibleSubclass Set.univ (Set.univ : Set Cardinal.{u}) :=
    ⟨fun _ _ => trivial, fun κ => ⟨κ, le_rfl, trivial⟩, ⟨fun _ _ _ => trivial⟩⟩
  refine ⟨eligibleTail Set.univ D.lam0, hTu.tail D.lam0, fun μ hμT hlift => ?_⟩
  have hμ : D.lam0 ≤ μ := hμT.2
  intro C Y R R' PC PY PR PR' hC hY hR hR' i hi hiQ r hr hrQ b hb s hs β hβs hβp hβe hβc
  let ι : Fin s.card ↪o Fin m := s.orderEmbOfFin rfl
  have hιs : (Finset.univ : Finset (Fin s.card)).map ι.toEmbedding = s := faceAxes_map_univ s
  have hk : s.card < m := by
    have := Finset.card_lt_card (Finset.ssubset_univ_iff.2 hs)
    simpa using this
  have hA : Admissible s.card (restrictFamily ι L) := infra_11_5_restrict_admissible hL ι
  have hQ' : restrictFamily ι Q ⊆ restrictFamily ι L := fun t ht => hQ ht
  have hup' : UpwardClosed (restrictFamily ι L) (restrictFamily ι Q) := fun t t' ht htt ht' =>
    hup _ _ ht (Finset.map_subset_map.2 htt) ht'
  have hne : ∀ t : Finset (Fin s.card), t.map ι.toEmbedding ≠ Finset.univ := fun t h =>
    hs (Finset.eq_univ_of_forall fun x => by
      have hx : x ∈ t.map ι.toEmbedding := h ▸ Finset.mem_univ x
      rw [← hιs]; exact Finset.map_subset_map.2 (Finset.subset_univ t) hx)
  have hlt : ∀ t : Finset (Fin s.card), t ≠ Finset.univ → t.map ι.toEmbedding ⊂ s := fun t ht =>
    by
      have h1 := (Finset.map_ssubset_map (f := ι.toEmbedding)).2 (Finset.ssubset_univ_iff.2 ht)
      rwa [hιs] at h1
  obtain ⟨i', hi'v, hi'p, hi'Q⟩ := infra_12_3_pf_restrict K D hD hls0 hμ PC PY hC hY i hi hiQ ι hA
  obtain ⟨r', hr'v, hr'p, hr'Q⟩ := infra_12_3_pf_restrict K D hD hls0 hμ PR PR' hR hR' r hr hrQ ι hA
  obtain ⟨Z1, PZ1, hZ1, a1, b1, ha1, hb1, hab1, hpa1, hpb1⟩ :=
    infra_12_3_pf_glue K D hD hls0 hA hQ' hup' _ _ ⟨hC.1, fun t ht => hC.2 _ _⟩
      ⟨hY.1, fun t ht => hY.2 _ _⟩ i' hi'p hi'Q
  obtain ⟨Z2, PZ2, hZ2, a2, b2, ha2, hb2, hab2, hpa2, hpb2⟩ :=
    infra_12_3_pf_glue K D hD hls0 hA hQ' hup' _ _ ⟨hR.1, fun t ht => hR.2 _ _⟩
      ⟨hR'.1, fun t ht => hR'.2 _ _⟩ r' hr'p hr'Q
  let α : ∀ t, ((C.restrictAxes ι hA).vertex t).carrier ≃[K.τ]
    ((R.restrictAxes ι hA).vertex t).carrier :=
    fun t => b.onFace (t.map ι.toEmbedding) (hne t)
  let β' : ∀ t, t ≠ Finset.univ →
      ((Y.restrictAxes ι hA).vertex t).carrier ≃[K.τ] ((R'.restrictAxes ι hA).vertex t).carrier :=
    fun t ht => β (t.map ι.toEmbedding) (hlt t ht)
  obtain ⟨h, hhp, hcast, hwith⟩ := infra_12_3_pf_boundary K D _ _ _ _ i' r' PZ1 PZ2 a1 b1 a2 b2
    ha1 hb1 hab1 hpa1 hpb1 ha2 hb2 hab2 hpa2 hpb2 α (fun t c => hb _ _ c)
    (fun {t t'} htt x => DFunLike.congr_fun (b.comm _ _ (hne t) (hne t') _) x) β'
    (fun t ht c => hβp _ _ c) (fun t t' ht ht' htt y => hβc _ _ _ _ _ y)
    (fun t ht x => by
      change β _ _ (i'.onVertex t x) = r'.onVertex t (b.onFace _ _ x)
      rw [hi'v, hr'v]
      exact hβe _ _ (hne t) x)
  obtain ⟨e, hes, hep, heh, hec⟩ := hlift (s.card + 1) (by omega) _ (Admissible.step hA hQ' hup')
    Z1 Z2 PZ1 PZ2 hZ1 hZ2 h hhp
  obtain ⟨βt, hβts, hβtp, hβtf, hβtc⟩ := infra_12_3_pf_readoff K D _ _ _ _ i' r' PZ1 PZ2 a1 b1 a2 b2
    ha1 hb1 hab1 hpa1 hpb1 ha2 hb2 hab2 hpa2 hpb2 α (fun t c => hb _ _ c)
    (fun {t t'} htt x => DFunLike.congr_fun (b.comm _ _ (hne t) (hne t') _) x) β'
    (fun t ht c => hβp _ _ c) (fun t t' ht ht' htt y => hβc _ _ _ _ _ y)
    (fun t ht x => by
      change β _ _ (i'.onVertex t x) = r'.onVertex t (b.onFace _ _ x)
      rw [hi'v, hr'v]
      exact hβe _ _ (hne t) x) h hcast hwith e hep heh hec
  let βu : (Y.vertex (Finset.univ.map ι.toEmbedding)).carrier ≃[K.τ]
      (R'.vertex (Finset.univ.map ι.toEmbedding)).carrier := βt
  let βs : (Y.vertex s).carrier ≃[K.τ] (R'.vertex s).carrier :=
    (R'.leEquiv hιs).comp (βu.comp (Y.leEquiv hιs).symm)
  have hβs : ∀ y, βs y = R'.le hιs.le (βt (Y.le hιs.ge y)) := fun y => rfl
  refine ⟨βs, strong_of_equiv K βs (Y.inK s), fun a => ?_, fun x => ?_, fun t ht y => ?_⟩
  · rw [hβs, show Y.le hιs.ge (PY.copy s a) = PY.copy _ a from
      DFunLike.congr_fun (PY.copy_comm hιs.ge) a]
    rw [show βt (PY.copy _ a) = PR'.copy _ a from hβtp a]
    exact DFunLike.congr_fun (PR'.copy_comm hιs.le) a
  · rw [hβs]
    have h1 : Y.le hιs.ge (i.onVertex s x) = i'.onVertex Finset.univ (C.le hιs.ge x) := by
      rw [hi'v]
      exact (DFunLike.congr_fun (i.comm hιs.ge) x).symm
    rw [h1]
    erw [hβtf (C.le hιs.ge x)]
    have h2 : α Finset.univ (C.le hιs.ge x) = R.le hιs.ge (b.onFace s hs x) :=
      DFunLike.congr_fun (b.comm _ _ hs (hne _) hιs.ge) x
    rw [h2, hr'v]
    erw [show r.onVertex _ (R.le hιs.ge (b.onFace s hs x)) =
      R'.le hιs.ge (r.onVertex s (b.onFace s hs x)) from DFunLike.congr_fun (r.comm hιs.ge) _]
    rw [infra_11_5_le_le R' hιs.ge hιs.le (Finset.Subset.refl s), R'.le_refl]
    rfl
  · obtain ⟨t', rfl⟩ := faceAxes_exists_map ht.subset
    have ht' : t' ≠ Finset.univ := by
      rintro rfl
      exact (ne_of_ssubset ht) hιs
    rw [hβs, infra_11_5_le_le Y ht.subset hιs.ge (Finset.map_subset_map.2 (Finset.subset_univ t'))]
    rw [show βt (Y.le (Finset.map_subset_map.2 (Finset.subset_univ t')) y) =
      R'.le (Finset.map_subset_map.2 (Finset.subset_univ t')) (β _ ht y) from hβtc t' ht' y]
    exact infra_11_5_le_le R' _ _ _ _

end
end AEC
