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
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part3PlusFace

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:153-167
- step: (d2) the plus boundary map: processing the proper faces in increasing cardinality with the
  single-face lift gives a pointed prescribed boundary isomorphism ∂Y ≃ ∂R' extending b along the
  two steps.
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
  `infra_12_3_up_plus`'s own.
-/
@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_3_plus_family (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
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
        ∃ b' : PrescribedBoundaryIso K Y R', b'.IsPointed PY PR' ∧
          ∀ (s : Finset (Fin m)) (hs : s ≠ Finset.univ) (x : (C.vertex s).carrier),
            b'.onFace s hs (i.onVertex s x) = r.onVertex s (b.onFace s hs x) := by
  obtain ⟨T, hT, hface⟩ := infra_12_3_plus_face K D hD hD0 hls0 hL hQ hup
  refine ⟨T, hT, fun μ hμ hlift => ?_⟩
  intro C Y R R' PC PY PR PR' hC hY hR hR' i hi hiQ r hr hrQ b hb
  have hne : ∀ {t t' : Finset (Fin m)}, t' ⊂ t → t' ≠ Finset.univ := fun h =>
    (lt_of_lt_of_le h (Finset.subset_univ _)).ne
  have hstage : ∀ n : ℕ, ∃ G : ∀ t : Finset (Fin m), t ≠ Finset.univ → t.card < n →
      (Y.vertex t).carrier ≃[K.τ] (R'.vertex t).carrier,
      (∀ t ht hn a, G t ht hn (PY.copy t a) = PR'.copy t a) ∧
      (∀ t ht hn x, G t ht hn (i.onVertex t x) = r.onVertex t (b.onFace t ht x)) ∧
      (∀ t t' ht ht' hn hn' (htt : t ⊆ t') y,
        G t' ht' hn' (Y.le htt y) = R'.le htt (G t ht hn y)) := by
    intro n
    induction n with
    | zero =>
      exact ⟨fun t _ hn => absurd hn (Nat.not_lt_zero _), fun t _ hn =>
        absurd hn (Nat.not_lt_zero _),
        fun t _ hn => absurd hn (Nat.not_lt_zero _), fun t _ _ _ hn =>
          absurd hn (Nat.not_lt_zero _)⟩
    | succ n ih =>
      obtain ⟨G, hGp, hGe, hGc⟩ := ih
      have hβ : ∀ t (ht : t ≠ Finset.univ) (hle : t.card ≤ n),
        ∃ βs : (Y.vertex t).carrier ≃[K.τ] (R'.vertex t).carrier,
          K.Strong βs.toEmbedding ∧ (∀ a : D.M0.carrier, βs (PY.copy t a) = PR'.copy t a) ∧
          (∀ x : (C.vertex t).carrier, βs (i.onVertex t x) = r.onVertex t (b.onFace t ht x)) ∧
          ∀ t' (ht' : t' ⊂ t) (y : (Y.vertex t').carrier),
            βs (Y.le ht'.subset y) = R'.le ht'.subset
              (G t' (hne ht') (lt_of_lt_of_le (Finset.card_lt_card ht') hle) y) := by
        intro t ht hle
        exact hface μ hμ hlift PC PY PR PR' hC hY hR hR' i hi hiQ r hr hrQ b hb t ht
          (fun t' ht' => G t' (hne ht') (lt_of_lt_of_le (Finset.card_lt_card ht') hle))
          (fun t' ht' => strong_of_equiv K _ (Y.inK t'))
          (fun t' ht' a => hGp _ _ _ a) (fun t' ht' htu x => hGe _ _ _ x)
          (fun t₁ t₂ h₁ h₂ h₁₂ y => hGc _ _ _ _ _ _ h₁₂ y)
      let G' : ∀ t : Finset (Fin m), t ≠ Finset.univ → t.card < n + 1 →
          (Y.vertex t).carrier ≃[K.τ] (R'.vertex t).carrier := fun t ht hn =>
        if h : t.card < n then G t ht h else Classical.choose (hβ t ht (Nat.lt_succ_iff.mp hn))
      have hold : ∀ t ht hn (h : t.card < n), G' t ht hn = G t ht h := fun t ht hn h => by
        dsimp only [G']
        rw [dite_eq_left_of_eq_true (eq_true h)]
      have hnew : ∀ t ht hn (h : ¬ t.card < n),
          G' t ht hn = Classical.choose (hβ t ht (Nat.lt_succ_iff.mp hn)) := fun t ht hn h => by
        dsimp only [G']
        rw [dite_eq_right_of_eq_false (eq_false h)]
      refine ⟨G', fun t ht hn a => ?_, fun t ht hn x => ?_, fun t t' ht ht' hn hn' htt y => ?_⟩
      · by_cases h : t.card < n
        · rw [hold t ht hn h]; exact hGp _ _ _ a
        · rw [hnew t ht hn h]; exact (Classical.choose_spec (hβ t ht (Nat.lt_succ_iff.mp hn))).2.1 a
      · by_cases h : t.card < n
        · rw [hold t ht hn h]; exact hGe _ _ _ x
        · rw [hnew t ht hn h]; exact (Classical.choose_spec (hβ t ht (Nat.lt_succ_iff.mp
          hn))).2.2.1 x
      · by_cases h' : t'.card < n
        · have h : t.card < n := lt_of_le_of_lt (Finset.card_le_card htt) h'
          rw [hold t' ht' hn' h', hold t ht hn h]
          exact hGc _ _ _ _ _ _ htt y
        · by_cases h : t.card < n
          · have hss : t ⊂ t' := by
              refine Finset.ssubset_iff_subset_ne.2 ⟨htt, fun e => h' (e ▸ h)⟩
            rw [hnew t' ht' hn' h', hold t ht hn h]
            exact (Classical.choose_spec (hβ t' ht' (Nat.lt_succ_iff.mp hn'))).2.2.2 t hss y
          · have hc : t'.card ≤ t.card := by omega
            obtain rfl : t = t' := Finset.eq_of_subset_of_card_le htt hc
            rw [Y.le_refl, R'.le_refl]
            rfl
  obtain ⟨G, hGp, hGe, hGc⟩ := hstage (m + 1)
  have hlt : ∀ t : Finset (Fin m), t.card < m + 1 := fun t =>
    Nat.lt_succ_of_le ((Finset.card_le_univ t).trans_eq (Fintype.card_fin m))
  refine ⟨{ onFace := fun t ht => G t ht (hlt t)
            onFace_strong := fun t ht => strong_of_equiv K _ (Y.inK t)
            comm := fun t t' ht ht' htt => by
              ext y
              exact hGc _ _ _ _ _ _ htt y }, fun t ht a => hGp _ _ _ a, fun t ht x => hGe _ _ _ x⟩

end
end AEC
