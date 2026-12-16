/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
module

public import LeanPool.SecantChordality.Cycle
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pigeonhole

/-! # Complement colorings, independent-set galleries, and the odd-cycle endgame -/

@[expose] public section

namespace ChoeJung2502

/-! ### Proper Complement Colorings via Total Maps -/

/-- A total map `c : Fin n → Fin k` properly colors the complement of `G` on `S`. -/
def IsProperOn {n k : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (c : Fin n → Fin k) : Prop :=
  ∀ ⦃u v : Fin n⦄, u ∈ S → v ∈ S → u ≠ v → ¬ G.Adj u v → c u ≠ c v

private theorem IsProperOn.mono {n k : ℕ} {G : SimpleGraph (Fin n)}
    {S S' : Finset (Fin n)} {c : Fin n → Fin k} (hsub : S' ⊆ S)
    (hc : IsProperOn G S c) : IsProperOn G S' c :=
  fun _ _ hu hv ↦ hc (hsub hu) (hsub hv)

private theorem mem_biUnion_univ_aux {α β : Type} [Fintype α] [DecidableEq β]
    {f : α → Finset β} {x : β} (h : x ∈ Finset.biUnion Finset.univ f) :
    ∃ i : α, x ∈ f i := by
  rcases Finset.mem_biUnion.mp h with ⟨i, _, hi⟩
  exact ⟨i, hi⟩

private theorem cliqueCoverable_iff_isProperOn {n k : ℕ} (hk : 1 ≤ k)
    (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    IsCliqueCoverable G k S ↔ ∃ c : Fin n → Fin k, IsProperOn G S c := by
  constructor
  · rintro ⟨f, hf, hS⟩
    have hex : ∀ x : Fin n, x ∈ S → ∃ i : Fin k, x ∈ f i := fun x hx ↦
      mem_biUnion_univ_aux (hS ▸ hx)
    let c : Fin n → Fin k := fun x ↦
      if hx : x ∈ S then Classical.choose (hex x hx) else ⟨0, hk⟩
    refine ⟨c, ?_⟩
    intro u v hu hv huv hna heq
    have hcu : c u = Classical.choose (hex u hu) := by simp only [c, hu, ↓reduceDIte]
    have hcv : c v = Classical.choose (hex v hv) := by simp only [c, hv, ↓reduceDIte]
    rw [hcu, hcv] at heq
    have hfu : u ∈ f (Classical.choose (hex u hu)) := Classical.choose_spec (hex u hu)
    have hfv : v ∈ f (Classical.choose (hex u hu)) := by
      rw [heq]
      exact Classical.choose_spec (hex v hv)
    exact hna (hf _ hfu hfv huv)
  · rintro ⟨c, hc⟩
    let f : Fin k → Finset (Fin n) := fun i ↦ S.filter (fun x ↦ c x = i)
    refine ⟨f, ?_, ?_⟩
    · intro i u v hu hv huv
      have huS : u ∈ S := (Finset.mem_filter.mp hu).1
      have hvS : v ∈ S := (Finset.mem_filter.mp hv).1
      have hcu : c u = i := (Finset.mem_filter.mp hu).2
      have hcv : c v = i := (Finset.mem_filter.mp hv).2
      by_contra hna
      exact hc huS hvS huv hna (hcu.trans hcv.symm)
    · ext x
      simp only [f, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · intro hx
        exact ⟨c x, hx, rfl⟩
      · rintro ⟨_, hx, _⟩
        exact hx

/-! ### Lemma 2: Gallery Existence from `IsFq2Free` -/

/-- Inductive gallery of `(q + 1)`-independent sets of `G`, each containing `I` and contained
in `M`, moving by steps of intersection size `q`. -/
inductive GalleryIn {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ)
    (I M : Finset (Fin n)) : Finset (Fin n) → Finset (Fin n) → Prop where
  | refl {A : Finset (Fin n)} :
      A.card = q + 1 → IsIndepSet G A → I ⊆ A → A ⊆ M → GalleryIn G q I M A A
  | adj {A B : Finset (Fin n)} :
      A.card = q + 1 → IsIndepSet G A → B.card = q + 1 → IsIndepSet G B →
      I ⊆ A → A ⊆ M → I ⊆ B → B ⊆ M → (A ∩ B).card = q → GalleryIn G q I M A B
  | trans {A B C : Finset (Fin n)} :
      GalleryIn G q I M A B → GalleryIn G q I M B C → GalleryIn G q I M A C

private theorem GalleryIn.mono {n q : ℕ} {G : SimpleGraph (Fin n)}
    {I I' M M' A B : Finset (Fin n)} (hI : I' ⊆ I) (hM : M ⊆ M')
    (h : GalleryIn G q I M A B) : GalleryIn G q I' M' A B := by
  induction h with
  | refl hAc hAi hIA hAM =>
    exact GalleryIn.refl hAc hAi (hI.trans hIA) (hAM.trans hM)
  | adj hAc hAi hBc hBi hIA hAM hIB hBM hcard =>
    exact GalleryIn.adj hAc hAi hBc hBi (hI.trans hIA) (hAM.trans hM)
      (hI.trans hIB) (hBM.trans hM) hcard
  | trans _ _ ih1 ih2 =>
    exact GalleryIn.trans ih1 ih2

private theorem gallery_exists_aux {n q : ℕ} (hq : 1 ≤ q) (G : SimpleGraph (Fin n))
    (hfq2 : IsFq2Free G q) :
    ∀ (d : ℕ) {A B : Finset (Fin n)},
      A.card = q + 1 → IsIndepSet G A →
      B.card = q + 1 → IsIndepSet G B →
      (q + 1) - (A ∩ B).card ≤ d →
      GalleryIn G q (A ∩ B) (A ∪ B) A B
  | 0, A, B, hAc, hAi, hBc, _, hle => by
    have hAB_ge : q + 1 ≤ (A ∩ B).card := by omega
    have hIA : A ∩ B = A := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have hIB : A ∩ B = B := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    have hAB : A = B := hIA.symm.trans hIB
    subst hAB
    exact GalleryIn.refl hAc hAi Finset.inter_subset_left Finset.subset_union_left
  | d + 1, A, B, hAc, hAi, hBc, hBi, hle => by
    by_cases hle_d : (q + 1) - (A ∩ B).card ≤ d
    · exact gallery_exists_aux hq G hfq2 d hAc hAi hBc hBi hle_d
    · have hinter_le : (A ∩ B).card ≤ q + 1 := by
        have := Finset.card_le_card (Finset.inter_subset_left : A ∩ B ⊆ A)
        omega
      by_cases hd0 : d = 0
      · have hcard_q : (A ∩ B).card = q := by omega
        exact GalleryIn.adj hAc hAi hBc hBi
          Finset.inter_subset_left Finset.subset_union_left
          Finset.inter_subset_right Finset.subset_union_right hcard_q
      · let I : Finset (Fin n) := A ∩ B
        have hI_le : I.card ≤ q - 1 := by
          dsimp only [I]
          omega
        let j : ℕ := q - I.card
        have hj1 : 1 ≤ j := by omega
        have hjq : j ≤ q := Nat.sub_le q I.card
        have hIcard : I.card = q - j := by omega
        let U : Finset (Fin n) := A \ I
        let W : Finset (Fin n) := B \ I
        let S : Finset (Fin n) := U ∪ W
        let T : Finset (Fin n) := S ∪ I
        have hdisjUW : Disjoint U W := by
          refine Finset.disjoint_left.mpr ?_
          intro x hxU hxW
          have hxA : x ∈ A := (Finset.mem_sdiff.mp hxU).1
          have hxB : x ∈ B := (Finset.mem_sdiff.mp hxW).1
          exact (Finset.mem_sdiff.mp hxU).2 (Finset.mem_inter.mpr ⟨hxA, hxB⟩)
        have hdisjSI : Disjoint S I :=
          Finset.disjoint_union_left.mpr ⟨Finset.sdiff_disjoint, Finset.sdiff_disjoint⟩
        have hUI : U ∪ I = A := Finset.sdiff_union_of_subset Finset.inter_subset_left
        have hWI : W ∪ I = B := Finset.sdiff_union_of_subset Finset.inter_subset_right
        have hUcard : U.card = j + 1 := by
          have hc : (U ∪ I).card = U.card + I.card :=
            Finset.card_union_of_disjoint Finset.sdiff_disjoint
          rw [hUI, hAc, hIcard] at hc
          omega
        have hWcard : W.card = j + 1 := by
          have hc : (W ∪ I).card = W.card + I.card :=
            Finset.card_union_of_disjoint Finset.sdiff_disjoint
          rw [hWI, hBc, hIcard] at hc
          omega
        have hUind : IsIndepSet G U := fun _ _ ha hb ↦
          hAi (Finset.sdiff_subset ha) (Finset.sdiff_subset hb)
        have hWind : IsIndepSet G W := fun _ _ ha hb ↦
          hBi (Finset.sdiff_subset ha) (Finset.sdiff_subset hb)
        have hIind : IsIndepSet G I := fun _ _ ha hb ↦
          hAi (Finset.inter_subset_left ha) (Finset.inter_subset_left hb)
        have hnoCross : ∀ ⦃s x : Fin n⦄, s ∈ S → x ∈ I → ¬ G.Adj s x := by
          intro s x hs hx
          rcases Finset.mem_union.mp hs with hsU | hsW
          · exact hAi (Finset.sdiff_subset hsU) (Finset.inter_subset_left hx)
          · exact hBi (Finset.sdiff_subset hsW) (Finset.inter_subset_right hx)
        have hTAB : T = A ∪ B := by
          ext x
          simp only [T, S, U, W, I, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
          constructor
          · rintro ((⟨hxA, _⟩ | ⟨hxB, _⟩) | ⟨hxA, _⟩)
            · exact Or.inl hxA
            · exact Or.inr hxB
            · exact Or.inl hxA
          · rintro (hxA | hxB)
            · by_cases hxB : x ∈ B
              · exact Or.inr ⟨hxA, hxB⟩
              · exact Or.inl (Or.inl ⟨hxA, fun h ↦ hxB h.2⟩)
            · by_cases hxA : x ∈ A
              · exact Or.inr ⟨hxA, hxB⟩
              · exact Or.inl (Or.inr ⟨hxB, fun h ↦ hxA h.1⟩)
        have hnotEBW : ¬ IsElemBipartiteWith G j U W := by
          intro hebw
          exact hfq2 T ⟨j, S, I, hj1, hjq, hdisjSI, rfl, ⟨U, W, rfl, hebw⟩,
            hIcard, hIind, hnoCross⟩
        have hexU' : ∃ U' : Finset (Fin n), U'.Nonempty ∧ U' ⊂ U ∧
            ∀ N : Finset (Fin n), N ⊆ W →
              (∀ w ∈ N, ∃ u ∈ U', G.Adj u w) → ¬ (U'.card < N.card) := by
          by_contra hall
          apply hnotEBW
          refine ⟨hdisjUW, hUcard, hWcard, hUind, hWind, ?_⟩
          intro U' hne hss
          by_contra hnoN
          apply hall
          refine ⟨U', hne, hss, ?_⟩
          intro N hNW hNadj hlt
          exact hnoN ⟨N, hNW, hNadj, hlt⟩
        rcases hexU' with ⟨U', hU'ne, hU'ss, hnoN⟩
        let N : Finset (Fin n) :=
          @Finset.filter (Fin n) (fun w ↦ ∃ u ∈ U', G.Adj u w) (Classical.decPred _) W
        let Wbad : Finset (Fin n) := W \ N
        have hNsub : N ⊆ W := @Finset.filter_subset _ _ (Classical.decPred _) W
        have hNadj : ∀ w ∈ N, ∃ u ∈ U', G.Adj u w := fun w hw ↦
          (@Finset.mem_filter _ _ (Classical.decPred _) W w).mp hw |>.2
        have hNle : N.card ≤ U'.card := Nat.not_lt.mp (hnoN N hNsub hNadj)
        have hNW_sum : N.card + Wbad.card = j + 1 := by
          have hd : Disjoint N Wbad := Finset.disjoint_sdiff
          have hu : N ∪ Wbad = W := Finset.union_sdiff_of_subset hNsub
          have hc : (N ∪ Wbad).card = N.card + Wbad.card := Finset.card_union_of_disjoint hd
          rw [hu, hWcard] at hc
          exact hc.symm
        have hU'lt : U'.card < j + 1 := by
          have := Finset.card_lt_card hU'ss
          omega
        have hge_cand : j + 1 ≤ (U' ∪ Wbad).card := by
          have hd : Disjoint U' Wbad := Disjoint.mono hU'ss.1 Finset.sdiff_subset hdisjUW
          have hc : (U' ∪ Wbad).card = U'.card + Wbad.card := Finset.card_union_of_disjoint hd
          omega
        rcases Finset.exists_subsuperset_card_eq Finset.subset_union_left
          (Nat.le_of_lt hU'lt) hge_cand with ⟨K₀, hU'K₀, hK₀sub, hK₀card⟩
        have hK₀ind : IsIndepSet G K₀ := by
          intro a b ha hb hadj
          rcases Finset.mem_union.mp (hK₀sub ha) with haU' | haWb
          · rcases Finset.mem_union.mp (hK₀sub hb) with hbU' | hbWb
            · exact hUind (hU'ss.1 haU') (hU'ss.1 hbU') hadj
            · have hbW : b ∈ W := (Finset.mem_sdiff.mp hbWb).1
              have hbN : b ∉ N := (Finset.mem_sdiff.mp hbWb).2
              exact hbN ((@Finset.mem_filter _ _ (Classical.decPred _) W b).mpr
                ⟨hbW, a, haU', hadj⟩)
          · rcases Finset.mem_union.mp (hK₀sub hb) with hbU' | hbWb
            · have haW : a ∈ W := (Finset.mem_sdiff.mp haWb).1
              have haN : a ∉ N := (Finset.mem_sdiff.mp haWb).2
              exact haN ((@Finset.mem_filter _ _ (Classical.decPred _) W a).mpr
                ⟨haW, b, hbU', G.adj_symm hadj⟩)
            · exact hWind (Finset.sdiff_subset haWb) (Finset.sdiff_subset hbWb) hadj
        have hK₀S : K₀ ⊆ S :=
          hK₀sub.trans (Finset.union_subset_union hU'ss.1 Finset.sdiff_subset)
        let C : Finset (Fin n) := K₀ ∪ I
        have hdisjK₀I : Disjoint K₀ I := Disjoint.mono_left hK₀S hdisjSI
        have hCc : C.card = q + 1 := by
          have hc : (K₀ ∪ I).card = K₀.card + I.card := Finset.card_union_of_disjoint hdisjK₀I
          dsimp only [C]
          rw [hc, hK₀card, hIcard]
          omega
        have hCi : IsIndepSet G C := by
          intro a b ha hb hadj
          rcases Finset.mem_union.mp ha with haK | haI
          · rcases Finset.mem_union.mp hb with hbK | hbI
            · exact hK₀ind haK hbK hadj
            · exact hnoCross (hK₀S haK) hbI hadj
          · rcases Finset.mem_union.mp hb with hbK | hbI
            · exact hnoCross (hK₀S hbK) haI (G.adj_symm hadj)
            · exact hIind haI hbI hadj
        have hIC : I ⊆ C := Finset.subset_union_right
        have hCAB : C ⊆ A ∪ B := by
          rw [← hTAB]
          exact Finset.union_subset_union_left hK₀S
        -- Strict progress on `A ∩ C`
        rcases hU'ne with ⟨u₀, hu₀U'⟩
        have hu₀U : u₀ ∈ U := hU'ss.1 hu₀U'
        have hu₀A : u₀ ∈ A := (Finset.mem_sdiff.mp hu₀U).1
        have hu₀notI : u₀ ∉ I := (Finset.mem_sdiff.mp hu₀U).2
        have hu₀C : u₀ ∈ C := Finset.mem_union_left I (hU'K₀ hu₀U')
        have hinsAC : insert u₀ I ⊆ A ∩ C := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxI
          · exact Finset.mem_inter.mpr ⟨hu₀A, hu₀C⟩
          · exact Finset.mem_inter.mpr ⟨Finset.inter_subset_left hxI, hIC hxI⟩
        have hAC_gt : I.card + 1 ≤ (A ∩ C).card := by
          have hc := Finset.card_le_card hinsAC
          rw [Finset.card_insert_of_notMem hu₀notI] at hc
          exact hc
        -- Strict progress on `C ∩ B`
        have hnotK₀U' : ¬ (K₀ ⊆ U') := by
          intro hsub
          have hc := Finset.card_le_card hsub
          omega
        rcases Finset.not_subset.mp hnotK₀U' with ⟨w₀, hw₀K₀, hw₀notU'⟩
        have hw₀Wb : w₀ ∈ Wbad := by
          rcases Finset.mem_union.mp (hK₀sub hw₀K₀) with hwU' | hwWb
          · exact False.elim (hw₀notU' hwU')
          · exact hwWb
        have hw₀W : w₀ ∈ W := Finset.sdiff_subset hw₀Wb
        have hw₀B : w₀ ∈ B := (Finset.mem_sdiff.mp hw₀W).1
        have hw₀notI : w₀ ∉ I := (Finset.mem_sdiff.mp hw₀W).2
        have hw₀C : w₀ ∈ C := Finset.mem_union_left I hw₀K₀
        have hinsCB : insert w₀ I ⊆ C ∩ B := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxI
          · exact Finset.mem_inter.mpr ⟨hw₀C, hw₀B⟩
          · exact Finset.mem_inter.mpr ⟨hIC hxI, Finset.inter_subset_right hxI⟩
        have hCB_gt : I.card + 1 ≤ (C ∩ B).card := by
          have hc := Finset.card_le_card hinsCB
          rw [Finset.card_insert_of_notMem hw₀notI] at hc
          exact hc
        have hdAC : (q + 1) - (A ∩ C).card ≤ d := by
          dsimp only [I] at hAC_gt
          omega
        have hdCB : (q + 1) - (C ∩ B).card ≤ d := by
          dsimp only [I] at hCB_gt
          omega
        have gAC := gallery_exists_aux hq G hfq2 d hAc hAi hCc hCi hdAC
        have gCB := gallery_exists_aux hq G hfq2 d hCc hCi hBc hBi hdCB
        have gAC' : GalleryIn G q (A ∩ B) (A ∪ B) A C :=
          gAC.mono (Finset.subset_inter Finset.inter_subset_left hIC)
            (Finset.union_subset Finset.subset_union_left hCAB)
        have gCB' : GalleryIn G q (A ∩ B) (A ∪ B) C B :=
          gCB.mono (Finset.subset_inter hIC Finset.inter_subset_right)
            (Finset.union_subset hCAB Finset.subset_union_right)
        exact GalleryIn.trans gAC' gCB'

theorem gallery_exists {n q : ℕ} (hq : 1 ≤ q) (G : SimpleGraph (Fin n))
    (hfq2 : IsFq2Free G q) {A B : Finset (Fin n)}
    (hAc : A.card = q + 1) (hAi : IsIndepSet G A)
    (hBc : B.card = q + 1) (hBi : IsIndepSet G B) :
    GalleryIn G q (A ∩ B) (A ∪ B) A B :=
  gallery_exists_aux hq G hfq2 ((q + 1) - (A ∩ B).card) hAc hAi hBc hBi (le_refl _)

/-! ### Lemma 3: Gallery Step Forcing, Uniqueness, and Permutation Normalization -/

private theorem indep_injOn_and_image_univ {n k : ℕ} {G : SimpleGraph (Fin n)}
    {S D : Finset (Fin n)} {c : Fin n → Fin k}
    (hc : IsProperOn G S c) (hDS : D ⊆ S) (hDc : D.card = k) (hDi : IsIndepSet G D) :
    Set.InjOn c (D : Set (Fin n)) ∧ D.image c = Finset.univ := by
  have hinj : Set.InjOn c (D : Set (Fin n)) := by
    intro x hx y hy heq
    by_contra hxy
    exact hc (hDS hx) (hDS hy) hxy (hDi hx hy) heq
  refine ⟨hinj, ?_⟩
  apply Finset.eq_univ_of_card
  rw [Finset.card_image_of_injOn hinj, hDc, Fintype.card_fin]

private theorem step_color_eq {n q : ℕ} {G : SimpleGraph (Fin n)}
    {S D D' : Finset (Fin n)} {c : Fin n → Fin (q + 1)}
    (hc : IsProperOn G S c)
    (hDS : D ⊆ S) (hDc : D.card = q + 1) (hDi : IsIndepSet G D)
    (hD'S : D' ⊆ S) (hD'c : D'.card = q + 1) (hD'i : IsIndepSet G D')
    (hinter : (D ∩ D').card = q)
    {u w : Fin n} (huD : u ∈ D) (huNot : u ∉ D ∩ D')
    (hwD' : w ∈ D') (hwNot : w ∉ D ∩ D') :
    c u = c w := by
  let Q : Finset (Fin n) := D ∩ D'
  have hQD : Q ⊆ D := Finset.inter_subset_left
  have hD_eq : D = insert u Q := by
    have hsub : insert u Q ⊆ D := Finset.insert_subset huD hQD
    apply (Finset.eq_of_subset_of_card_le hsub ?_).symm
    rw [Finset.card_insert_of_notMem huNot]
    omega
  rcases indep_injOn_and_image_univ hc hDS hDc hDi with ⟨_, himgD⟩
  rcases indep_injOn_and_image_univ hc hD'S hD'c hD'i with ⟨hinjD', _⟩
  have hcw_not_Q : c w ∉ Q.image c := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨z, hzQ, hcz⟩
    have hzD' : z ∈ D' := Finset.inter_subset_right hzQ
    have hzw : z = w := hinjD' hzD' hwD' hcz
    exact hwNot (hzw ▸ hzQ)
  have hcw_mem : c w ∈ D.image c := by
    rw [himgD]
    exact Finset.mem_univ (c w)
  rw [hD_eq, Finset.image_insert] at hcw_mem
  rcases Finset.mem_insert.mp hcw_mem with hcw_eq | hcwQ
  · exact hcw_eq.symm
  · exact False.elim (hcw_not_Q hcwQ)

private theorem step_agree_forcing {n q : ℕ} {G : SimpleGraph (Fin n)}
    {S D D' : Finset (Fin n)} {c c' : Fin n → Fin (q + 1)}
    (hc : IsProperOn G S c) (hc' : IsProperOn G S c')
    (hDS : D ⊆ S) (hDc : D.card = q + 1) (hDi : IsIndepSet G D)
    (hD'S : D' ⊆ S) (hD'c : D'.card = q + 1) (hD'i : IsIndepSet G D')
    (hinter : (D ∩ D').card = q)
    (hagree : ∀ x ∈ D, c x = c' x) :
    ∀ x ∈ D', c x = c' x := by
  have hex_u : ∃ u ∈ D, u ∉ D ∩ D' := by
    by_contra hall
    have hsub : D ⊆ D ∩ D' := by
      intro u hu
      by_contra hnot
      exact hall ⟨u, hu, hnot⟩
    have := Finset.card_le_card hsub
    omega
  rcases hex_u with ⟨u, huD, huNot⟩
  intro x hxD'
  by_cases hxQ : x ∈ D ∩ D'
  · exact hagree x (Finset.inter_subset_left hxQ)
  · have h1 : c u = c x :=
      step_color_eq hc hDS hDc hDi hD'S hD'c hD'i hinter huD huNot hxD' hxQ
    have h2 : c' u = c' x :=
      step_color_eq hc' hDS hDc hDi hD'S hD'c hD'i hinter huD huNot hxD' hxQ
    exact h1.symm.trans ((hagree u huD).trans h2)

private theorem gallery_unique {n q : ℕ} {G : SimpleGraph (Fin n)}
    {S I M A B : Finset (Fin n)} {c c' : Fin n → Fin (q + 1)}
    (hc : IsProperOn G S c) (hc' : IsProperOn G S c') (hMS : M ⊆ S)
    (hgal : GalleryIn G q I M A B)
    (hagree : ∀ x ∈ A, c x = c' x) :
    ∀ x ∈ B, c x = c' x := by
  induction hgal with
  | refl _ _ _ _ => exact hagree
  | adj hAc hAi hBc hBi _ hAM _ hBM hcard =>
    exact step_agree_forcing hc hc' (hAM.trans hMS) hAc hAi (hBM.trans hMS) hBc hBi hcard hagree
  | trans _ _ ih1 ih2 =>
    exact ih2 (ih1 hagree)

private theorem normalize_proper_on {n q : ℕ} {G : SimpleGraph (Fin n)}
    {S D₀ : Finset (Fin n)} {φ β : Fin n → Fin (q + 1)}
    (hφ : IsProperOn G S φ) (hD₀S : D₀ ⊆ S) (hD₀c : D₀.card = q + 1) (hD₀i : IsIndepSet G D₀)
    (hβ : Set.InjOn β (D₀ : Set (Fin n))) :
    ∃ φ' : Fin n → Fin (q + 1), IsProperOn G S φ' ∧ ∀ x ∈ D₀, φ' x = β x := by
  rcases indep_injOn_and_image_univ hφ hD₀S hD₀c hD₀i with ⟨hinjφ, himgφ⟩
  have hex : ∀ r : Fin (q + 1), ∃ x ∈ D₀, φ x = r := by
    intro r
    have hr : r ∈ D₀.image φ := by rw [himgφ]; exact Finset.mem_univ r
    exact Finset.mem_image.mp hr
  let inv : Fin (q + 1) → Fin n := fun r ↦ Classical.choose (hex r)
  have hinv_mem : ∀ r : Fin (q + 1), inv r ∈ D₀ := fun r ↦
    (Classical.choose_spec (hex r)).1
  have hinv_eq : ∀ r : Fin (q + 1), φ (inv r) = r := fun r ↦
    (Classical.choose_spec (hex r)).2
  let σ : Fin (q + 1) → Fin (q + 1) := fun r ↦ β (inv r)
  have hσ_inj : Function.Injective σ := by
    intro r₁ r₂ heq
    have hinv12 : inv r₁ = inv r₂ := hβ (hinv_mem r₁) (hinv_mem r₂) heq
    rw [← hinv_eq r₁, ← hinv_eq r₂, hinv12]
  refine ⟨fun x ↦ σ (φ x), ?_, ?_⟩
  · intro u v hu hv huv hna heq
    exact hφ hu hv huv hna (hσ_inj heq)
  · intro x hx
    have hinv_φx : inv (φ x) = x := hinjφ (hinv_mem (φ x)) hx (hinv_eq (φ x))
    change β (inv (φ x)) = β x
    rw [hinv_φx]

/-! ### Lemma 5: Unified Gallery Monodromy Lemma -/

private theorem ssubset_univ_of_card_lt {n : ℕ} {S : Finset (Fin n)} (hlt : S.card < n) :
    S ⊂ Finset.univ := by
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ S, ?_⟩
  intro heq
  rw [heq, Finset.card_univ, Fintype.card_fin] at hlt
  exact Nat.lt_irrefl n hlt

private theorem exists_proper_extending {n q : ℕ} {G : SimpleGraph (Fin n)}
    (hcrit : InducesFq1 G (q + 1) Finset.univ)
    {S D₀ : Finset (Fin n)} {β : Fin n → Fin (q + 1)}
    (hS : S ⊂ Finset.univ) (hD₀S : D₀ ⊆ S)
    (hD₀c : D₀.card = q + 1) (hD₀i : IsIndepSet G D₀)
    (hβ : Set.InjOn β (D₀ : Set (Fin n))) :
    ∃ φ : Fin n → Fin (q + 1), IsProperOn G S φ ∧ ∀ x ∈ D₀, φ x = β x := by
  have hcov : IsCliqueCoverable G (q + 1) S := hcrit.2.2 hS
  rcases (cliqueCoverable_iff_isProperOn (by omega : 1 ≤ q + 1) G S).mp hcov with ⟨φ₀, hφ₀⟩
  exact normalize_proper_on hφ₀ hD₀S hD₀c hD₀i hβ

theorem monodromy_spanning_step {n q : ℕ} (hq : 1 ≤ q) (G : SimpleGraph (Fin n))
    (hfq2 : IsFq2Free G q)
    (hcrit : InducesFq1 G (q + 1) Finset.univ)
    (hmem : ∀ x : Fin n, ∃ K : Finset (Fin n), x ∈ K ∧ K.card = q + 1 ∧ IsIndepSet G K)
    (hcard : 2 * q + 3 ≤ n)
    {A : Finset (Fin n)} (hAc : A.card = q + 1) (hAi : IsIndepSet G A) :
    ∃ D D' : Finset (Fin n),
      D.card = q + 1 ∧ IsIndepSet G D ∧
      D'.card = q + 1 ∧ IsIndepSet G D' ∧
      (D ∩ D').card = q ∧ A ∪ D ∪ D' = Finset.univ := by
  by_contra hno
  have hall_ss : ∀ D D' : Finset (Fin n),
      D.card = q + 1 → IsIndepSet G D →
      D'.card = q + 1 → IsIndepSet G D' →
      (D ∩ D').card = q → A ∪ D ∪ D' ⊂ Finset.univ := by
    intro D D' hDc hDi hD'c hD'i hinter
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, ?_⟩
    intro heq
    exact hno ⟨D, D', hDc, hDi, hD'c, hD'i, hinter, heq⟩
  -- Fix base bijection `cA` on `A`
  have hA_ss : A ⊂ Finset.univ := ssubset_univ_of_card_lt (by omega)
  rcases (cliqueCoverable_iff_isProperOn (by omega : 1 ≤ q + 1) G A).mp (hcrit.2.2 hA_ss) with
    ⟨cA, hcA_prop⟩
  have hcA_inj : Set.InjOn cA (A : Set (Fin n)) :=
    (indep_injOn_and_image_univ hcA_prop (Finset.Subset.refl A) hAc hAi).1
  -- Step 1: Local gallery coloring `cAB B` for every `(q+1)`-indep `B`
  have hexB : ∀ (B : Finset (Fin n)), B.card = q + 1 ∧ IsIndepSet G B →
      ∃ φ : Fin n → Fin (q + 1), IsProperOn G (A ∪ B) φ ∧ ∀ x ∈ A, φ x = cA x := by
    intro B ⟨hBc, _⟩
    have hAB_lt : (A ∪ B).card < n := by
      have hle := Finset.card_union_le A B
      omega
    exact exists_proper_extending hcrit (ssubset_univ_of_card_lt hAB_lt)
      Finset.subset_union_left hAc hAi hcA_inj
  let cAB : Finset (Fin n) → Fin n → Fin (q + 1) := fun B ↦
    @dite _ (B.card = q + 1 ∧ IsIndepSet G B) (Classical.propDecidable _)
      (fun hB ↦ Classical.choose (hexB B hB))
      (fun _ ↦ fun _ ↦ ⟨0, Nat.zero_lt_succ q⟩)
  have hcAB_spec : ∀ {B : Finset (Fin n)}, B.card = q + 1 → IsIndepSet G B →
      IsProperOn G (A ∪ B) (cAB B) ∧ ∀ x ∈ A, cAB B x = cA x := by
    intro B hBc hBi
    have hB : B.card = q + 1 ∧ IsIndepSet G B := ⟨hBc, hBi⟩
    have heq : cAB B = Classical.choose (hexB B hB) := by
      dsimp only [cAB]
      exact @dite_eq_left_of_eq_true _ _ (Classical.propDecidable _) _ _ (eq_true hB)
    rw [heq]
    exact Classical.choose_spec (hexB B hB)
  have hcAB_unique : ∀ {B : Finset (Fin n)} {ψ : Fin n → Fin (q + 1)},
      B.card = q + 1 → IsIndepSet G B →
      IsProperOn G (A ∪ B) ψ → (∀ x ∈ A, ψ x = cA x) →
      ∀ z ∈ B, ψ z = cAB B z := by
    intro B ψ hBc hBi hψ hψA
    rcases hcAB_spec hBc hBi with ⟨hcAB_p, hcAB_A⟩
    have hgal := gallery_exists hq G hfq2 hAc hAi hBc hBi
    exact gallery_unique hψ hcAB_p (Finset.Subset.refl (A ∪ B)) hgal
      (fun x hx ↦ (hψA x hx).trans (hcAB_A x hx).symm)
  -- Step 2: Adjacent-step compatibility (`M-inter` and `M-swap`)
  have hM_step : ∀ {D D' : Finset (Fin n)},
      D.card = q + 1 → IsIndepSet G D →
      D'.card = q + 1 → IsIndepSet G D' →
      (D ∩ D').card = q →
      (∀ z ∈ D ∩ D', cAB D z = cAB D' z) ∧
      (∀ u ∈ D, u ∉ D ∩ D' → ∀ w ∈ D', w ∉ D ∩ D' → cAB D u = cAB D' w) := by
    intro D D' hDc hDi hD'c hD'i hinter
    have hS_ss : A ∪ D ∪ D' ⊂ Finset.univ := hall_ss D D' hDc hDi hD'c hD'i hinter
    have hAS : A ⊆ A ∪ D ∪ D' :=
      Finset.subset_union_left.trans Finset.subset_union_left
    rcases exists_proper_extending hcrit hS_ss hAS hAc hAi hcA_inj with ⟨Φ, hΦ, hΦA⟩
    have hΦD : ∀ z ∈ D, Φ z = cAB D z :=
      hcAB_unique hDc hDi (hΦ.mono Finset.subset_union_left) hΦA
    have hAD'_sub : A ∪ D' ⊆ A ∪ D ∪ D' :=
      Finset.union_subset hAS Finset.subset_union_right
    have hΦD' : ∀ z ∈ D', Φ z = cAB D' z :=
      hcAB_unique hD'c hD'i (hΦ.mono hAD'_sub) hΦA
    refine ⟨?_, ?_⟩
    · intro z hz
      exact (hΦD z (Finset.inter_subset_left hz)).symm.trans
        (hΦD' z (Finset.inter_subset_right hz))
    · intro u huD huNot w hwD' hwNot
      have hDS : D ⊆ A ∪ D ∪ D' :=
        Finset.subset_union_right.trans Finset.subset_union_left
      have hD'S : D' ⊆ A ∪ D ∪ D' := Finset.subset_union_right
      have hΦuw : Φ u = Φ w :=
        step_color_eq hΦ hDS hDc hDi hD'S hD'c hD'i hinter huD huNot hwD' hwNot
      exact (hΦD u huD).symm.trans (hΦuw.trans (hΦD' w hwD'))
  -- Step 3: Well-defined global map `c₀`
  have hcAB_inter_gal : ∀ {I M B B' : Finset (Fin n)} {x : Fin n},
      GalleryIn G q I M B B' → x ∈ I → cAB B x = cAB B' x := by
    intro I M B B' x hgal hxI
    induction hgal with
    | refl _ _ _ _ => rfl
    | adj hBc hBi hB'c hB'i hIB _ hIB' _ hinter =>
      exact (hM_step hBc hBi hB'c hB'i hinter).1 x
        (Finset.mem_inter.mpr ⟨hIB hxI, hIB' hxI⟩)
    | trans _ _ ih1 ih2 =>
      exact ih1.trans ih2
  let B_of : Fin n → Finset (Fin n) := fun x ↦ Classical.choose (hmem x)
  have hB_of_mem : ∀ x : Fin n, x ∈ B_of x := fun x ↦
    (Classical.choose_spec (hmem x)).1
  have hB_of_card : ∀ x : Fin n, (B_of x).card = q + 1 := fun x ↦
    (Classical.choose_spec (hmem x)).2.1
  have hB_of_ind : ∀ x : Fin n, IsIndepSet G (B_of x) := fun x ↦
    (Classical.choose_spec (hmem x)).2.2
  let c₀ : Fin n → Fin (q + 1) := fun x ↦ cAB (B_of x) x
  have hc₀_eq : ∀ {B : Finset (Fin n)} {x : Fin n},
      B.card = q + 1 → IsIndepSet G B → x ∈ B → c₀ x = cAB B x := by
    intro B x hBc hBi hxB
    have hgal := gallery_exists hq G hfq2 (hB_of_card x) (hB_of_ind x) hBc hBi
    exact hcAB_inter_gal hgal (Finset.mem_inter.mpr ⟨hB_of_mem x, hxB⟩)
  -- Step 4: Properness of `c₀` on `Finset.univ`
  have hc₀_proper : IsProperOn G Finset.univ c₀ := by
    intro x y _ _ hxy hna
    let B₁ : Finset (Fin n) := B_of x
    let B₂ : Finset (Fin n) := B_of y
    have hB₁c : B₁.card = q + 1 := hB_of_card x
    have hB₁i : IsIndepSet G B₁ := hB_of_ind x
    have hxB₁ : x ∈ B₁ := hB_of_mem x
    have hB₂c : B₂.card = q + 1 := hB_of_card y
    have hB₂i : IsIndepSet G B₂ := hB_of_ind y
    have hyB₂ : y ∈ B₂ := hB_of_mem y
    have hB12_lt : (B₁ ∪ B₂).card < n := by
      have hle := Finset.card_union_le B₁ B₂
      omega
    have hB₁_inj : Set.InjOn (cAB B₁) (B₁ : Set (Fin n)) := by
      rcases hcAB_spec hB₁c hB₁i with ⟨hp, _⟩
      exact (indep_injOn_and_image_univ (hp.mono Finset.subset_union_right)
        (Finset.Subset.refl B₁) hB₁c hB₁i).1
    rcases exists_proper_extending hcrit (ssubset_univ_of_card_lt hB12_lt)
      Finset.subset_union_left hB₁c hB₁i hB₁_inj with ⟨ψ, hψ, hψB₁⟩
    have hgal12 := gallery_exists hq G hfq2 hB₁c hB₁i hB₂c hB₂i
    have hψ_track : ∀ {E F : Finset (Fin n)},
        GalleryIn G q (B₁ ∩ B₂) (B₁ ∪ B₂) E F →
        (∀ z ∈ E, ψ z = cAB E z) → (∀ z ∈ F, ψ z = cAB F z) := by
      intro E F hgal
      induction hgal with
      | refl _ _ _ _ => exact fun h ↦ h
      | @adj E₀ F₀ hEc hEi hFc hFi _ hEM _ hFM hinter =>
        intro hE z hzF
        by_cases hzQ : z ∈ E₀ ∩ F₀
        · have h1 : ψ z = cAB E₀ z := hE z (Finset.inter_subset_left hzQ)
          have h2 : cAB E₀ z = cAB F₀ z := (hM_step hEc hEi hFc hFi hinter).1 z hzQ
          exact h1.trans h2
        · have hex_u : ∃ u ∈ E₀, u ∉ E₀ ∩ F₀ := by
            by_contra hall
            have hsub : E₀ ⊆ E₀ ∩ F₀ := by
              intro u hu
              by_contra hnot
              exact hall ⟨u, hu, hnot⟩
            have hc := Finset.card_le_card hsub
            omega
          rcases hex_u with ⟨u, huE, huNot⟩
          have hψuw : ψ u = ψ z :=
            step_color_eq hψ hEM hEc hEi hFM hFc hFi hinter huE huNot hzF hzQ
          have hMuw : cAB E₀ u = cAB F₀ z :=
            (hM_step hEc hEi hFc hFi hinter).2 u huE huNot z hzF hzQ
          exact hψuw.symm.trans ((hE u huE).trans hMuw)
      | trans _ _ ih1 ih2 =>
        exact fun h ↦ ih2 (ih1 h)
    have hψB₂ : ∀ z ∈ B₂, ψ z = cAB B₂ z := hψ_track hgal12 hψB₁
    have hc₀x : c₀ x = ψ x := (hc₀_eq hB₁c hB₁i hxB₁).trans (hψB₁ x hxB₁).symm
    have hc₀y : c₀ y = ψ y := (hc₀_eq hB₂c hB₂i hyB₂).trans (hψB₂ y hyB₂).symm
    rw [hc₀x, hc₀y]
    exact hψ (Finset.mem_union_left B₂ hxB₁) (Finset.mem_union_right B₁ hyB₂) hxy hna
  exact hcrit.2.1
    ((cliqueCoverable_iff_isProperOn (by omega : 1 ≤ q + 1) G Finset.univ).mpr ⟨c₀, hc₀_proper⟩)

/-! ### Section 7: Endgame — `n = 2q + 3`, `2`-Regularity, and Induced `C_{2q+3}` -/

private theorem exists_unique_edge_outside_independent
    {n q : ℕ} (hq : 1 ≤ q) (G : SimpleGraph (Fin n))
    (hfq2 : IsFq2Free G q) (hcrit : InducesFq1 G (q + 1) Finset.univ)
    (hnoK : ¬ ∃ K : Finset (Fin n), K.card = q + 2 ∧ IsIndepSet G K)
    (hmem : ∀ x : Fin n, ∃ K : Finset (Fin n), x ∈ K ∧ K.card = q + 1 ∧ IsIndepSet G K)
    (hcard : 2 * q + 3 ≤ n) (hn_eq : n = 2 * q + 3)
    {A : Finset (Fin n)} (hAc : A.card = q + 1) (hAi : IsIndepSet G A) :
    ∃ a b : Fin n,
      a ∉ A ∧ b ∉ A ∧ a ≠ b ∧ G.Adj a b ∧
      (((Finset.univ \ A).erase b).card = q + 1 ∧ IsIndepSet G ((Finset.univ \ A).erase b)) ∧
      (((Finset.univ \ A).erase a).card = q + 1 ∧ IsIndepSet G ((Finset.univ \ A).erase a)) ∧
      ∀ ⦃x y : Fin n⦄, x ∉ A → y ∉ A → G.Adj x y → (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  rcases monodromy_spanning_step hq G hfq2 hcrit hmem hcard hAc hAi with
    ⟨D, D', hDc, hDi, hD'c, hD'i, hinter, hcov⟩
  have hDD_card : (D ∪ D').card = q + 2 := by
    have h := Finset.card_union_add_card_inter D D'
    omega
  have hcov_assoc : A ∪ (D ∪ D') = Finset.univ := by
    rw [← Finset.union_assoc]
    exact hcov
  have hinterA_zero : (A ∩ (D ∪ D')).card = 0 := by
    have h := Finset.card_union_add_card_inter A (D ∪ D')
    have huniv_c : (A ∪ (D ∪ D')).card = n := by
      rw [hcov_assoc, Finset.card_univ, Fintype.card_fin]
    omega
  have hdisjA : Disjoint A (D ∪ D') :=
    Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hinterA_zero)
  have hmem_DD : ∀ z : Fin n, z ∈ D ∪ D' ↔ z ∉ A := by
    intro z
    constructor
    · intro hz hA
      exact Finset.disjoint_left.mp hdisjA hA hz
    · intro hnotA
      have hz : z ∈ A ∪ (D ∪ D') := by rw [hcov_assoc]; exact Finset.mem_univ z
      rcases Finset.mem_union.mp hz with hA | hzDD
      · exact False.elim (hnotA hA)
      · exact hzDD
  let Q : Finset (Fin n) := D ∩ D'
  have hex_a : ∃ a ∈ D, a ∉ Q := by
    by_contra hall
    have hsub : D ⊆ Q := by
      intro x hx
      by_contra hn
      exact hall ⟨x, hx, hn⟩
    have hc := Finset.card_le_card hsub
    dsimp only [Q] at hc
    omega
  have hex_b : ∃ b ∈ D', b ∉ Q := by
    by_contra hall
    have hsub : D' ⊆ Q := by
      intro x hx
      by_contra hn
      exact hall ⟨x, hx, hn⟩
    have hc := Finset.card_le_card hsub
    dsimp only [Q] at hc
    omega
  rcases hex_a with ⟨a, haD, haNotQ⟩
  rcases hex_b with ⟨b, hbD', hbNotQ⟩
  have hD_eq : D = insert a Q := by
    have hsub : insert a Q ⊆ D := Finset.insert_subset haD Finset.inter_subset_left
    apply (Finset.eq_of_subset_of_card_le hsub ?_).symm
    rw [Finset.card_insert_of_notMem haNotQ]
    dsimp only [Q]
    omega
  have hD'_eq : D' = insert b Q := by
    have hsub : insert b Q ⊆ D' := Finset.insert_subset hbD' Finset.inter_subset_right
    apply (Finset.eq_of_subset_of_card_le hsub ?_).symm
    rw [Finset.card_insert_of_notMem hbNotQ]
    dsimp only [Q]
    omega
  have ha_notD' : a ∉ D' := fun h ↦ haNotQ (Finset.mem_inter.mpr ⟨haD, h⟩)
  have hb_notD : b ∉ D := fun h ↦ hbNotQ (Finset.mem_inter.mpr ⟨h, hbD'⟩)
  have hab_ne : a ≠ b := fun h ↦ ha_notD' (h ▸ hbD')
  have ha_notA : a ∉ A := (hmem_DD a).mp (Finset.mem_union_left D' haD)
  have hb_notA : b ∉ A := (hmem_DD b).mp (Finset.mem_union_right D hbD')
  have hDD_ins_a : ∀ z : Fin n, z ∈ D ∪ D' → z ≠ a → z ∈ D' := by
    intro z hz hza
    rcases Finset.mem_union.mp hz with hzD | hzD'
    · rw [hD_eq] at hzD
      rcases Finset.mem_insert.mp hzD with rfl | hzQ
      · exact False.elim (hza rfl)
      · exact Finset.inter_subset_right hzQ
    · exact hzD'
  have hDD_ins_b : ∀ z : Fin n, z ∈ D ∪ D' → z ≠ b → z ∈ D := by
    intro z hz hzb
    rcases Finset.mem_union.mp hz with hzD | hzD'
    · exact hzD
    · rw [hD'_eq] at hzD'
      rcases Finset.mem_insert.mp hzD' with rfl | hzQ
      · exact False.elim (hzb rfl)
      · exact Finset.inter_subset_left hzQ
  have herase_b : (Finset.univ \ A).erase b = D := by
    ext z
    simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and, ← hmem_DD]
    exact ⟨fun ⟨hzb, hzDD⟩ ↦ hDD_ins_b z hzDD hzb,
      fun hzD ↦ ⟨fun hzb ↦ hb_notD (hzb ▸ hzD), Finset.mem_union_left D' hzD⟩⟩
  have herase_a : (Finset.univ \ A).erase a = D' := by
    ext z
    simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and, ← hmem_DD]
    exact ⟨fun ⟨hza, hzDD⟩ ↦ hDD_ins_a z hzDD hza,
      fun hzD' ↦ ⟨fun hza ↦ ha_notD' (hza ▸ hzD'), Finset.mem_union_right D hzD'⟩⟩
  have huniq_pair : ∀ ⦃x y : Fin n⦄, x ∈ D ∪ D' → y ∈ D ∪ D' → G.Adj x y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
    intro x y hx hy hadj
    have hxy_ne : x ≠ y := G.ne_of_adj hadj
    have h_has_a : x = a ∨ y = a := by
      by_contra hna
      have hxa : x ≠ a := fun h ↦ hna (Or.inl h)
      have hya : y ≠ a := fun h ↦ hna (Or.inr h)
      exact hD'i (hDD_ins_a x hx hxa) (hDD_ins_a y hy hya) hadj
    have h_has_b : x = b ∨ y = b := by
      by_contra hnb
      have hxb : x ≠ b := fun h ↦ hnb (Or.inl h)
      have hyb : y ≠ b := fun h ↦ hnb (Or.inr h)
      exact hDi (hDD_ins_b x hx hxb) (hDD_ins_b y hy hyb) hadj
    rcases h_has_a with hxa | hya <;> rcases h_has_b with hxb | hyb
    · exact False.elim (hab_ne (hxa.symm.trans hxb))
    · exact Or.inl ⟨hxa, hyb⟩
    · exact Or.inr ⟨hxb, hya⟩
    · exact False.elim (hab_ne (hya.symm.trans hyb))
  have hadj_ab : G.Adj a b := by
    by_contra hnab
    apply hnoK
    refine ⟨D ∪ D', hDD_card, ?_⟩
    intro x y hx hy hadj
    rcases huniq_pair hx hy hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hnab hadj
    · exact hnab (G.adj_symm hadj)
  refine ⟨a, b, ha_notA, hb_notA, hab_ne, hadj_ab, ?_, ?_, ?_⟩
  · rw [herase_b]
    exact ⟨hDc, hDi⟩
  · rw [herase_a]
    exact ⟨hD'c, hD'i⟩
  · intro x y hxA hyA hadj
    exact huniq_pair ((hmem_DD x).mpr hxA) ((hmem_DD y).mpr hyA) hadj

/-- Complete Section 7 endgame: under `(H0)` + `IsFq2Free G q` + the structural properties from
Lemma 4, `G` is a connected `2`-regular graph on `n = 2q + 3` vertices, hence contains an induced
`(2q + 3)`-cycle. -/
theorem endgame_hasInducedCycle {n q : ℕ} (hq : 1 ≤ q) (G : SimpleGraph (Fin n))
    (hfq2 : IsFq2Free G q)
    (hcrit : InducesFq1 G (q + 1) Finset.univ)
    (hnoK : ¬ ∃ K : Finset (Fin n), K.card = q + 2 ∧ IsIndepSet G K)
    (hmindeg : ∀ v : Fin n, ∃ u : Fin n, G.Adj v u)
    (hmiss : ∀ C : Finset (Fin n), IsClique G C →
      ∃ K : Finset (Fin n), Disjoint K C ∧ K.card = q + 1 ∧ IsIndepSet G K)
    (hmem : ∀ x : Fin n, ∃ K : Finset (Fin n), x ∈ K ∧ K.card = q + 1 ∧ IsIndepSet G K)
    (hcard : 2 * q + 3 ≤ n)
    (hconn : ∀ S : Finset (Fin n), S.Nonempty → S ⊂ Finset.univ →
      ∃ a ∈ S, ∃ b ∉ S, G.Adj a b) :
    HasInducedCycle G (2 * q + 3) := by
  -- Step 1a: Exact vertex count `n = 2 * q + 3`
  have hempty_cl : IsClique G ∅ := fun u _ hu _ ↦ False.elim (Finset.notMem_empty u hu)
  rcases hmiss ∅ hempty_cl with ⟨A₀, _, hA₀c, hA₀i⟩
  rcases monodromy_spanning_step hq G hfq2 hcrit hmem hcard hA₀c hA₀i with
    ⟨D₀, D₀', hD₀c, _, hD₀'c, _, hinter₀, hcov₀⟩
  have hDD₀_card : (D₀ ∪ D₀').card = q + 2 := by
    have h := Finset.card_union_add_card_inter D₀ D₀'
    omega
  have hn_eq : n = 2 * q + 3 := by
    have hcov_assoc : A₀ ∪ (D₀ ∪ D₀') = Finset.univ := by
      rw [← Finset.union_assoc]
      exact hcov₀
    have huniv_c : (A₀ ∪ (D₀ ∪ D₀')).card = n := by
      rw [hcov_assoc, Finset.card_univ, Fintype.card_fin]
    have hle := Finset.card_union_le A₀ (D₀ ∪ D₀')
    omega
  have huniq_outside {A : Finset (Fin n)} (hAc : A.card = q + 1) (hAi : IsIndepSet G A) :=
    exists_unique_edge_outside_independent hq G hfq2 hcrit hnoK hmem hcard hn_eq hAc hAi
  -- Step 2: Every vertex `v : Fin n` has degree `2`
  have hdeg2 : ∀ v : Fin n, ∃ u w : Fin n, u ≠ w ∧ ∀ z : Fin n, G.Adj v z ↔ z = u ∨ z = w := by
    intro v
    rcases hmindeg v with ⟨u, hv_adj_u⟩
    have huv_ne : u ≠ v := (G.ne_of_adj hv_adj_u).symm
    have hcl_uv : IsClique G {u, v} := by
      intro x y hx hy hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact False.elim (hxy rfl)
      · exact G.adj_symm hv_adj_u
      · exact hv_adj_u
      · exact False.elim (hxy rfl)
    rcases hmiss {u, v} hcl_uv with ⟨A, hdisjAuv, hAc, hAi⟩
    have hu_notA : u ∉ A := fun h ↦
      Finset.disjoint_left.mp hdisjAuv h (Finset.mem_insert_self u {v})
    have hv_notA : v ∉ A := fun h ↦
      Finset.disjoint_left.mp hdisjAuv h (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
    rcases huniq_outside hAc hAi with
      ⟨a, b, _, _, hab_ne, _, hEb, hEa, huniqA⟩
    have huv_ab : (u = a ∧ v = b) ∨ (u = b ∧ v = a) :=
      huniqA hu_notA hv_notA (G.adj_symm hv_adj_u)
    let E : Finset (Fin n) := (Finset.univ \ A).erase v
    have hE_indep : E.card = q + 1 ∧ IsIndepSet G E := by
      dsimp only [E]
      rcases huv_ab with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact hEb
      · exact hEa
    have hnotE_iff : ∀ z : Fin n, z ∉ E ↔ z ∈ A ∨ z = v := by
      intro z
      simp only [E, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and]
      by_cases hzv : z = v
      · simp [hzv]
      · by_cases hzA : z ∈ A <;> simp [hzv, hzA]
    have hv_notE : v ∉ E := (hnotE_iff v).mpr (Or.inr rfl)
    rcases huniq_outside hE_indep.1 hE_indep.2 with
      ⟨a', b', ha'_notE, hb'_notE, ha'b'_ne, hadj_a'b', _, _, huniqE⟩
    have hex_w : ∃ w ∈ A, G.Adj v w ∧ ∀ z ∈ A, G.Adj v z → z = w := by
      rcases (hnotE_iff a').mp ha'_notE with ha'A | rfl
      · rcases (hnotE_iff b').mp hb'_notE with hb'A | rfl
        · exact False.elim (hAi ha'A hb'A hadj_a'b')
        · refine ⟨a', ha'A, G.adj_symm hadj_a'b', ?_⟩
          intro z hzA hadj_vz
          rcases huniqE hv_notE ((hnotE_iff z).mpr (Or.inl hzA)) hadj_vz with
            ⟨hv_eq, _⟩ | ⟨_, hz_eq⟩
          · exact False.elim (ha'b'_ne hv_eq.symm)
          · exact hz_eq
      · rcases (hnotE_iff b').mp hb'_notE with hb'A | rfl
        · refine ⟨b', hb'A, hadj_a'b', ?_⟩
          intro z hzA hadj_vz
          rcases huniqE hv_notE ((hnotE_iff z).mpr (Or.inl hzA)) hadj_vz with
            ⟨_, hz_eq⟩ | ⟨hv_eq, _⟩
          · exact hz_eq
          · exact False.elim (ha'b'_ne hv_eq)
        · exact False.elim (ha'b'_ne rfl)
    rcases hex_w with ⟨w, hwA, hv_adj_w, hw_uniq⟩
    have huw_ne : u ≠ w := fun h ↦ hu_notA (h ▸ hwA)
    refine ⟨u, w, huw_ne, ?_⟩
    intro z
    by_cases hzA : z ∈ A
    · have hzu : z ≠ u := fun h ↦ hu_notA (h ▸ hzA)
      constructor
      · intro hadj
        exact Or.inr (hw_uniq z hzA hadj)
      · rintro (rfl | rfl)
        · exact False.elim (hzu rfl)
        · exact hv_adj_w
    · have hzw : z ≠ w := fun h ↦ hzA (h ▸ hwA)
      constructor
      · intro hadj
        rcases huniqA hv_notA hzA hadj with ⟨hv_a, hz_b⟩ | ⟨hv_b, hz_a⟩
        · rcases huv_ab with ⟨_, hv_b⟩ | ⟨hu_b, _⟩
          · exact False.elim (hab_ne (hv_a.symm.trans hv_b))
          · exact Or.inl (hz_b.trans hu_b.symm)
        · rcases huv_ab with ⟨hu_a, _⟩ | ⟨_, hv_a⟩
          · exact Or.inl (hz_a.trans hu_a.symm)
          · exact False.elim (hab_ne (hv_a.symm.trans hv_b))
      · rintro (rfl | rfl)
        · exact hv_adj_u
        · exact False.elim (hzw rfl)
  -- Step 3: Connected `2`-regular graph on `n = 2q + 3` vertices has an induced `(2q + 3)`-cycle
  rw [← hn_eq]
  exact hasInducedCycle_of_two_regular_connected (by omega) G hdeg2 hconn

end ChoeJung2502

end
