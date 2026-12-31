/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.ProductTypeFaces

/-!
# The model poset of the prism stack `M_h = pyr^h(Δ_p × Δ_1)`

Write `M = pyrModel h (simplexModel p ×ˢ simplexModel 1)` and `P_h = WithBot (PairFace p 1) ×
(Fin h → Bool)`; no new poset type is introduced.

* `exists_pyrModel_prism_orderIso` (a): `Face M ≃o P_h`, the rank of `(z, ε)` being
  `rkB z + #{j | ε j}`; it composes `pyrModel_orderIso` with the pair description
  `exists_pairIso_of_combEquiv` of `Face (Δ_p × Δ_1)`.
* `natCard_face_pyrModel_prism_eq` (a): faces of `M` counted by a predicate of the rank are
  counted on `P_h`.
* `prismInc`: the incidence table of the vertices `g_s, b_s` and the facets `G, T, R_t` of `M`.
* `exists_pyrModel_prism_labels` (b): every face of rank `4` of `M` with four vertices is the
  facet `G` of a labelling of the vertices and facets of `M` by the table `prismInc`.

For (b), with `p + h = 3` and `1 ≤ p`, the three cases `h = 0, 1, 2` are checked on `P_h` by
`decide` (no `native_decide`): the rank-`4` elements above four rank-`1` elements are `Λ₀`, `Λ₁`
and, for `h = 2`, `Π₁`, `Π₂`; each is carried to `Λ₀` by an order automorphism of `P_h`
(`Equiv.swap 0 1` on `J`, and for `p = 1` also `Prod.swap` on `PairFace 1 1`); and the labels at
`Λ₀` (`labelV`, `labelF`) satisfy the table. The number of vertices of a face is the number of
faces of rank `1` below it (`ncard_extremePoints_face_eq`), and an order automorphism of
`Face M` preserves rank (`Face.rank_orderIso_apply`).
-/

@[expose] public section

open Set Function

namespace KalaiD5

/-! ### (a) The order isomorphism with `P_h` -/

/-- The rank `rkB z + #{j | ε j}` of an element `(z, ε)` of `P_h`. -/
private def rkP {p h : ℕ} (z : WithBot (PairFace p 1) × (Fin h → Bool)) : ℕ :=
  rkB z.1 + (Finset.univ.filter fun j ↦ z.2 j = true).card

/-- `M_h` is a polytope. -/
private theorem polytopeSet_prismModel (p h : ℕ) :
    PolytopeSet (pyrModel h (simplexModel p ×ˢ simplexModel 1)) :=
  polytopeSet_pyrModel ((polytopeSet_simplexModel p).prod (polytopeSet_simplexModel 1)) h

/-- The face poset of `M_h = pyr^h(Δ_p × Δ_1)` is order
isomorphic to `P_h = WithBot (PairFace p 1) × (Fin h → Bool)` (the empty face or a pair `(I, J)`,
and a subset of the apices), and the rank of a face is `rkB z + #{j | ε j}` for its image
`(z, ε)`. -/
theorem exists_pyrModel_prism_orderIso (p h : ℕ) :
    ∃ Θ : Face (pyrModel h (simplexModel p ×ˢ simplexModel 1)) ≃o
        WithBot (PairFace p 1) × (Fin h → Bool),
      ∀ K, K.rank = rkB (Θ K).1 + (Finset.univ.filter fun j ↦ (Θ K).2 j = true).card := by
  have hB := (polytopeSet_simplexModel p).prod (polytopeSet_simplexModel 1)
  obtain ⟨e, he⟩ := pyrModel_orderIso hB h
  obtain ⟨Θ₀, hΘ₀⟩ := exists_pairIso_of_combEquiv hB (CombEquiv.refl _)
  refine ⟨e.trans (orderIsoProdCongr Θ₀ (OrderIso.refl _)), fun K ↦ ?_⟩
  rw [he K, rank_eq_rkB hΘ₀]
  rfl

/-- **Counting form**: the faces of `M_h` whose rank satisfies a
decidable predicate `Q` are counted by the elements of `P_h` whose rank satisfies `Q`. -/
theorem natCard_face_pyrModel_prism_eq (p h : ℕ) (Q : ℕ → Prop) [DecidablePred Q] :
    Nat.card {K : Face (pyrModel h (simplexModel p ×ˢ simplexModel 1)) // Q K.rank} =
      (Finset.univ.filter fun z : WithBot (PairFace p 1) × (Fin h → Bool) ↦
        Q (rkB z.1 + (Finset.univ.filter fun j ↦ z.2 j = true).card)).card := by
  obtain ⟨Θ, hΘ⟩ := exists_pyrModel_prism_orderIso p h
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Θ.toEquiv.subtypeEquiv fun K ↦ by
    simp only [OrderIso.coe_toEquiv, Finset.mem_filter, Finset.mem_univ, true_and, hΘ K])

/-! ### (b) The incidence table and the labels -/

/-- The incidence table of the prism stack `M_h` with `m = p + 1` vertices on each layer and a
simplex facet `G`, restricted to `M_h`. Vertices: `Sum.inl s`
is `g_{s+1}` (`g_1, …, g_m` on the layer of `G`, then the apices `g_{m+1}, …, g_4`) and `Sum.inr s`
is `b_{s+1}` (the other layer). Facets: `none` is `G`, `some none` is `T`, `some (some t)` is
`R_{t+1}`. The vertex `g_s` lies in `G`, in `T` iff `s > m`, and in `R_t` iff `s ≠ t`; the vertex
`b_s` lies in `T`, not in `G`, and in `R_t` iff `s ≠ t`. -/
def prismInc (p : ℕ) : Fin 4 ⊕ Fin (p + 1) → Option (Option (Fin 4)) → Prop
  | .inl _, none => True
  | .inr _, none => False
  | .inl s, some none => p < (s : ℕ)
  | .inr _, some none => True
  | .inl s, some (some t) => s ≠ t
  | .inr s, some (some t) => (s : ℕ) ≠ (t : ℕ)

/-- The incidence table `prismInc` is decidable, entry by entry. -/
instance instDecidablePrismInc (p : ℕ) (u : Fin 4 ⊕ Fin (p + 1)) (k : Option (Option (Fin 4))) :
    Decidable (prismInc p u k) := by
  rcases u with s | s <;> rcases k with _ | _ | t <;> unfold prismInc <;> infer_instance

section Labels

variable {p h : ℕ}

/-- Equality on `P_h` is decidable (instance search does not find this product instance by
itself for all `p` and `h`). -/
private instance : DecidableEq (WithBot (PairFace p 1) × (Fin h → Bool)) := instDecidableEqProd

/-- The vertex `α_{i,ε} = ({i} × {ε}, 0)` of `P_h`. -/
private def vtxP (i : Fin (p + 1)) (e : Fin 2) : WithBot (PairFace p 1) × (Fin h → Bool) :=
  (↑((⟨{i}, Finset.singleton_nonempty i⟩, ⟨{e}, Finset.singleton_nonempty e⟩) : PairFace p 1),
    fun _ ↦ false)

/-- The apex `χ_j = (∅, e_j)` of `P_h`. -/
private def apexP (j : Fin h) : WithBot (PairFace p 1) × (Fin h → Bool) :=
  (⊥, fun k ↦ decide (k = j))

/-- The facet `Λ_ε = ({1, …, m} × {ε}, 1)` of `P_h`: one layer and all apices. -/
private def lamP (e : Fin 2) : WithBot (PairFace p 1) × (Fin h → Bool) :=
  (↑((⟨Finset.univ, Finset.univ_nonempty⟩, ⟨{e}, Finset.singleton_nonempty e⟩) : PairFace p 1),
    fun _ ↦ true)

/-- The facet `Π_i = (({1, …, m} \ {i}) × {0, 1}, 1)` of `P_h`, for `1 ≤ p`. -/
private def piP (hp : 1 ≤ p) (i : Fin (p + 1)) : WithBot (PairFace p 1) × (Fin h → Bool) :=
  (↑((⟨Finset.univ.erase i, (Finset.univ_nontrivial_iff.2
        (Fin.nontrivial_iff_two_le.2 (by omega))).erase_nonempty⟩,
      ⟨Finset.univ, Finset.univ_nonempty⟩) : PairFace p 1), fun _ ↦ true)

/-- The facet `Ω_j = ({1, …, m} × {0, 1}, 1 - e_j)` of `P_h`. -/
private def omegaP (j : Fin h) : WithBot (PairFace p 1) × (Fin h → Bool) :=
  (↑((⟨Finset.univ, Finset.univ_nonempty⟩, ⟨Finset.univ, Finset.univ_nonempty⟩) : PairFace p 1),
    fun k ↦ !decide (k = j))

/-- The vertex labels at `Λ₀`: `g_{s+1}` is `α_{s,0}` for `s ≤ p` and the apex `χ_{s-p-1}` for
`s > p`; `b_{s+1}` is `α_{s,1}`. -/
private def labelV (hph : p + h = 3) : Fin 4 ⊕ Fin (p + 1) → WithBot (PairFace p 1) × (Fin h → Bool)
  | .inl s => if hs : (s : ℕ) < p + 1 then vtxP ⟨s, hs⟩ 0 else apexP ⟨s - (p + 1), by omega⟩
  | .inr s => vtxP s 1

/-- The facet labels at `Λ₀`: `G = Λ₀`, `T = Λ₁`, `R_{t+1} = Π_t` for `t ≤ p` and
`R_{t+1} = Ω_{t-p-1}` for `t > p`. -/
private def labelF (hp : 1 ≤ p) (hph : p + h = 3) :
    Option (Option (Fin 4)) → WithBot (PairFace p 1) × (Fin h → Bool)
  | none => lamP 0
  | some none => lamP 1
  | some (some t) =>
    if ht : (t : ℕ) < p + 1 then piP hp ⟨t, ht⟩ else omegaP ⟨t - (p + 1), by omega⟩

/-- `J ↦ (0 1) J` on the second component of `PairFace p 1`, as an order isomorphism. -/
private def swapJ (p : ℕ) : PairFace p 1 ≃o PairFace p 1 :=
  orderIsoProdCongr (OrderIso.refl _)
    { toEquiv := (Equiv.swap (0 : Fin 2) 1).finsetCongr.subtypeEquiv fun J ↦ by
        simp [Equiv.finsetCongr_apply]
      map_rel_iff' := by
        intro J J'
        change (J.val.map _ : Finset (Fin 2)) ⊆ J'.val.map _ ↔ J.val ⊆ J'.val
        exact Finset.map_subset_map }

/-- An order automorphism of `PairFace p 1`, extended to `P_h` by `⊥ ↦ ⊥` and the identity on the
apices. -/
private def extP (σ : PairFace p 1 ≃o PairFace p 1) :
    (WithBot (PairFace p 1) × (Fin h → Bool)) ≃o (WithBot (PairFace p 1) × (Fin h → Bool)) :=
  orderIsoProdCongr σ.withBotCongr (OrderIso.refl _)

/-- A labelling of the elements of rank `1` and `4` of a poset with a rank function `r`, with `z`
labelled `G`, satisfying the incidence table `prismInc p`. -/
private def IsLabelled {β : Type*} [LE β] (r : β → ℕ) (p : ℕ) (z : β) : Prop :=
  ∃ (ev : Fin 4 ⊕ Fin (p + 1) ≃ {v : β // r v = 1})
    (ef : Option (Option (Fin 4)) ≃ {K' : β // r K' = 4}),
    (ef none).val = z ∧ ∀ u k, (ev u).val ≤ (ef k).val ↔ prismInc p u k

/-- Labellings pull back along a rank-preserving order isomorphism. -/
private theorem IsLabelled.of_orderIso {α β : Type*} [Preorder α] [Preorder β] {rα : α → ℕ}
    {rβ : β → ℕ} (Θ : α ≃o β) (hr : ∀ a, rα a = rβ (Θ a)) {a : α}
    (h : IsLabelled rβ p (Θ a)) : IsLabelled rα p a := by
  obtain ⟨ev, ef, hG, hinc⟩ := h
  have he : ∀ n b, rβ b = n ↔ rα (Θ.symm.toEquiv b) = n := fun n b ↦ by
    rw [OrderIso.coe_toEquiv, hr, Θ.apply_symm_apply]
  refine ⟨ev.trans (Θ.symm.toEquiv.subtypeEquiv (he 1)),
    ef.trans (Θ.symm.toEquiv.subtypeEquiv (he 4)), ?_, fun u k ↦ ?_⟩
  · change Θ.symm (ef none).val = a
    rw [hG, Θ.symm_apply_apply]
  · change Θ.symm (ev u).val ≤ Θ.symm (ef k).val ↔ _
    rw [Θ.symm.le_iff_le, hinc]

/-- An equivalence onto `{b // P b}` from an injective map onto the elements satisfying `P`. -/
private noncomputable def equivOfMapsTo {α β : Type*} (f : α → β) (P : β → Prop)
    (hf : ∀ a, P (f a)) (hi : Injective f) (hs : ∀ b, P b → ∃ a, f a = b) :
    α ≃ {b // P b} :=
  Equiv.ofBijective (fun a ↦ ⟨f a, hf a⟩)
    ⟨fun _ _ hab ↦ hi (congrArg Subtype.val hab), fun b ↦
      (hs b.val b.property).elim fun a ha ↦ ⟨a, Subtype.ext ha⟩⟩

/-- The finite facts about the labels at `Λ₀`, for `p + h = 3`. -/
private theorem labels_facts (hp : 1 ≤ p) (hph : p + h = 3) :
    (∀ u, rkP (labelV hph u) = 1) ∧ Injective (labelV hph) ∧
      (∀ z : WithBot (PairFace p 1) × (Fin h → Bool), rkP z = 1 → ∃ u, labelV hph u = z) ∧
      (∀ k, rkP (labelF hp hph k) = 4) ∧ Injective (labelF hp hph) ∧
      (∀ z : WithBot (PairFace p 1) × (Fin h → Bool), rkP z = 4 → ∃ k, labelF hp hph k = z) ∧
      ∀ u k, labelV hph u ≤ labelF hp hph k ↔ prismInc p u k := by
  have : p ≤ 3 := by omega
  interval_cases p
  · obtain rfl : h = 2 := by omega
    obtain rfl : hph = rfl := rfl
    obtain rfl : hp = le_rfl := rfl
    unfold rkP
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · obtain rfl : h = 1 := by omega
    obtain rfl : hph = rfl := rfl
    obtain rfl : hp = (by norm_num) := rfl
    unfold rkP
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · obtain rfl : h = 0 := by omega
    obtain rfl : hph = rfl := rfl
    obtain rfl : hp = (by norm_num) := rfl
    unfold rkP
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- The labels at `Λ₀`. -/
private theorem isLabelled_lamP (hp : 1 ≤ p) (hph : p + h = 3) :
    IsLabelled (rkP (p := p) (h := h)) p (lamP 0) := by
  obtain ⟨hv, hvi, hvs, hf, hfi, hfs, hinc⟩ := labels_facts hp hph
  exact ⟨equivOfMapsTo _ _ hv hvi hvs, equivOfMapsTo _ _ hf hfi hfs, rfl, hinc⟩

/-- The rank-`4` elements of `P_h` above exactly four rank-`1` elements are `Λ₀`, `Λ₁` and, for
`h = 2`, `Π₁`, `Π₂`; each is carried to `Λ₀` by an order automorphism of `P_h`: the identity, the
exchange `(0 1)` on `J`, and for `p = 1` the exchange `Prod.swap` of `I` and `J`, possibly followed
by `(0 1)` on `J`. -/
private theorem exists_aut_eq_lamP (hp : 1 ≤ p) (hph : p + h = 3)
    (z : WithBot (PairFace p 1) × (Fin h → Bool)) (hz : rkP z = 4)
    (hz4 : (Finset.univ.filter fun w ↦ rkP w = 1 ∧ w ≤ z).card = 4) :
    ∃ σ : (WithBot (PairFace p 1) × (Fin h → Bool)) ≃o
      (WithBot (PairFace p 1) × (Fin h → Bool)), σ z = lamP 0 := by
  have : p ≤ 3 := by omega
  interval_cases p
  · obtain rfl : h = 2 := by omega
    obtain rfl : hp = le_rfl := rfl
    have key : ∀ z : WithBot (PairFace 1 1) × (Fin 2 → Bool), rkP z = 4 →
        (Finset.univ.filter fun w ↦ rkP w = 1 ∧ w ≤ z).card = 4 →
        z = lamP 0 ∨ z = lamP 1 ∨ z = piP le_rfl 0 ∨ z = piP le_rfl 1 := by
      unfold rkP; decide
    rcases key z hz hz4 with rfl | rfl | rfl | rfl
    · exact ⟨OrderIso.refl _, rfl⟩
    · exact ⟨extP (swapJ 1), by decide⟩
    · exact ⟨(extP OrderIso.prodComm).trans (extP (swapJ 1)), by decide⟩
    · exact ⟨extP OrderIso.prodComm, by decide⟩
  · obtain rfl : h = 1 := by omega
    have key : ∀ z : WithBot (PairFace 2 1) × (Fin 1 → Bool), rkP z = 4 →
        (Finset.univ.filter fun w ↦ rkP w = 1 ∧ w ≤ z).card = 4 → z = lamP 0 ∨ z = lamP 1 := by
      unfold rkP; decide
    rcases key z hz hz4 with rfl | rfl
    · exact ⟨OrderIso.refl _, rfl⟩
    · exact ⟨extP (swapJ 2), by decide⟩
  · obtain rfl : h = 0 := by omega
    have key : ∀ z : WithBot (PairFace 3 1) × (Fin 0 → Bool), rkP z = 4 →
        (Finset.univ.filter fun w ↦ rkP w = 1 ∧ w ≤ z).card = 4 → z = lamP 0 ∨ z = lamP 1 := by
      unfold rkP; decide
    rcases key z hz hz4 with rfl | rfl
    · exact ⟨OrderIso.refl _, rfl⟩
    · exact ⟨extP (swapJ 3), by decide⟩

end Labels

/-- **Labelled form**: for `1 ≤ p` and `p + h = 3`, every face `K`
of rank `4` of `M_h = pyr^h(Δ_p × Δ_1)` with exactly four vertices (a simplex facet) is the facet
`G` of a labelling of the vertices (`g_1, …, g_4`, `b_1, …, b_{p+1}`) and of the facets
(`G`, `T`, `R_1, …, R_4`) of `M_h` with the incidence table `prismInc p`. So every simplex facet
of `M_h` is, up to a combinatorial automorphism, the facet on one layer and all apices. -/
theorem exists_pyrModel_prism_labels {p h : ℕ} (hp : 1 ≤ p) (hph : p + h = 3)
    (K : Face (pyrModel h (simplexModel p ×ˢ simplexModel 1))) (hK : K.rank = 4)
    (hK4 : (extremePoints ℝ
      (K : Set (((Fin (p + 1) → ℝ) × (Fin 2 → ℝ)) × (Fin h → ℝ)))).ncard = 4) :
    ∃ (ev : Fin 4 ⊕ Fin (p + 1) ≃
        {v : Face (pyrModel h (simplexModel p ×ˢ simplexModel 1)) // v.rank = 1})
      (ef : Option (Option (Fin 4)) ≃
        {K' : Face (pyrModel h (simplexModel p ×ˢ simplexModel 1)) // K'.rank = 4}),
      (ef none).val = K ∧ ∀ u k, (ev u).val ≤ (ef k).val ↔ prismInc p u k := by
  have hM := polytopeSet_prismModel p h
  obtain ⟨Θ, hΘ⟩ := exists_pyrModel_prism_orderIso p h
  change ∀ K, K.rank = rkP (Θ K) at hΘ
  -- The four vertices of `K` are the four rank-`1` elements below `Θ K`.
  have hz4 : (Finset.univ.filter fun w ↦ rkP w = 1 ∧ w ≤ Θ K).card = 4 := by
    rw [← hK4, ncard_extremePoints_face_eq hM, ← Nat.card_eq_finsetCard]
    exact (Nat.card_congr (Θ.toEquiv.subtypeEquiv fun G ↦ by
      simp only [OrderIso.coe_toEquiv, Finset.mem_filter, Finset.mem_univ, true_and, ← hΘ G,
        Θ.le_iff_le])).symm
  obtain ⟨σ, hσ⟩ := exists_aut_eq_lamP hp hph (Θ K) (by rw [← hΘ, hK]) hz4
  -- `σ` preserves rank, since it is an order automorphism of `Face M_h` read through `Θ`.
  have hr : ∀ L, L.rank = rkP ((Θ.trans σ) L) := fun L ↦ by
    have := Face.rank_orderIso_apply hM hM ((Θ.trans σ).trans Θ.symm) L
    rw [OrderIso.trans_apply, hΘ, OrderIso.apply_symm_apply] at this
    exact this.symm
  refine IsLabelled.of_orderIso (Θ.trans σ) hr ?_
  rw [OrderIso.trans_apply, hσ]
  exact isLabelled_lamP hp hph

end KalaiD5
