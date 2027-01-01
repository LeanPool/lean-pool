/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.Data.Fintype.WithTopBot
public import LeanPool.KalaiD5.Geometry.CombModelCounts
public import LeanPool.KalaiD5.LocalGeometry.SmallSignatures

/-!
# Faces of the types `A = Δ₃ × Δ₁` and `D = Δ₂ × Δ₂`

Write `f₀ K = (extremePoints ℝ (K : Set E)).ncard`. Only the face poset of `X` is used: a type is
a `CombEquiv` with the model `simplexModel p ×ˢ simplexModel q`, never an affine product structure.
* `ncard_extremePoints_face_eq`, `inter_nonempty_iff_exists_rank_one`: the vertices of a face are
  the faces of rank `1` below it, and two faces meet iff a face of rank `1` lies below both
  (the rig in faces lemma (a), (b), (e)); `ncard_extremePoints_orderIso` and
  `inter_nonempty_orderIso` transport both through an order isomorphism of face posets.
* Clause (a), the face description by pairs `(I, J)`, is private: `exists_pairIso` is an order
  isomorphism from `Face (Δ_p × Δ_q)` onto `WithBot` of the pairs of nonempty finsets, from
  `Face.orderIsoWithBot`, `nonemptyFaceProdOrderIso`, the face poset of a simplex
  (`exists_orderIso_finset_closedInterior`) and `Face.rank_prod_add_one`; `isPairIso_trans`
  carries it to `X` through `Face.rank_orderIso_apply`. The number of vertices of a face and the
  meeting of two faces are then read on the pairs (`rkB`, `f0B`, `meetB`).
* `CombEquiv.typeD_faces` (clause (c)) and `CombEquiv.typeA_faces` (clause (b)): the finite facts
  about pairs of subsets of `{0, 1, 2} × {0, 1, 2}` and `{0, …, 3} × {0, 1}` are proved by `decide`
  (no `native_decide`).
* `CombEquiv.signature_simplex`, `signature_typeA`, `signature_typeD` (clause (d)): the face
  numbers give `charge X = 0` and `vertexSurplus X ≤ 5`, and
  `PolytopeSet.signature_of_charge_eq_zero` selects the signature.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  {X : Set E} {Y : Set F}

/-! ### Vertices of a face and intersections, through the rank-one faces -/

private theorem mem_extremePoints_face {K : Face X} {w : E} :
    w ∈ extremePoints ℝ (K : Set E) ↔ w ∈ (K : Set E) ∧ w ∈ extremePoints ℝ X := by
  have := K.isFaceOf.extremePoints_eq
  change w ∈ extremePoints ℝ K.carrier ↔ _
  rw [this]
  rfl

private theorem mem_of_coe_eq_singleton {G : Face X} {v : E} (h : (G : Set E) = {v}) :
    v ∈ (G : Set E) := by
  rw [h]
  exact mem_singleton v

/-- The vertices of a face `K` of a polytope `X` are in bijection with the faces of rank `1`
below `K` (the rig in faces lemma (a), (e)). -/
theorem ncard_extremePoints_face_eq (hX : PolytopeSet X) (K : Face X) :
    (extremePoints ℝ (K : Set E)).ncard = Nat.card {G : Face X // G.rank = 1 ∧ G ≤ K} := by
  rw [← Nat.card_coe_set_eq]
  refine Nat.card_congr (Equiv.ofBijective
    (fun w ↦ ⟨⟨{w.val}, convex_singleton _, isExtreme_singleton.2
      (mem_extremePoints_face.1 w.property).2⟩, ?_, ?_⟩) ⟨?_, ?_⟩)
  · exact (Face.rank_eq_one_iff hX _).2 ⟨w.val, (mem_extremePoints_face.1 w.property).2, rfl⟩
  · exact singleton_subset_iff.2 (mem_extremePoints_face.1 w.property).1
  · intro w w' h
    exact Subtype.ext (singleton_eq_singleton_iff.1
      (congrArg (fun G : {G : Face X // G.rank = 1 ∧ G ≤ K} ↦ ((G.val : Face X) : Set E)) h))
  · rintro ⟨G, hG, hGK⟩
    obtain ⟨v, hv, hGv⟩ := (Face.rank_eq_one_iff hX G).1 hG
    have hvK : v ∈ (K : Set E) := hGK (mem_of_coe_eq_singleton hGv)
    exact ⟨⟨v, mem_extremePoints_face.2 ⟨hvK, hv⟩⟩, Subtype.ext (SetLike.coe_injective hGv.symm)⟩

/-- Two faces of a polytope meet if and only if some face of rank `1` lies below both. -/
theorem inter_nonempty_iff_exists_rank_one (hX : PolytopeSet X) (K K' : Face X) :
    ((K : Set E) ∩ K').Nonempty ↔ ∃ G : Face X, G.rank = 1 ∧ G ≤ K ∧ G ≤ K' := by
  constructor
  · intro h
    have hf : IsFaceOf ((K : Set E) ∩ K') X := K.isFaceOf.inter K'.isFaceOf
    obtain ⟨v, hv⟩ := (hf.polytopeSet hX).extremePoints_nonempty h
    have hv' := hf.extremePoints_eq ▸ hv
    refine ⟨⟨{v}, convex_singleton _, isExtreme_singleton.2 hv'.2⟩,
      (Face.rank_eq_one_iff hX _).2 ⟨v, hv'.2, rfl⟩, ?_, ?_⟩
    · exact singleton_subset_iff.2 hv'.1.1
    · exact singleton_subset_iff.2 hv'.1.2
  · rintro ⟨G, hG, hK, hK'⟩
    obtain ⟨v, -, hGv⟩ := (Face.rank_eq_one_iff hX G).1 hG
    exact ⟨v, hK (mem_of_coe_eq_singleton hGv), hK' (mem_of_coe_eq_singleton hGv)⟩

/-- An order isomorphism of the face posets of two polytopes preserves the number of vertices of
each face. -/
theorem ncard_extremePoints_orderIso (hX : PolytopeSet X) (hY : PolytopeSet Y)
    (Ψ : Face X ≃o Face Y) (K : Face X) :
    (extremePoints ℝ ((Ψ K : Face Y) : Set F)).ncard = (extremePoints ℝ (K : Set E)).ncard := by
  rw [ncard_extremePoints_face_eq hY, ncard_extremePoints_face_eq hX]
  exact Nat.card_congr (Ψ.symm.toEquiv.subtypeEquiv fun G ↦ by
    rw [OrderIso.coe_toEquiv, Face.rank_orderIso_apply hY hX Ψ.symm, Ψ.symm_apply_le])

/-- An order isomorphism of the face posets of two polytopes preserves the meeting of two
faces. -/
theorem inter_nonempty_orderIso (hX : PolytopeSet X) (hY : PolytopeSet Y)
    (Ψ : Face X ≃o Face Y) (K K' : Face X) :
    (((Ψ K : Face Y) : Set F) ∩ (Ψ K' : Face Y)).Nonempty ↔ ((K : Set E) ∩ K').Nonempty := by
  rw [inter_nonempty_iff_exists_rank_one hY, inter_nonempty_iff_exists_rank_one hX]
  constructor
  · rintro ⟨G, hG, h1, h2⟩
    exact ⟨Ψ.symm G, by rw [Face.rank_orderIso_apply hY hX Ψ.symm]; exact hG,
      Ψ.symm_apply_le.2 h1, Ψ.symm_apply_le.2 h2⟩
  · rintro ⟨G, hG, h1, h2⟩
    exact ⟨Ψ G, by rw [Face.rank_orderIso_apply hX hY Ψ]; exact hG, Ψ.monotone h1,
      Ψ.monotone h2⟩

/-! ### The faces of `Δ_p × Δ_q` by pairs `(I, J)` -/

/-- A pair of nonempty subsets of the vertex sets of `Δ_p` and `Δ_q`, with the componentwise
inclusion order. -/
abbrev PairFace (p q : ℕ) :=
  {I : Finset (Fin (p + 1)) // I.Nonempty} × {J : Finset (Fin (q + 1)) // J.Nonempty}

/-- The rank `|I| + |J| - 1` of the pair `(I, J)`, and `0` for the empty face `⊥`. -/
def rkB {p q : ℕ} : WithBot (PairFace p q) → ℕ :=
  WithBot.recBotCoe 0 fun z ↦ z.1.val.card + z.2.val.card - 1

/-- The pairs of rank `1` below `z`, that is, the vertices `({i}, {j})` of the face `z`. -/
def atomsB {p q : ℕ} (z : WithBot (PairFace p q)) : Finset (WithBot (PairFace p q)) :=
  Finset.univ.filter fun w ↦ rkB w = 1 ∧ w ≤ z

/-- The number of vertices of the face `z`. -/
def f0B {p q : ℕ} (z : WithBot (PairFace p q)) : ℕ := (atomsB z).card

/-- The faces `z` and `z'` have a common vertex. -/
private def meetB {p q : ℕ} (z z' : WithBot (PairFace p q)) : Prop :=
  ∃ w : WithBot (PairFace p q), rkB w = 1 ∧ w ≤ z ∧ w ≤ z'

private instance {p q : ℕ} (z z' : WithBot (PairFace p q)) : Decidable (meetB z z') := by
  unfold meetB
  infer_instance

/-- The empty face has rank `0`. -/
@[simp] theorem rkB_bot {p q : ℕ} : rkB (⊥ : WithBot (PairFace p q)) = 0 := rfl

/-- The pair `(I, J)` has rank `|I| + |J| - 1`. -/
@[simp] theorem rkB_coe {p q : ℕ} (z : PairFace p q) :
    rkB (z : WithBot (PairFace p q)) = z.1.val.card + z.2.val.card - 1 := rfl

/-- The faces of a simplex are the subsets of its vertex set, with rank the cardinality. -/
private theorem exists_orderIso_simplexModel (n : ℕ) :
    ∃ e : Face (simplexModel n) ≃o Finset (Fin (n + 1)), ∀ G, G.rank = (e G).card := by
  obtain ⟨s, hs⟩ := simplexModel_eq_closedInterior n
  rw [hs]
  obtain ⟨e, he, -⟩ := exists_orderIso_finset_closedInterior s
  exact ⟨e, fun G ↦ (he G).1⟩

/-- The nonempty faces of a simplex are the nonempty subsets of its vertex set. -/
private def nonemptyOrderIsoFinset {n : ℕ} (e : Face (simplexModel n) ≃o Finset (Fin (n + 1)))
    (he : ∀ G, G.rank = (e G).card) :
    NonemptyFace (simplexModel n) ≃o {I : Finset (Fin (n + 1)) // I.Nonempty} where
  toEquiv := e.toEquiv.subtypeEquiv fun G ↦ by
    change _ ↔ (e G).Nonempty
    rw [← Finset.card_pos, ← he, Nat.pos_iff_ne_zero, Ne, Face.rank_eq_zero_iff,
      ← ne_empty_iff_nonempty]
  map_rel_iff' := e.le_iff_le

/-- Part (a) on the model `Δ_p × Δ_q`: an order isomorphism from the faces
to `⊥` and the pairs `(I, J)` of nonempty sets, under which `⊥` is the empty face and the pair
`(I, J)` is a face of rank `|I| + |J| - 1` (stated as `rank + 1 = |I| + |J|`). -/
private theorem exists_pairIso (p q : ℕ) :
    ∃ Θ : Face (simplexModel p ×ˢ simplexModel q) ≃o WithBot (PairFace p q),
      (∀ K, Θ K = ⊥ → K.rank = 0) ∧
        ∀ z : PairFace p q, (Θ.symm z).rank + 1 = z.1.val.card + z.2.val.card := by
  obtain ⟨eP, hP⟩ := exists_orderIso_simplexModel p
  obtain ⟨eQ, hQ⟩ := exists_orderIso_simplexModel q
  let Θ : Face (simplexModel p ×ˢ simplexModel q) ≃o WithBot (PairFace p q) :=
    (Face.orderIsoWithBot _).trans
      (((nonemptyFaceProdOrderIso (simplexModel p) (simplexModel q)).trans
        (orderIsoProdCongr (nonemptyOrderIsoFinset eP hP) (nonemptyOrderIsoFinset eQ
          hQ))).withBotCongr)
  refine ⟨Θ, fun K hK ↦ ?_, fun z ↦ ?_⟩
  · have hK' : K = Θ.symm ⊥ := by rw [← hK, Θ.symm_apply_apply]
    rw [Face.rank_eq_zero_iff, hK']
    rfl
  · have hrank := Face.rank_prod_add_one (polytopeSet_simplexModel p) (polytopeSet_simplexModel q)
      (eP.symm z.1.val) (eQ.symm z.2.val)
      ((nonemptyOrderIsoFinset eP hP).symm z.1).property ((nonemptyOrderIsoFinset eQ hQ).symm
          z.2).property
    rw [hP, hQ, eP.apply_symm_apply, eQ.apply_symm_apply] at hrank
    exact hrank

/-! ### Transport to a polytope of the same type -/

/-- `Θ` is a *pair description* of the faces of `X`: the face poset is isomorphic to `⊥` and the
pairs `(I, J)`, with the empty face of rank `0` and the pair `(I, J)` of rank `|I| + |J| - 1`. -/
def IsPairIso {p q : ℕ} (Θ : Face X ≃o WithBot (PairFace p q)) : Prop :=
  (∀ K, Θ K = ⊥ → K.rank = 0) ∧
    ∀ z : PairFace p q, (Θ.symm z).rank + 1 = z.1.val.card + z.2.val.card

/-- Under a pair description, the rank of a face is `rkB` of its pair. -/
theorem rank_eq_rkB {p q : ℕ} {Θ : Face X ≃o WithBot (PairFace p q)} (h : IsPairIso Θ)
    (K : Face X) : K.rank = rkB (Θ K) := by
  induction hK : Θ K using WithBot.recBotCoe with
  | bot => exact h.1 K hK
  | coe z =>
    have := h.2 z
    rw [← hK, Θ.symm_apply_apply] at this
    rw [rkB_coe]
    omega

/-- Under a pair description, the number of vertices of a face is `f0B` of its pair. -/
theorem ncard_extremePoints_eq_f0B {p q : ℕ} {Θ : Face X ≃o WithBot (PairFace p q)}
    (hX : PolytopeSet X) (h : IsPairIso Θ) (K : Face X) :
    (extremePoints ℝ (K : Set E)).ncard = f0B (Θ K) := by
  rw [ncard_extremePoints_face_eq hX, f0B, atomsB, ← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Θ.toEquiv.subtypeEquiv fun G ↦ by
    simp only [OrderIso.coe_toEquiv, Finset.mem_filter, Finset.mem_univ, true_and,
      ← rank_eq_rkB h G, Θ.le_iff_le])

private theorem inter_nonempty_iff_meetB {p q : ℕ} {Θ : Face X ≃o WithBot (PairFace p q)}
    (hX : PolytopeSet X) (h : IsPairIso Θ) (K K' : Face X) :
    ((K : Set E) ∩ K').Nonempty ↔ meetB (Θ K) (Θ K') := by
  rw [inter_nonempty_iff_exists_rank_one hX]
  constructor
  · rintro ⟨G, hG, h1, h2⟩
    exact ⟨Θ G, by rw [← rank_eq_rkB h, hG], Θ.monotone h1, Θ.monotone h2⟩
  · rintro ⟨w, hw, h1, h2⟩
    refine ⟨Θ.symm w, ?_, Θ.symm_apply_le.2 h1, Θ.symm_apply_le.2 h2⟩
    rw [rank_eq_rkB h, Θ.apply_symm_apply]
    exact hw

/-- Counting the faces of `X` by a predicate of their pair, rank and number of vertices is counting
the pairs. -/
theorem natCard_face_eq {p q : ℕ} {Θ : Face X ≃o WithBot (PairFace p q)}
    (hX : PolytopeSet X) (h : IsPairIso Θ) (Q : WithBot (PairFace p q) → ℕ → ℕ → Prop)
    [∀ z a b, Decidable (Q z a b)] :
    Nat.card {K : Face X // Q (Θ K) K.rank (extremePoints ℝ (K : Set E)).ncard} =
      (Finset.univ.filter fun z ↦ Q z (rkB z) (f0B z)).card := by
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Θ.toEquiv.subtypeEquiv fun K ↦ by
    simp only [OrderIso.coe_toEquiv, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [rank_eq_rkB h K, ncard_extremePoints_eq_f0B hX h K])

private theorem isPairIso_trans {M : Set F} {p q : ℕ} (hX : PolytopeSet X) (hM : PolytopeSet M)
    (Ψ : Face X ≃o Face M) {Θ : Face M ≃o WithBot (PairFace p q)} (h : IsPairIso Θ) :
    IsPairIso (Ψ.trans Θ) := by
  refine ⟨fun K hK ↦ ?_, fun z ↦ ?_⟩
  · rw [← Face.rank_orderIso_apply hX hM Ψ K]
    exact h.1 _ hK
  · have := h.2 z
    rw [← Face.rank_orderIso_apply hM hX Ψ.symm] at this
    exact this

/-- A polytope of type `Δ_p × Δ_q` has a pair description of its faces. -/
theorem exists_pairIso_of_combEquiv {p q : ℕ} (hX : PolytopeSet X)
    (hT : CombEquiv X (simplexModel p ×ˢ simplexModel q)) :
    ∃ Θ : Face X ≃o WithBot (PairFace p q), IsPairIso Θ := by
  obtain ⟨Ψ⟩ := hT
  obtain ⟨Θ, h1, h2⟩ := exists_pairIso p q
  exact ⟨Ψ.trans Θ, isPairIso_trans hX
    ((polytopeSet_simplexModel p).prod (polytopeSet_simplexModel q)) Ψ ⟨h1, h2⟩⟩

/-! ### The finite facts about pairs of subsets -/

section Finite

private theorem typeD_vertices_le :
    ∀ z : WithBot (PairFace 2 2), rkB z ≤ 3 → f0B z ≤ 4 := by decide

private theorem typeD_vertices_eq :
    ∀ z : WithBot (PairFace 2 2), rkB z = 4 → f0B z = 6 := by decide

private theorem typeD_card_rank_four :
    (Finset.univ.filter fun z : WithBot (PairFace 2 2) ↦ rkB z = 4).card = 6 := by decide

private theorem typeD_card_rank_one :
    (Finset.univ.filter fun z : WithBot (PairFace 2 2) ↦ rkB z = 1).card = 9 := by decide

private theorem typeD_card_rank_two :
    (Finset.univ.filter fun z : WithBot (PairFace 2 2) ↦ rkB z = 2).card = 18 := by decide

private theorem typeD_meet :
    ∀ z z' : WithBot (PairFace 2 2), rkB z ≤ 3 → rkB z' ≤ 3 → f0B z = 4 → f0B z' = 4 →
      meetB z z' := by decide

private theorem typeA_card_rank_one :
    (Finset.univ.filter fun z : WithBot (PairFace 3 1) ↦ rkB z = 1).card = 8 := by decide

private theorem typeA_card_rank_two :
    (Finset.univ.filter fun z : WithBot (PairFace 3 1) ↦ rkB z = 2).card = 16 := by decide

private theorem typeA_card_rank_three :
    (Finset.univ.filter fun z : WithBot (PairFace 3 1) ↦ rkB z = 3).card = 14 := by decide

private theorem typeA_card_rank_four :
    (Finset.univ.filter fun z : WithBot (PairFace 3 1) ↦ rkB z = 4).card = 6 := by decide

private theorem typeA_vertices_rank_three :
    ∀ z : WithBot (PairFace 3 1), rkB z = 3 → f0B z = 3 ∨ f0B z = 4 := by decide

private theorem typeA_card_triangles :
    (Finset.univ.filter fun z : WithBot (PairFace 3 1) ↦ rkB z = 3 ∧ f0B z = 3).card = 8 := by
  decide

private theorem typeA_card_squares :
    (Finset.univ.filter fun z : WithBot (PairFace 3 1) ↦ rkB z = 3 ∧ f0B z = 4).card = 6 := by
  decide

private theorem typeA_triangle :
    ∀ z : WithBot (PairFace 3 1), rkB z = 3 → f0B z = 3 →
      (Finset.univ.filter fun w : WithBot (PairFace 3 1) ↦
        z ≤ w ∧ rkB w = 4 ∧ f0B w = 4).card = 1 := by decide

private theorem typeA_square :
    ∀ z z' : WithBot (PairFace 3 1), rkB z = 3 → f0B z = 4 → ¬ meetB z z' → 3 ≤ f0B z' →
      rkB z' = 3 ∧ f0B z' = 4 := by decide

end Finite

/-! ### The faces of the types `D` and `A` -/

namespace CombEquiv

/-- **Part (c)**: the faces of a polytope `X` of type `D = Δ₂ × Δ₂`. Every
face of rank at most `3` has at most `4` vertices, every face of rank `4` has `6` vertices, there
are `6` faces of rank `4`, and two faces of rank at most `3` with `4` vertices each meet. Here
`f₀ K` is the number of extreme points of `K`; only the face poset of `X` is used. -/
theorem typeD_faces (hX : PolytopeSet X) (hD : CombEquiv X (simplexModel 2 ×ˢ simplexModel 2)) :
    (∀ K : Face X, K.rank ≤ 3 → (extremePoints ℝ (K : Set E)).ncard ≤ 4) ∧
      (∀ K : Face X, K.rank = 4 → (extremePoints ℝ (K : Set E)).ncard = 6) ∧
      Nat.card {K : Face X // K.rank = 4} = 6 ∧
      (∀ K K' : Face X, K.rank ≤ 3 → K'.rank ≤ 3 → (extremePoints ℝ (K : Set E)).ncard = 4 →
        (extremePoints ℝ (K' : Set E)).ncard = 4 → ((K : Set E) ∩ K').Nonempty) := by
  obtain ⟨Θ, h⟩ := exists_pairIso_of_combEquiv hX hD
  refine ⟨fun K hK ↦ ?_, fun K hK ↦ ?_, ?_, fun K K' hK hK' h4 h4' ↦ ?_⟩
  · rw [ncard_extremePoints_eq_f0B hX h]
    rw [rank_eq_rkB h] at hK
    exact typeD_vertices_le _ hK
  · rw [ncard_extremePoints_eq_f0B hX h]
    rw [rank_eq_rkB h] at hK
    exact typeD_vertices_eq _ hK
  · have := natCard_face_eq hX h (fun _ a _ ↦ a = 4)
    exact this.trans typeD_card_rank_four
  · rw [inter_nonempty_iff_meetB hX h]
    rw [rank_eq_rkB h] at hK hK'
    rw [ncard_extremePoints_eq_f0B hX h] at h4 h4'
    exact typeD_meet _ _ hK hK' h4 h4'

/-- The numbers of faces of rank `1` and `2` of a polytope of type `D`: `9` and `18`. -/
private theorem typeD_natCard_rank (hX : PolytopeSet X)
    (hD : CombEquiv X (simplexModel 2 ×ˢ simplexModel 2)) :
    Nat.card {K : Face X // K.rank = 1} = 9 ∧ Nat.card {K : Face X // K.rank = 2} = 18 := by
  obtain ⟨Θ, h⟩ := exists_pairIso_of_combEquiv hX hD
  exact ⟨(natCard_face_eq hX h (fun _ a _ ↦ a = 1)).trans typeD_card_rank_one,
    (natCard_face_eq hX h (fun _ a _ ↦ a = 2)).trans typeD_card_rank_two⟩

/-- **Part (b)**: the faces of a polytope `X` of type `A = Δ₃ × Δ₁`. The face
numbers in ranks `1, 2, 3, 4` are `8, 16, 14, 6`; every face of rank `3` is a triangle or a
quadrilateral (`3` or `4` vertices), with `8` triangles and `6` quadrilaterals; every triangle lies
in exactly one face of rank `4` with `4` vertices; and a face with at least three vertices
disjoint from a quadrilateral is a quadrilateral. -/
theorem typeA_faces (hX : PolytopeSet X) (hA : CombEquiv X (simplexModel 3 ×ˢ simplexModel 1)) :
    (Nat.card {K : Face X // K.rank = 1} = 8 ∧ Nat.card {K : Face X // K.rank = 2} = 16 ∧
      Nat.card {K : Face X // K.rank = 3} = 14 ∧ Nat.card {K : Face X // K.rank = 4} = 6) ∧
    (∀ C : Face X, C.rank = 3 →
      (extremePoints ℝ (C : Set E)).ncard = 3 ∨ (extremePoints ℝ (C : Set E)).ncard = 4) ∧
    (Nat.card {C : Face X // C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 3} = 8 ∧
      Nat.card {C : Face X // C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4} = 6) ∧
    (∀ C : Face X, C.rank = 3 → (extremePoints ℝ (C : Set E)).ncard = 3 →
      Nat.card {R : Face X // C ≤ R ∧ R.rank = 4 ∧ (extremePoints ℝ (R : Set E)).ncard = 4} =
        1) ∧
    (∀ K K' : Face X, K.rank = 3 → (extremePoints ℝ (K : Set E)).ncard = 4 →
      Disjoint (K : Set E) (K' : Set E) → 3 ≤ (extremePoints ℝ (K' : Set E)).ncard →
      K'.rank = 3 ∧ (extremePoints ℝ (K' : Set E)).ncard = 4) := by
  obtain ⟨Θ, h⟩ := exists_pairIso_of_combEquiv hX hA
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun C hC ↦ ?_, ⟨?_, ?_⟩, fun C hC hC3 ↦ ?_,
    fun K K' hK hK4 hd h3 ↦ ?_⟩
  · exact (natCard_face_eq hX h (fun _ a _ ↦ a = 1)).trans typeA_card_rank_one
  · exact (natCard_face_eq hX h (fun _ a _ ↦ a = 2)).trans typeA_card_rank_two
  · exact (natCard_face_eq hX h (fun _ a _ ↦ a = 3)).trans typeA_card_rank_three
  · exact (natCard_face_eq hX h (fun _ a _ ↦ a = 4)).trans typeA_card_rank_four
  · rw [ncard_extremePoints_eq_f0B hX h]
    rw [rank_eq_rkB h] at hC
    exact typeA_vertices_rank_three _ hC
  · exact (natCard_face_eq hX h (fun _ a b ↦ a = 3 ∧ b = 3)).trans typeA_card_triangles
  · exact (natCard_face_eq hX h (fun _ a b ↦ a = 3 ∧ b = 4)).trans typeA_card_squares
  · have := natCard_face_eq hX h (fun z a b ↦ Θ C ≤ z ∧ a = 4 ∧ b = 4)
    simp only [Θ.le_iff_le] at this
    rw [this]
    rw [rank_eq_rkB h] at hC
    rw [ncard_extremePoints_eq_f0B hX h] at hC3
    exact typeA_triangle _ hC hC3
  · have hm : ¬ meetB (Θ K) (Θ K') := by
      rw [← inter_nonempty_iff_meetB hX h, ← Set.not_disjoint_iff_nonempty_inter]
      exact not_not.2 hd
    rw [rank_eq_rkB h] at hK ⊢
    rw [ncard_extremePoints_eq_f0B hX h] at hK4 h3 ⊢
    exact typeA_square _ _ hK hK4 hm h3

/-! ### Signatures -/

/-- The number of faces of rank `k` of a polytope of type `Δ₄` is the number of `k`-subsets of
`{0, …, 4}`. -/
private theorem simplex_natCard_rank (hX : PolytopeSet X) (hS : CombEquiv X (simplexModel 4))
    (k : ℕ) : Nat.card {K : Face X // K.rank = k} =
      (Finset.univ.filter fun S : Finset (Fin 5) ↦ S.card = k).card := by
  obtain ⟨Ψ⟩ := hS
  obtain ⟨e, he⟩ := exists_orderIso_simplexModel 4
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr ((Ψ.trans e).toEquiv.subtypeEquiv fun K ↦ by
    simp only [OrderIso.coe_toEquiv, OrderIso.trans_apply, Finset.mem_filter, Finset.mem_univ,
      true_and]
    rw [← he, Face.rank_orderIso_apply hX (polytopeSet_simplexModel 4) Ψ])

/-- **Part (d)**, type `S = Δ₄`: a four-polytope of the type of a simplex has
`5` vertices and signature `(v, u, z, e, g) = (0, 0, 0, 0, 0)`. -/
theorem signature_simplex (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (hS : CombEquiv X (simplexModel 4)) :
    (extremePoints ℝ X).ncard = 5 ∧ vertexSurplus X = 0 ∧ charge X = 0 ∧ flagDefect X = 0 ∧
      facetSurplus X = 0 ∧ toricG2 X = 0 := by
  have hf0 : (extremePoints ℝ X).ncard = 5 := by
    rw [← hX.natCard_rank_eq_one, simplex_natCard_rank hX hS]
    decide
  have hf1 : Nat.card {K : Face X // K.rank = 2} = 10 := by
    rw [simplex_natCard_rank hX hS]
    decide
  have hf3 : Nat.card {K : Face X // K.rank = 4} = 5 := by
    rw [simplex_natCard_rank hX hS]
    decide
  have hv : vertexSurplus X = 0 := by simp [vertexSurplus, hf0]
  have he : facetSurplus X = 0 := by simp [facetSurplus, hf3]
  have hu : charge X = 0 := by simp [charge, hf0, hf1]
  obtain ⟨hz, h⟩ := hX.signature_of_charge_eq_zero h4 hu (by omega)
  refine ⟨hf0, hv, hu, hz, he, ?_⟩
  rcases h with ⟨-, -, hg⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ <;> omega

/-- **Part (d)**, type `A`: a four-polytope of type `Δ₃ × Δ₁` has `8`
vertices and signature `(v, u, z, e, g) = (3, 0, 0, 1, 0)`. -/
theorem signature_typeA (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (hA : CombEquiv X (simplexModel 3 ×ˢ simplexModel 1)) :
    (extremePoints ℝ X).ncard = 8 ∧ vertexSurplus X = 3 ∧ charge X = 0 ∧ flagDefect X = 0 ∧
      facetSurplus X = 1 ∧ toricG2 X = 0 := by
  obtain ⟨⟨hr1, hr2, -, hr4⟩, -⟩ := typeA_faces hX hA
  have hf0 : (extremePoints ℝ X).ncard = 8 := by rw [← hX.natCard_rank_eq_one]; exact hr1
  have hv : vertexSurplus X = 3 := by simp [vertexSurplus, hf0]
  have he : facetSurplus X = 1 := by simp [facetSurplus, hr4]
  have hu : charge X = 0 := by simp [charge, hf0, hr2]
  obtain ⟨hz, h⟩ := hX.signature_of_charge_eq_zero h4 hu (by omega)
  refine ⟨hf0, hv, hu, hz, he, ?_⟩
  rcases h with ⟨h1, -, -⟩ | ⟨-, -, hg⟩ | ⟨h1, -, -⟩ <;> omega

/-- **Part (d)**, type `D`: a four-polytope of type `Δ₂ × Δ₂` has `9`
vertices and signature `(v, u, z, e, g) = (4, 0, 0, 1, 1)`. -/
theorem signature_typeD (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (hD : CombEquiv X (simplexModel 2 ×ˢ simplexModel 2)) :
    (extremePoints ℝ X).ncard = 9 ∧ vertexSurplus X = 4 ∧ charge X = 0 ∧ flagDefect X = 0 ∧
      facetSurplus X = 1 ∧ toricG2 X = 1 := by
  obtain ⟨-, -, hr4, -⟩ := typeD_faces hX hD
  obtain ⟨hr1, hr2⟩ := typeD_natCard_rank hX hD
  have hf0 : (extremePoints ℝ X).ncard = 9 := by rw [← hX.natCard_rank_eq_one]; exact hr1
  have hv : vertexSurplus X = 4 := by simp [vertexSurplus, hf0]
  have he : facetSurplus X = 1 := by simp [facetSurplus, hr4]
  have hu : charge X = 0 := by simp [charge, hf0, hr2]
  obtain ⟨hz, h⟩ := hX.signature_of_charge_eq_zero h4 hu (by omega)
  refine ⟨hf0, hv, hu, hz, he, ?_⟩
  rcases h with ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨-, -, hg⟩ <;> omega

end CombEquiv

end KalaiD5
