/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import LeanPool.KalaiD5.Geometry.Edge
public import LeanPool.KalaiD5.Geometry.FaceStructure
public import LeanPool.KalaiD5.Geometry.Vertices

/-!
# Remaining polytope inputs for the counting chapter

Clauses (a) and (f) and the other parts of (b)–(d) are proved in
`KalaiD5.Geometry.Face`, `FaceStructure`, `Vertices`, `Exposed` and `Edge`; this file adds:

* (b) the whole polytope has the top rank (`Face.rank_le_rank_self`);
* (c) faces of a face: `Face.ofFace` is injective with image the faces contained in `F`, hence the
  count formula for `f_i(G)` (`Face.natCard_rank_eq`);
* (d) a linear functional attains its maximum over a nonempty polytope at a vertex;
* (e) a nonempty polytope has at least `dim + 1` vertices;
* a linear functional injective on a finite set (`exists_dual_injOn_of_finite`).

Everything is general: no dimension-five hypothesis and no topology.
-/

@[expose] public section

open Set

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E}

/-! ### (b): the whole polytope has the top rank -/

namespace Face

/-- Every face of a polytope `P` has rank at most the rank of `P` itself. -/
theorem rank_le_rank_self (hP : PolytopeSet P) (G : Face P) :
    G.rank ≤ (⟨P, IsFaceOf.self hP.convex⟩ : Face P).rank :=
  (rank_strictMono hP).monotone (show G ≤ (⟨P, IsFaceOf.self hP.convex⟩ : Face P) from
    G.isFaceOf.isExtreme.subset)

/-! ### (c): faces of a face -/

/-- `Face.ofFace` is injective: a face of a face is determined by its underlying set. -/
theorem ofFace_injective (F : Face P) : Function.Injective (Face.ofFace F) := fun _ _ h ↦
  SetLike.coe_injective (by simpa using congrArg (fun K : Face P ↦ (K : Set E)) h)

/-- Every face of `P` contained in a face `F` is a face of `F`, i.e. lies in the image of
`Face.ofFace F`. -/
theorem exists_ofFace_eq (F : Face P) (K : Face P) (hK : (K : Set E) ⊆ F) :
    ∃ K' : Face (F : Set E), F.ofFace K' = K :=
  ⟨⟨K, K.isFaceOf.of_subset F.isFaceOf hK⟩, SetLike.coe_injective rfl⟩

/-- The faces of rank `n` of a face `F` of `P` are the faces of `P` of rank `n` contained in `F`
(the formula for `f_i(G)`). -/
theorem natCard_rank_eq (F : Face P) (n : ℕ) :
    Nat.card {K : Face (F : Set E) // K.rank = n} =
      Nat.card {K : Face P // (K : Set E) ⊆ F ∧ K.rank = n} := by
  refine Nat.card_congr (Equiv.ofBijective
    (fun K ↦ ⟨F.ofFace K.val, K.val.isFaceOf.isExtreme.subset, by simpa using K.property⟩) ⟨?_, ?_⟩)
  · exact fun K L h ↦ Subtype.ext (ofFace_injective F (congrArg Subtype.val h))
  · rintro ⟨K, hK, hn⟩
    obtain ⟨K', hK'⟩ := exists_ofFace_eq F K hK
    exact ⟨⟨K', by simpa [← hK'] using hn⟩, Subtype.ext hK'⟩

end Face

/-! ### (d), (e): vertices -/

namespace PolytopeSet

/-- A linear functional attains its maximum over a nonempty polytope at a vertex. Applied to
`IsFaceOf.polytopeSet`, this gives the same for a
nonempty face. -/
theorem exists_mem_extremePoints_forall_le (hP : PolytopeSet P) (hne : P.Nonempty)
    (ℓ : Module.Dual ℝ E) : ∃ v ∈ Set.extremePoints ℝ P, ∀ x ∈ P, ℓ x ≤ ℓ v := by
  obtain ⟨v, hv, hmax⟩ := Set.exists_max_image _ ℓ hP.extremePoints_finite
    (hP.extremePoints_nonempty hne)
  refine ⟨v, hv, fun x hx ↦ ?_⟩
  rw [← hP.convexHull_extremePoints] at hx
  exact convexHull_min (t := {w | ℓ w ≤ ℓ v}) (fun w hw ↦ hmax w hw)
    (convex_halfSpace_le ℓ.isLinear (ℓ v)) hx

/-- A nonempty polytope of dimension `d` has at least `d + 1` vertices. The hypothesis `hne` is
needed: for `P = ∅` the
left side is `0 + 1`. -/
theorem finrank_vectorSpan_add_one_le_ncard (hP : PolytopeSet P) (hne : P.Nonempty) :
    Module.finrank ℝ (vectorSpan ℝ P) + 1 ≤ (Set.extremePoints ℝ P).ncard := by
  classical
  have hfin := hP.extremePoints_finite
  have hpos : 0 < hfin.toFinset.card := by
    rw [Finset.card_pos, hfin.toFinset_nonempty]
    exact hP.extremePoints_nonempty hne
  have hspan : vectorSpan ℝ P = vectorSpan ℝ (Set.extremePoints ℝ P) := by
    conv_lhs => rw [← hP.convexHull_extremePoints]
    rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
  rw [hspan, Set.ncard_eq_toFinset_card _ hfin]
  have h := finrank_vectorSpan_image_finset_le ℝ (id : E → E) hfin.toFinset
    (n := hfin.toFinset.card - 1) (by omega)
  rw [Finset.image_id, hfin.coe_toFinset] at h
  omega

end PolytopeSet

/-! ### A functional separating finitely many points -/

/-- If `A` is finite, some linear functional is injective on `A`. -/
theorem exists_dual_injOn_of_finite {A : Set E} (hA : A.Finite) :
    ∃ μ : Module.Dual ℝ E, Set.InjOn μ A := by
  classical
  have h : ∀ p : {q : E × E // q.1 ∈ A ∧ q.2 ∈ A ∧ q.1 ≠ q.2}, ∃ μ : Module.Dual ℝ E,
      Module.Dual.eval ℝ E (p.val.1 - p.val.2) μ ≠ 0 := fun p ↦ by
    by_contra! hc
    simp only [Module.Dual.eval_apply] at hc
    exact sub_ne_zero.2 p.property.2.2 ((Module.forall_dual_apply_eq_zero_iff ℝ _).1 hc)
  have pairSetFinite : Set.Finite {q : E × E | q.1 ∈ A ∧ q.2 ∈ A ∧ q.1 ≠ q.2} :=
    (hA.prod hA).subset fun _ hq ↦ ⟨hq.1, hq.2.1⟩
  have : Finite {q : E × E // q.1 ∈ A ∧ q.2 ∈ A ∧ q.1 ≠ q.2} :=
    pairSetFinite.to_subtype
  obtain ⟨μ, hμ⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (fun p : {q : E × E // q.1 ∈ A ∧ q.2 ∈ A ∧ q.1 ≠ q.2} ↦
      Module.Dual.eval ℝ E (p.val.1 - p.val.2)) h
  refine ⟨μ, fun a ha b hb hab ↦ ?_⟩
  by_contra hne
  have := hμ ⟨(a, b), ha, hb, hne⟩
  simp only [map_sub] at this
  exact this (sub_eq_zero.2 hab)

end KalaiD5
