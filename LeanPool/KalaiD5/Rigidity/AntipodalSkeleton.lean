/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.AffineTransport
public import LeanPool.KalaiD5.Geometry.CentralFaces
public import LeanPool.KalaiD5.Rigidity.Antipodal
public import LeanPool.KalaiD5.Rigidity.AntipodalSectors

/-!
# The antipodal two-skeleton

Negation maps edges of `F` to edges of `-F` (`isEdge_neg_iff`) and 2-faces of `F` to 2-faces of
`-F`; an antipodal apex choice sends the apex of a 2-face to the apex of its negative. Hence
`-B_F = B_{-F}` (`ApexChoice.IsAntipodal.image_neg_twoSkeleton_restrict`), in particular `-B_P =
B_P` for `P` centred at `0` (`ApexChoice.IsAntipodal.image_neg_twoSkeleton`). This uses only the
apex condition. For `dim P ≥ 3` the bar set `B_P` is an antipodal framework
(`ApexChoice.IsAntipodal.isAntipodal_twoSkeleton`): a bar `{x, -x}` lies in an edge or a 2-face,
which contains `0` by convexity and so equals `P`, of rank `≥ 4`. Finally, for a proper face `F` of
a polytope centred at `0`, `B_F ∩ B_{-F} = ∅`
(`CentralAt.twoSkeleton_restrict_inter_neg_eq_empty`) and no bar of `B_F` has its negative in
`B_F` (`CentralAt.map_neg_notMem_twoSkeleton_restrict`); these use only central symmetry and
properness of `F`.

Antipodal apex choices exist for `dim P ≥ 3` (`ApexChoice.exists_isAntipodal`,
the triangulated two-skeleton): a 2-face `C` contains no pair `x, -x`, so `C ≠ -C`; choose a
vertex on one member of each pair `{C, -C}` (`exists_transversal_of_involutive`) and its negative
on the other.
-/

@[expose] public section

open Set Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Negation maps the edges of `P` onto the edges of `-P`. -/
theorem isEdge_neg_iff {P : Set E} {x y : E} : IsEdge (-P) (-x) (-y) ↔ IsEdge P x y := by
  have h := isEdge_image_iff_of_injective
    ((LinearEquiv.neg ℝ : E ≃ₗ[ℝ] E).toLinearMap.toAffineMap) neg_injective (P := P) (x := x)
    (y := y)
  rw [← Set.image_neg_eq_neg]
  exact h

/-- One inclusion of `-B_P = B_{P'}` for `P' = -P`: negation maps a bar of `B_P` to a bar of
`B_{P'}`, if the apex of the negative of a 2-face is the negative of its apex. -/
private theorem map_neg_mem_twoSkeleton {P P' : Set E} (a : ApexChoice P) (a' : ApexChoice P')
    (hP : P' = -P)
    (hapex : ∀ (C : Face P) (C' : Face P'), C.rank = 3 → (C' : Set E) = -(C : Set E) →
      a'.apex C' = -a.apex C) {e : Sym2 E} (he : e ∈ twoSkeleton P a) :
    e.map Neg.neg ∈ twoSkeleton P' a' := by
  subst hP
  obtain ⟨x, y, rfl, h | ⟨C, hC, rfl, hy, hyx, hxy⟩⟩ := he
  · exact ⟨-x, -y, Sym2.map_mk _ _ _, Or.inl (isEdge_neg_iff.2 h)⟩
  · let C' : Face (-P) := ⟨-(C : Set E), C.isFaceOf.neg⟩
    have hC' : C'.rank = 3 := by
      rw [Face.rank_eq_of_coe_eq_neg (F := C) (G := C') rfl]
      exact hC
    refine ⟨-a.apex C, -y, Sym2.map_mk _ _ _, Or.inr ⟨C', hC', ?_, ?_, ?_, ?_⟩⟩
    · exact (hapex C C' hC rfl).symm
    · rw [show (C' : Set E) = -(C : Set E) from rfl, extremePoints_neg]
      exact neg_mem_neg.2 hy
    · exact fun h ↦ hyx (neg_injective h)
    · rwa [isEdge_neg_iff]

/-- Negation maps `B_P` onto `B_{P'}` for `P' = -P`, if the apex of the negative of a 2-face is the
negative of its apex. -/
private theorem image_neg_twoSkeleton_of_apex {P P' : Set E} (a : ApexChoice P)
    (a' : ApexChoice P') (hP : P' = -P)
    (hapex : ∀ (C : Face P) (C' : Face P'), C.rank = 3 → (C' : Set E) = -(C : Set E) →
      a'.apex C' = -a.apex C) :
    (fun e : Sym2 E => e.map Neg.neg) '' twoSkeleton P a = twoSkeleton P' a' := by
  refine Subset.antisymm (fun e ⟨e₀, he₀, he⟩ ↦ he ▸ map_neg_mem_twoSkeleton a a' hP hapex he₀)
    fun e he ↦ ⟨e.map Neg.neg, ?_, map_neg_map_neg e⟩
  refine map_neg_mem_twoSkeleton a' a (by rw [hP, neg_neg]) (fun C' C hC' h ↦ ?_) he
  have hCC' : C.rank = 3 := (Face.rank_eq_of_coe_eq_neg (F := C') (G := C) h).trans hC'
  rw [hapex C C' hCC' (by rw [h, neg_neg]), neg_neg]

/-- A face of a set centred at `0` containing a pair `x, -x` has rank `dim P + 1`. -/
private theorem rank_eq_of_mem_of_neg_mem {P : Set E} (hc : CentralAt 0 P) (G : Face P) {x : E}
    (hx : x ∈ (G : Set E)) (hx' : -x ∈ (G : Set E)) :
    G.rank = Module.finrank ℝ (vectorSpan ℝ P) + 1 := by
  rw [Face.rank_eq_finrank_vectorSpan_add_one G ⟨x, hx⟩,
    show (G : Set E) = P from hc.eq_of_mem_of_neg_mem G.isFaceOf hx hx']

namespace ApexChoice.IsAntipodal

/-- Negation maps `B_F` onto `B_{F'}` for faces `F' = -F`: edges go
to edges, and an antipodal apex choice sends the apex of a 2-face to the apex of its negative. -/
theorem image_neg_twoSkeleton_restrict {P : Set E} {a : ApexChoice P} (ha : a.IsAntipodal)
    {F F' : Face P} (h : (F' : Set E) = -(F : Set E)) :
    (fun e : Sym2 E => e.map Neg.neg) '' twoSkeleton (F : Set E) (a.restrict F) =
      twoSkeleton (F' : Set E) (a.restrict F') :=
  image_neg_twoSkeleton_of_apex _ _ h fun C C' hC hCC' ↦
    ha (F.ofFace C) (F'.ofFace C') hC hCC'

/-- Negation maps `B_P` onto itself for `P` centred at `0` and an antipodal apex choice. -/
theorem image_neg_twoSkeleton {P : Set E} (hc : CentralAt 0 P) {a : ApexChoice P}
    (ha : a.IsAntipodal) :
    (fun e : Sym2 E => e.map Neg.neg) '' twoSkeleton P a = twoSkeleton P a :=
  image_neg_twoSkeleton_of_apex a a hc.neg_eq.symm ha

/-- For `P` centred at `0` of dimension `≥ 3` and an antipodal apex choice, `B_P` is an antipodal
framework. A bar `{x, -x}` lies in an edge or a 2-face, which
contains `0` and so is `P`, of rank `dim P + 1 ≥ 4`. -/
theorem isAntipodal_twoSkeleton {P : Set E} (hc : CentralAt 0 P) {a : ApexChoice P}
    (ha : a.IsAntipodal) (hd : 3 ≤ Module.finrank ℝ (vectorSpan ℝ P)) :
    KalaiD5.IsAntipodal (twoSkeleton P a) where
  map_neg_mem _ he := (ha.image_neg_twoSkeleton hc).subset (mem_image_of_mem _ he)
  map_neg_ne e he hne := by
    obtain ⟨x, y, rfl, h⟩ := he
    rw [Sym2.map_mk, Sym2.eq_iff] at hne
    have hx : -x = x ∨ -x = y := by
      rcases hne with ⟨h1, -⟩ | ⟨h1, -⟩
      exacts [Or.inl h1, Or.inr h1]
    -- a face of `P` containing `x` and `y` contains `x` and `-x`, hence has rank `≥ 4`
    have key : ∀ G : Face P, x ∈ (G : Set E) → y ∈ (G : Set E) → G.rank ≠ 2 ∧ G.rank ≠ 3 :=
      fun G hxG hyG ↦ by
        have hxG' : -x ∈ (G : Set E) := by rcases hx with h | h <;> rw [h] <;> assumption
        rw [rank_eq_of_mem_of_neg_mem hc G hxG hxG']
        omega
    rcases h with h | ⟨C, hC, rfl, hy, -, -⟩
    · obtain ⟨G, hG, hGs⟩ := h
      exact (key G (hGs ▸ left_mem_segment ℝ x y) (hGs ▸ right_mem_segment ℝ x y)).1 hG
    · have hxC := (a.apex_mem C hC).1
      exact (key C hxC hy.1).2 hC

end ApexChoice.IsAntipodal

/-- **Antipodal apex choices exist** (the triangulated two-skeleton): for a polytope `P` centred at
`0` of dimension `≥ 3`. A 2-face `C` contains no pair `x, -x` (it would have rank `dim P + 1 ≥ 4`),
so `C ≠ -C`. Pick a vertex of one member of each pair `{C, -C}` (`exists_transversal_of_involutive`)
and its negative on the other member (`extremePoints_neg`). For `dim P = 2` the statement is false:
`P` is its own 2-face and `0` is not a vertex. -/
theorem ApexChoice.exists_isAntipodal {P : Set E} (hP : PolytopeSet P) (hc : CentralAt 0 P)
    (hd : 3 ≤ Module.finrank ℝ (vectorSpan ℝ P)) : ∃ a : ApexChoice P, a.IsAntipodal := by
  classical
  obtain ⟨b⟩ := ApexChoice.nonempty hP
  -- negation of faces
  let σ : Face P → Face P := fun C ↦ ⟨-(C : Set E), hc.isFaceOf_neg C.isFaceOf⟩
  have hσ : Function.Involutive σ := fun C ↦ SetLike.coe_injective (neg_neg (C : Set E))
  have hσrank : ∀ C, (σ C).rank = C.rank := fun C ↦ Face.rank_eq_of_coe_eq_neg rfl
  have hfix : ∀ C ∈ {C : Face P | C.rank = 3}, σ C ≠ C := by
    intro C (hC : C.rank = 3) h
    obtain ⟨x, hx⟩ : (C : Set E).Nonempty := ne_empty_iff_nonempty.1 fun h' ↦ by
      rw [(Face.rank_eq_zero_iff C).2 h'] at hC
      omega
    have hx' : -x ∈ (C : Set E) := by
      rw [← h]
      exact neg_mem_neg.2 hx
    have := rank_eq_of_mem_of_neg_mem hc C hx hx'
    omega
  obtain ⟨H, -, hH, hcov⟩ := exists_transversal_of_involutive hσ
    (S := {C : Face P | C.rank = 3}) (fun C hC ↦ (hσrank C).trans hC) hfix
  refine ⟨⟨fun C ↦ if C ∈ H then b.apex C else -b.apex (σ C), fun C hC ↦ ?_⟩, ?_⟩
  · split_ifs with h
    · exact b.apex_mem C hC
    · have h' := b.apex_mem (σ C) ((hσrank C).trans hC)
      rw [show ((σ C : Face P) : Set E) = -(C : Set E) from rfl, extremePoints_neg] at h'
      exact h'
  · intro C C' hC hCC'
    obtain rfl : C' = σ C := SetLike.coe_injective hCC'
    dsimp only
    by_cases h : C ∈ H
    · rw [ite_eq_left h, ite_eq_right (hH C h), hσ C]
    · rw [ite_eq_right h, ite_eq_left ((hcov C hC).resolve_left h), neg_neg]

namespace CentralAt

/-- For a proper face `F` of `P` centred at `0` and `F' = -F`, no bar lies in both `B_F` and
`B_{F'}`: its endpoints would lie in `F ∩ -F = ∅`. -/
theorem twoSkeleton_restrict_inter_neg_eq_empty {P : Set E} (hc : CentralAt 0 P)
    (a : ApexChoice P) {F F' : Face P} (h : (F' : Set E) = -(F : Set E))
    (hF : (F : Set E) ≠ P) :
    twoSkeleton (F : Set E) (a.restrict F) ∩ twoSkeleton (F' : Set E) (a.restrict F') = ∅ := by
  refine eq_empty_of_forall_notMem fun e ⟨he, he'⟩ ↦ ?_
  induction e using Sym2.ind with
  | mk x y =>
    have hx := (mem_extremePoints_of_mem_twoSkeleton he (Sym2.mem_mk_left x y)).1
    have hx' := (mem_extremePoints_of_mem_twoSkeleton he' (Sym2.mem_mk_left x y)).1
    rw [h] at hx'
    have := hc.inter_neg_eq_empty F.isFaceOf hF
    exact (this ▸ (⟨hx, hx'⟩ : x ∈ (F : Set E) ∩ -(F : Set E)) : x ∈ (∅ : Set E))

/-- For a proper face `F` of `P` centred at `0`, no bar of `B_F` has its negative in `B_F`; this is
the hypothesis `hH` of `IsAntipodal.exists_signedExt` for `H = B_F`. -/
theorem map_neg_notMem_twoSkeleton_restrict {P : Set E} (hc : CentralAt 0 P) (a : ApexChoice P)
    {F : Face P} (hF : (F : Set E) ≠ P) :
    ∀ e ∈ twoSkeleton (F : Set E) (a.restrict F),
      e.map Neg.neg ∉ twoSkeleton (F : Set E) (a.restrict F) := by
  intro e he he'
  induction e using Sym2.ind with
  | mk x y =>
    have hx := (mem_extremePoints_of_mem_twoSkeleton he (Sym2.mem_mk_left x y)).1
    have hx' := (mem_extremePoints_of_mem_twoSkeleton he'
      (by rw [Sym2.map_mk]; exact Sym2.mem_mk_left (-x) (-y))).1
    exact hF (hc.eq_of_mem_of_neg_mem F.isFaceOf hx hx')

end CentralAt

end KalaiD5
