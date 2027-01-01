/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.Face

/-!
# Vertices of polytopes; faces of polytopes are polytopes

For a polytope `P` in an arbitrary real vector space (no topology, no finite dimension), the set of
extreme points `V(P)` is finite and `P = conv V(P)`. No Krein–Milman theorem is used: a presenting
finite set of minimal cardinality consists of extreme points (`mem_extremePoints_convexHull`), so
it is contained in `V(P)`, which in turn is contained in every presenting set. Consequently a
nonempty polytope has a vertex, every face of a polytope is a polytope with vertex set
`F ∩ V(P)`, and a face of `P` contained in a face `F` is a face of `F`.
-/

@[expose] public section

open Set

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P F G : Set E}

/-- A point of a finite (or any) set `S` that is not in the convex hull of the other points of `S`
is an extreme point of `conv S`. -/
private theorem mem_extremePoints_convexHull_of_notMem {S : Set E} {s : E} (hs : s ∈ S)
    (h : s ∉ convexHull ℝ (S \ {s})) : s ∈ Set.extremePoints ℝ (convexHull ℝ S) := by
  rw [mem_extremePoints]
  refine ⟨subset_convexHull ℝ S hs, fun x hx y hy hxy ↦ ?_⟩
  rcases (S \ {s}).eq_empty_or_nonempty with he | hne
  · have hSs : S ⊆ {s} := fun z hz ↦ by
      by_contra hzs
      exact (he.subset ⟨hz, hzs⟩).elim
    have hP : convexHull ℝ S ⊆ {s} := convexHull_min hSs (convex_singleton s)
    exact ⟨hP hx, hP hy⟩
  have hP : convexHull ℝ S = convexJoin ℝ {s} (convexHull ℝ (S \ {s})) := by
    rw [← convexHull_insert hne, insert_sdiff_singleton, insert_eq_of_mem hs]
  rw [hP, mem_convexJoin] at hx hy
  obtain ⟨u₁, hu₁, q₁, hq₁, a₁, b₁, ha₁, hb₁, hab₁, rfl⟩ := hx
  obtain ⟨u₂, hu₂, q₂, hq₂, a₂, b₂, ha₂, hb₂, hab₂, rfl⟩ := hy
  rw [mem_singleton_iff] at hu₁ hu₂
  subst u₁ u₂
  obtain ⟨c, d, hc, hd, hcd, hs'⟩ := hxy
  -- `s = (c a₁ + d a₂) s + c b₁ q₁ + d b₂ q₂`
  have hσ : 0 ≤ c * b₁ + d * b₂ := by positivity
  rcases hσ.eq_or_lt with hσ0 | hσpos
  · have hb₁0 : b₁ = 0 := by
      by_contra hne
      have : 0 < c * b₁ := mul_pos hc (lt_of_le_of_ne hb₁ (Ne.symm hne))
      nlinarith [mul_nonneg hd.le hb₂]
    have hb₂0 : b₂ = 0 := by
      by_contra hne
      have : 0 < d * b₂ := mul_pos hd (lt_of_le_of_ne hb₂ (Ne.symm hne))
      nlinarith [mul_nonneg hc.le hb₁]
    subst hb₁0 hb₂0
    have ha₁1 : a₁ = 1 := by linarith
    have ha₂1 : a₂ = 1 := by linarith
    subst ha₁1 ha₂1
    simp
  · exfalso
    apply h
    have hτ : c * a₁ + d * a₂ + (c * b₁ + d * b₂) = 1 := by
      have h₁ : c * a₁ + c * b₁ = c := by rw [← mul_add, hab₁, mul_one]
      have h₂ : d * a₂ + d * b₂ = d := by rw [← mul_add, hab₂, mul_one]
      linarith
    have key : (c * b₁ + d * b₂) • s = (c * b₁) • q₁ + (d * b₂) • q₂ := by
      have : (c * b₁ + d * b₂) = 1 - (c * a₁ + d * a₂) := by linarith
      rw [this]
      linear_combination (norm := module) (-1 : ℝ) • hs'
    have hq : ((c * b₁) / (c * b₁ + d * b₂)) • q₁ + ((d * b₂) / (c * b₁ + d * b₂)) • q₂ ∈
        convexHull ℝ (S \ {s}) :=
      convex_convexHull ℝ _ hq₁ hq₂ (by positivity) (by positivity) (by field_simp)
    have hs₀ : s = (c * b₁ + d * b₂)⁻¹ • ((c * b₁) • q₁ + (d * b₂) • q₂) := by
      rw [← key, smul_smul, inv_mul_cancel₀ hσpos.ne', one_smul]
    refine (congrArg (· ∈ convexHull ℝ (S \ {s})) hs₀).mpr ?_
    simpa only [smul_add, smul_smul, div_eq_inv_mul] using hq

/-- Every finite set `S` has `conv S ⊆ conv V(conv S)`: induct on `S`, dropping a point lying in
the convex hull of the others, until every point is extreme. -/
private theorem convexHull_subset_convexHull_extremePoints (S : Finset E) :
    convexHull ℝ (S : Set E) ⊆ convexHull ℝ (Set.extremePoints ℝ (convexHull ℝ (S : Set E))) := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hall : ∀ x ∈ S, x ∉ convexHull ℝ ((S : Set E) \ {x})
    · exact convexHull_mono fun x hx ↦ mem_extremePoints_convexHull_of_notMem hx (hall x hx)
    · push Not at hall
      obtain ⟨x, hxS, hx⟩ := hall
      have hsub : S.erase x ⊂ S := Finset.erase_ssubset hxS
      have hcoe : ((S.erase x : Finset E) : Set E) = (S : Set E) \ {x} := Finset.coe_erase x S
      have heq : convexHull ℝ (S : Set E) = convexHull ℝ ((S.erase x : Finset E) : Set E) := by
        refine subset_antisymm (convexHull_min (fun y hy ↦ ?_) (convex_convexHull ℝ _))
          (convexHull_mono (by rw [hcoe]; exact sdiff_subset))
        rw [hcoe]
        by_cases hyx : y = x
        · rwa [hyx]
        · exact subset_convexHull ℝ _ ⟨hy, hyx⟩
      rw [heq]
      exact ih _ hsub

namespace PolytopeSet

/-- The vertex set of a polytope is finite: the extreme points
of `conv S` lie in `S`. -/
theorem extremePoints_finite (hP : PolytopeSet P) : (Set.extremePoints ℝ P).Finite := by
  obtain ⟨S, rfl⟩ := hP
  exact S.finite_toSet.subset extremePoints_convexHull_subset

/-- A polytope is the convex hull of its vertices. No
topology is used: see `convexHull_subset_convexHull_extremePoints`. -/
theorem convexHull_extremePoints (hP : PolytopeSet P) :
    convexHull ℝ (Set.extremePoints ℝ P) = P := by
  obtain ⟨S, rfl⟩ := hP
  exact subset_antisymm (convexHull_min extremePoints_subset (convex_convexHull ℝ _))
    (convexHull_subset_convexHull_extremePoints S)

/-- A nonempty polytope has a vertex. -/
theorem extremePoints_nonempty (hP : PolytopeSet P) (hne : P.Nonempty) :
    (Set.extremePoints ℝ P).Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  have := hP.convexHull_extremePoints
  rw [h, convexHull_empty] at this
  exact hne.ne_empty this.symm

end PolytopeSet

namespace IsFaceOf

/-- A face of a polytope is a polytope: `F = conv (S ∩ F)`. -/
theorem polytopeSet (hP : PolytopeSet P) (hF : IsFaceOf F P) : PolytopeSet F := by
  classical
  obtain ⟨S, rfl⟩ := hP
  exact ⟨S.filter (· ∈ F), by
    rw [Finset.coe_filter]
    exact hF.eq_convexHull_inter⟩

/-- The vertices of a face `F` of `P` are the vertices of `P` lying in `F`. -/
theorem extremePoints_eq (hF : IsFaceOf F P) :
    Set.extremePoints ℝ F = F ∩ Set.extremePoints ℝ P :=
  hF.isExtreme.extremePoints_eq

/-- A face of `P` contained in a face `F` of `P` is a face of `F`. -/
theorem of_subset (hG : IsFaceOf G P) (hF : IsFaceOf F P) (h : G ⊆ F) : IsFaceOf G F :=
  ⟨hG.convex, ⟨h, fun _ hx _ hy _ hz hzs ↦
    hG.isExtreme.left_mem_of_mem_openSegment (hF.isExtreme.subset hx)
      (hF.isExtreme.subset hy) hz hzs⟩⟩

end IsFaceOf

end KalaiD5
