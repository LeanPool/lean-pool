/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.Geometry

/-!
# Transfer from one triangle to all planar convex bodies

Three vertices forming an affine basis describe a full-dimensional triangle
in the plane. The affine equivalence below sends corresponding vertices and
their convex hulls to each other. The gap implication states explicitly what
must be supplied by the planar literature and by affine transport of the
Crofton deficit.
-/

@[expose] public section

namespace OpaqueSets

open Set

/-- Affine coordinates determined by corresponding basis vertices give an
explicit affine equivalence between the two simplex hulls. -/
theorem affineBasis_hull_transport {I V : Type*} [AddCommGroup V] [Module ℝ V]
    (b c : AffineBasis I ℝ V) (i₀ : I) :
    ∃ e : V ≃ᵃ[ℝ] V, (∀ i, e (b i) = c i) ∧
      e '' convexHull ℝ (Set.range b) = convexHull ℝ (Set.range c) := by
  classical
  let A := (b.basisOf i₀).equiv (c.basisOf i₀) (Equiv.refl _)
  let e := AffineEquiv.ofLinearEquiv A (b i₀) (c i₀)
  have hver (i : I) : e (b i) = c i := by
    by_cases hi : i = i₀
    · subst i
      simp [e]
    · let j : {i : I // i ≠ i₀} := ⟨i, hi⟩
      have hA : A ((b.basisOf i₀) j) = (c.basisOf i₀) j := by
        dsimp only [A]
        rw [Module.Basis.equiv_apply]
        rfl
      have hd : A (b i -ᵥ b i₀) = c i -ᵥ c i₀ := by
        simpa only [AffineBasis.basisOf_apply] using hA
      simp only [e, AffineEquiv.ofLinearEquiv_apply, hd, vsub_vadd]
  refine ⟨e, hver, ?_⟩
  have hvertices : e '' Set.range b = Set.range c := by
    ext x
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, (hver i).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨b i, ⟨i, rfl⟩, hver i⟩
  calc
    e '' convexHull ℝ (Set.range b) = convexHull ℝ (e '' Set.range b) :=
      e.toAffineMap.image_convexHull _
    _ = _ := congrArg (convexHull ℝ) hvertices

/-- A positive gap for one triangle and the nontriangle bound imply positivity
for every full-dimensional planar body, given positive affine transport on the
chosen triangle. Izumi supplies the reference gap when the basis vertices form
a unit equilateral triangle. No restriction on eccentricity is needed. -/
theorem allPlanarGaps_of_oneTriangle (b : AffineBasis (Fin 3) ℝ (Space 2))
    (hseed : 0 < planarJonesGap (convexHull ℝ (Set.range b)))
    (htransport : ∀ e : Space 2 ≃ᵃ[ℝ] Space 2, ∃ q : ℝ, 0 < q ∧
      q * planarJonesGap (convexHull ℝ (Set.range b)) ≤
        planarJonesGap (e '' convexHull ℝ (Set.range b)))
    (hnontriangle : ∀ K : Set (Space 2), FullBody K →
      (∀ c : AffineBasis (Fin 3) ℝ (Space 2), K ≠ convexHull ℝ (Set.range c)) →
      0 < planarJonesGap K) :
    ∀ K : Set (Space 2), FullBody K → 0 < planarJonesGap K := by
  classical
  intro K hK
  by_cases h : ∃ c : AffineBasis (Fin 3) ℝ (Space 2), K = convexHull ℝ (Set.range c)
  · obtain ⟨c, rfl⟩ := h
    obtain ⟨e, _, he⟩ := affineBasis_hull_transport b c (0 : Fin 3)
    obtain ⟨q, hq, hle⟩ := htransport e
    rw [he] at hle
    exact (mul_pos hq hseed).trans_le hle
  · exact hnontriangle K hK (fun c he => h ⟨c, he⟩)

end OpaqueSets
