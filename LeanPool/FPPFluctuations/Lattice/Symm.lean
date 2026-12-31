/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Defs
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.Symmetry

/-!
# Symmetries of the planar time constant

A signed permutation of the lattice preserves the i.i.d. law and intertwines passage
times. Almost-sure limit uniqueness gives invariance at vertices, and extensionality
of norms on lattice points extends it to real points.
-/

public section

open MeasureTheory Filter
open scoped NNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

private theorem timeConstant_point_signedPerm {m : ℕ} {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] {P : Measure (Config m)} [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) {μ : PtNorm m} (hμ : IsTimeConstant P μ)
    (σ : Equiv.Perm (Option (Fin m))) (s : Option (Fin m) → ℤ)
    (hs : ∀ k, s k = 1 ∨ s k = -1) (z : Vertex m) :
    μ.val (point (signedPerm σ s z)) = μ.val (point z) := by
  let g := signedPermIso (σ := σ) (s := s) hs
  have hg (x : Vertex m) : g x = signedPerm σ s x := rfl
  have hsquare (k : Option (Fin m)) : s k * s k = 1 := by
    rcases hs k with hk | hk <;> simp [hk]
  let e := signedPermEquiv (σ := σ) (s := s) hsquare
  have hsmul (n : ℕ) : g (n • z) = n • g z := map_nsmul e n z
  have hzero : g 0 = 0 := (hg 0).trans (signedPerm_zero σ s)
  have htransport := (IsIIDWeights.measurePreserving_transport hP g).quasiMeasurePreserving.ae
    (hμ z)
  obtain ⟨ω, h₁, h₂⟩ := ((hμ (g z)).and htransport).exists
  refine tendsto_nhds_unique h₁ (h₂.congr fun n => ?_)
  rw [passageTime_transport, hzero, hsmul]

private theorem timeConstant_signedPermPt_coord {m : ℕ} (σ : Equiv.Perm (Option (Fin m)))
    (ε : Option (Fin m) → ℝ) (x : Pt m) (k : Option (Fin m)) :
    ptCoord (signedPermPt σ ε x) k = ε k * ptCoord x (σ k) :=
  congrFun (ptCoord_ptOfCoord _) k

private theorem timeConstant_signedPermPt {m : ℕ} {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] {P : Measure (Config m)} [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) {μ : PtNorm m} (hμ : IsTimeConstant P μ)
    (σ : Equiv.Perm (Option (Fin m))) (s : Option (Fin m) → ℤ)
    (hs : ∀ k, s k = 1 ∨ s k = -1) (x : Pt m) :
    μ.val (signedPermPt σ (fun k => (s k : ℝ)) x) = μ.val x := by
  let L := signedPermPt σ (fun k => (s k : ℝ))
  have hcoord (y : Pt m) (k : Option (Fin m)) :
      ptCoord (L y) k = (s k : ℝ) * ptCoord y (σ k) :=
    timeConstant_signedPermPt_coord σ _ y k
  have hker (y : Pt m) (hy : L y = 0) : y = 0 := by
    apply ptCoord_injective
    funext j
    have hj := hcoord y (σ.symm j)
    rw [hy, ptCoord_zero, Equiv.apply_symm_apply] at hj
    have hn : (s (σ.symm j) : ℝ) ≠ 0 := by
      rcases hs (σ.symm j) with hk | hk <;> simp [hk]
    rw [ptCoord_zero]
    exact (mul_eq_zero.mp hj.symm).resolve_left hn
  let μ' : PtNorm m := ⟨μ.val.comp L, fun y hy => hker y (μ.property _ hy)⟩
  have hpoint (z : Vertex m) : L (point z) = point (signedPerm σ s z) := by
    apply ptCoord_injective
    funext k
    simp only [hcoord, ptCoord_point, vertexCoord_signedPerm, Int.cast_mul]
  have hnorm : μ' = μ := ptNorm_ext_of_point fun z => by
    change μ.val (L (point z)) = μ.val (point z)
    rw [hpoint]
    exact timeConstant_point_signedPerm hP hμ σ s hs z
  exact congrArg (fun ν : PtNorm m => ν.val x) hnorm

/-- The time constant is invariant under the swap of the two coordinates. -/
theorem timeConstant_swap (F : Measure ℝ≥0) [IsProbabilityMeasure F] (P : Measure (Config 1))
    [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (a b : ℝ) : μ.val (pt2 a b) = μ.val (pt2 b a) := by
  classical
  let σ : Equiv.Perm (Option (Fin 1)) := Equiv.swap none (some 0)
  have he : signedPermPt σ (fun _ => ((1 : ℤ) : ℝ)) (pt2 a b) = pt2 b a := by
    apply ptCoord_injective
    funext k
    rw [timeConstant_signedPermPt_coord]
    rcases k with _ | k
    · simp only [σ, Equiv.swap_apply_left, Int.cast_one, one_mul]
      rfl
    · have hk : k = 0 := Subsingleton.elim _ _
      subst k
      simp only [σ, Equiv.swap_apply_right, Int.cast_one, one_mul]
      rfl
  simpa only [he] using
    (timeConstant_signedPermPt hP hμ σ (fun _ => 1) (fun _ => Or.inl rfl) (pt2 a b)).symm

/-- The time constant is invariant under the reflection of the second coordinate. -/
theorem timeConstant_refl (F : Measure ℝ≥0) [IsProbabilityMeasure F] (P : Measure (Config 1))
    [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (a b : ℝ) : μ.val (pt2 a b) = μ.val (pt2 a (-b)) := by
  let s : Option (Fin 1) → ℤ := fun k => k.elim 1 (fun _ => -1)
  have hs (k : Option (Fin 1)) : s k = 1 ∨ s k = -1 := by
    cases k
    · exact Or.inl rfl
    · exact Or.inr rfl
  have he : signedPermPt (Equiv.refl _) (fun k => (s k : ℝ)) (pt2 a b) = pt2 a (-b) := by
    apply ptCoord_injective
    funext k
    rw [timeConstant_signedPermPt_coord]
    cases k with
    | none =>
      change ((1 : ℤ) : ℝ) * a = a
      rw [Int.cast_one, one_mul]
    | some k =>
      change ((-1 : ℤ) : ℝ) * b = -b
      rw [Int.cast_neg, Int.cast_one, neg_one_mul]
  simpa only [he] using
    (timeConstant_signedPermPt hP hμ (Equiv.refl _) s hs (pt2 a b)).symm

end FPPLattice
