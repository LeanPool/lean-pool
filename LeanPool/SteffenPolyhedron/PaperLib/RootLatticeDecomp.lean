/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
/- Copied from PaperLib, https://github.com/google-deepmind/formal-papers, tag v4.36.0,
commit 73c76b4ba5589d4214cc55baeacc7d3984d29c86:
  `PaperLib/LinearAlgebra/IntegralLattice/RootLatticeDecomp.lean`.
Modified for Lean Pool: module paths. -/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

import TauCeti.LinearAlgebra.RootSystem.ClassicalTypeD
import TauCeti.LinearAlgebra.RootSystem.FiniteType.SimpleGraph

/-!
# Simple Root Bases and ADE Decomposition of Euclidean Even Root Lattices

An even integral root lattice in a real inner product space `E` is a full-rank `ℤ`-submodule
`L ≤ E` with integer pairwise inner products, even integer squared norms, and generated over `ℤ`
by its root set `Φ = {α ∈ L | ‖α‖² = 2}` (`Submodule.IsEvenRootLattice`).

In finite dimension `d = Module.finrank ℝ E`:
1. The root set `Φ` is uniformly `√2`-separated inside the compact closed ball of radius `√2`,
   hence finite (`Submodule.IsEvenRootLattice.finite_roots`).
2. Avoiding the finitely many root hyperplanes yields a positive root system `Φ⁺` whose
   indecomposable elements `Δ` form an `ℝ`-basis of `E` and a `ℤ`-basis of `L` with
   `‖α‖² = 2` and `⟪α, β⟫_ℝ ∈ {0, -1}` for distinct `α, β ∈ Δ`
   (`Submodule.IsEvenRootLattice.exists_simpleRootBasis`).
3. Reusing `TauCeti`'s Dynkin classification of positive definite simply-laced graph Cartan
   matrices (`SimpleGraph.posDef_graphCartanMatrix_iff` in
   `TauCeti.LinearAlgebra.RootSystem.FiniteType.SimpleGraph`) and the classical Bourbaki models
   (`TauCeti.LinearAlgebra.RootSystem.ClassicalTypeD`), every nontrivial (`1 ≤ d`) even root
   lattice is either orthogonally reducible into positive-dimensional sublattices, isometric to
   the zero-sum coordinate lattice `A_d` inside `EuclideanSpace.zeroSumHyperplane (d + 1)`,
   isometric to the checkerboard lattice `D_d` (`4 ≤ d`) inside `EuclideanSpace ℝ (Fin d)`, or
   of exceptional type `E` with `d ∈ {6, 7, 8}` (`Submodule.IsEvenRootLattice.reducible_or_ade`).

## Main declarations

* `Submodule.IsEvenRootLattice`, `Submodule.isEvenRootLattice_def`,
  `Submodule.isEvenRootLattice_map_linearIsometryEquiv_iff`,
  `Submodule.isEvenRootLattice_span_of_norm_sq_eq_two`,
  `Submodule.isEvenRootLattice_span_of_dist_sq_mem_two_four`: canonical predicate, projections,
  isometry invariance, and constructors from norm-`2` sets and connected `{2, 4}`-distance sets.
* `EuclideanSpace.zeroSumHyperplane`, `EuclideanSpace.mem_zeroSumHyperplane_iff`: zero-sum
  hyperplane in `EuclideanSpace ℝ (Fin n)` hosting the coordinate model of `A_{n-1}`.
* `Submodule.IsEvenRootLattice.finite_roots`,
  `Submodule.IsEvenRootLattice.exists_simpleRootBasis`: finiteness of roots and existence of a
  simple root `ℝ`-basis / `ℤ`-basis with Gram entries `2` on the diagonal and `0` or `-1` off
  the diagonal.
* `Submodule.IsEvenRootLattice.reducible_or_ade`: Witt / ADE orthogonal decomposition and direct
  coordinate-model classification into reducible, `A_d`, `D_d` (`4 ≤ d`), or `E_6 / E_7 / E_8`.
* `Submodule.typeATwoRootLattice`, `Submodule.isEvenRootLattice_typeATwoRootLattice`,
  `Submodule.stdIntLatticeTwo`, `Submodule.not_isEvenRootLattice_stdIntLatticeTwo`,
  `Submodule.aOneOrthAOneLattice`, `Submodule.isEvenRootLattice_aOneOrthAOneLattice`,
  `Submodule.reducible_aOneOrthAOneLattice`: `[Nontrivial]` positive, negative, and reducible
  witnesses.
-/

public section

open scoped InnerProductSpace

/-- Helper: every `ℤ`-linear combination of elements of `S` lies in `Submodule.span ℝ S`. -/
private theorem mem_span_real_of_mem_span_int {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} {x : E} (hx : x ∈ Submodule.span ℤ S) : x ∈ Submodule.span ℝ S := by
  induction hx using Submodule.span_induction with
  | mem a ha => exact Submodule.subset_span ha
  | zero => exact Submodule.zero_mem _
  | add a b _ _ iha ihb => exact Submodule.add_mem _ iha ihb
  | smul c a _ iha =>
    rw [← Int.cast_smul_eq_zsmul ℝ]
    exact Submodule.smul_mem _ _ iha

/-! ## Section 1: Zero-sum hyperplane and `IsEvenRootLattice` -/

namespace EuclideanSpace

/-- The zero-sum hyperplane `{z ∈ ℝⁿ | ∑ᵢ zᵢ = 0}` inside `EuclideanSpace ℝ (Fin n)`, hosting
the classical coordinate model of the type `A_{n-1}` root lattice. -/
def zeroSumHyperplane (n : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) where
  carrier := {z | ∑ i : Fin n, z i = 0}
  add_mem' {x y} hx hy := by
    change ∑ i : Fin n, (x + y) i = 0
    simp only [PiLp.add_apply, Finset.sum_add_distrib]
    rw [hx, hy, add_zero]
  zero_mem' := by
    change ∑ i : Fin n, (0 : EuclideanSpace ℝ (Fin n)) i = 0
    simp
  smul_mem' c x hx := by
    change ∑ i : Fin n, (c • x) i = 0
    simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [hx, mul_zero]

theorem zeroSumHyperplane_def (n : ℕ) :
    (zeroSumHyperplane n : Set (EuclideanSpace ℝ (Fin n))) = {z | ∑ i : Fin n, z i = 0} := (rfl)

@[simp, grind =]
theorem mem_zeroSumHyperplane_iff {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    z ∈ zeroSumHyperplane n ↔ ∑ i : Fin n, z i = 0 := Iff.rfl

end EuclideanSpace

namespace Submodule

section Basic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A `ℤ`-submodule `L` of a real inner product space `E` is an **even integral root lattice**
if it spans `E` over `ℝ`, has integer pairwise inner products, has even integer squared norms,
and is generated over `ℤ` by its root set `{α ∈ L | ‖α‖² = 2}`. -/
def IsEvenRootLattice (L : Submodule ℤ E) : Prop :=
  Submodule.span ℝ (L : Set E) = ⊤ ∧
  (∀ x ∈ L, ∀ y ∈ L, ∃ m : ℤ, ⟪x, y⟫_ℝ = m) ∧
  (∀ x ∈ L, ∃ m : ℤ, ‖x‖ ^ 2 = 2 * m) ∧
  L = Submodule.span ℤ {α ∈ (L : Set E) | ‖α‖ ^ 2 = 2}

theorem isEvenRootLattice_def (L : Submodule ℤ E) :
    L.IsEvenRootLattice ↔
      Submodule.span ℝ (L : Set E) = ⊤ ∧
      (∀ x ∈ L, ∀ y ∈ L, ∃ m : ℤ, ⟪x, y⟫_ℝ = m) ∧
      (∀ x ∈ L, ∃ m : ℤ, ‖x‖ ^ 2 = 2 * m) ∧
      L = Submodule.span ℤ {α ∈ (L : Set E) | ‖α‖ ^ 2 = 2} := Iff.rfl

namespace IsEvenRootLattice

variable {L : Submodule ℤ E}

theorem span_real_eq_top (hL : L.IsEvenRootLattice) : Submodule.span ℝ (L : Set E) = ⊤ := hL.1

theorem exists_int_inner (hL : L.IsEvenRootLattice) {x y : E} (hx : x ∈ L) (hy : y ∈ L) :
    ∃ m : ℤ, ⟪x, y⟫_ℝ = m := hL.2.1 x hx y hy

theorem exists_two_mul_norm_sq (hL : L.IsEvenRootLattice) {x : E} (hx : x ∈ L) :
    ∃ m : ℤ, ‖x‖ ^ 2 = 2 * m := hL.2.2.1 x hx

theorem eq_span_roots (hL : L.IsEvenRootLattice) :
    L = Submodule.span ℤ {α ∈ (L : Set E) | ‖α‖ ^ 2 = 2} := hL.2.2.2

/-- Two roots `α, β` of an even root lattice with `α ≠ β` and `α ≠ -β` satisfy
`⟪α, β⟫_ℝ ∈ {-1, 0, 1}`. -/
theorem inner_eq_neg_one_or_zero_or_one (hL : L.IsEvenRootLattice) {α β : E}
    (hαL : α ∈ L) (hα2 : ‖α‖ ^ 2 = 2) (hβL : β ∈ L) (hβ2 : ‖β‖ ^ 2 = 2)
    (hne : α ≠ β) (hneNeg : α ≠ -β) :
    ⟪α, β⟫_ℝ = -1 ∨ ⟪α, β⟫_ℝ = 0 ∨ ⟪α, β⟫_ℝ = 1 := by
  obtain ⟨m, hm⟩ := hL.exists_int_inner hαL hβL
  have hsub : 0 < ‖α - β‖ ^ 2 := by
    have : 0 < ‖α - β‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    positivity
  have hadd : 0 < ‖α + β‖ ^ 2 := by
    have : 0 < ‖α + β‖ := norm_pos_iff.mpr (fun h ↦ hneNeg (eq_neg_of_add_eq_zero_left h))
    positivity
  rw [norm_sub_sq_real, hα2, hβ2, hm] at hsub
  rw [norm_add_sq_real, hα2, hβ2, hm] at hadd
  have hm_lt : (m : ℝ) < 2 := by linarith
  have hm_gt : (-2 : ℝ) < (m : ℝ) := by linarith
  have hm_int_lt : m < 2 := by exact_mod_cast hm_lt
  have hm_int_gt : -2 < m := by exact_mod_cast hm_gt
  have hcases : m = -1 ∨ m = 0 ∨ m = 1 := by omega
  rcases hcases with rfl | rfl | rfl <;> simp [hm]

end IsEvenRootLattice

/-- `IsEvenRootLattice` is invariant under linear isometry equivalences. -/
theorem isEvenRootLattice_map_linearIsometryEquiv_iff {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (φ : E ≃ₗᵢ[ℝ] F) (L : Submodule ℤ E) :
    (L.map (φ.toLinearMap.restrictScalars ℤ)).IsEvenRootLattice ↔ L.IsEvenRootLattice := by
  let fZ : E ≃ₗ[ℤ] F := φ.toLinearEquiv.restrictScalars ℤ
  have hmap_eq : L.map (φ.toLinearMap.restrictScalars ℤ) = L.map fZ.toLinearMap := rfl
  have hmem (y : F) : y ∈ L.map fZ.toLinearMap ↔ φ.symm y ∈ L := by
    simp only [Submodule.mem_map, fZ, LinearEquiv.coe_toLinearMap,
      LinearEquiv.restrictScalars_apply, LinearIsometryEquiv.coe_toLinearEquiv]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ by rw [← hxy, φ.symm_apply_apply]; exact hx,
      fun h ↦ ⟨φ.symm y, h, φ.apply_symm_apply y⟩⟩
  have hspan_iff : Submodule.span ℝ ((L.map fZ.toLinearMap : Submodule ℤ F) : Set F) = ⊤ ↔
      Submodule.span ℝ (L : Set E) = ⊤ := by
    have himg : ((L.map fZ.toLinearMap : Submodule ℤ F) : Set F) =
        φ.toLinearMap '' (L : Set E) := by
      ext y
      simp only [SetLike.mem_coe, hmem, Set.mem_image, LinearIsometryEquiv.coe_toLinearEquiv,
        LinearEquiv.coe_toLinearMap]
      exact ⟨fun h ↦ ⟨φ.symm y, h, φ.apply_symm_apply y⟩,
        fun ⟨x, hx, hxy⟩ ↦ by
          have hxy' : φ x = y := hxy
          rw [← hxy', φ.symm_apply_apply]; exact hx⟩
    rw [himg, ← Submodule.map_span φ.toLinearMap (L : Set E)]
    constructor
    · intro h
      refine eq_top_iff.mpr fun x _ ↦ ?_
      have hmem' : φ x ∈ Submodule.map φ.toLinearMap (Submodule.span ℝ (L : Set E)) := by
        rw [h]; trivial
      obtain ⟨x', hx', hxx'⟩ := Submodule.mem_map.mp hmem'
      exact φ.injective hxx' ▸ hx'
    · intro h
      rw [h, Submodule.map_top, LinearMap.range_eq_top]
      exact φ.surjective
  have hinner_iff :
      (∀ x ∈ L.map fZ.toLinearMap, ∀ y ∈ L.map fZ.toLinearMap, ∃ m : ℤ, ⟪x, y⟫_ℝ = m) ↔
      (∀ x ∈ L, ∀ y ∈ L, ∃ m : ℤ, ⟪x, y⟫_ℝ = m) := by
    constructor
    · intro h x hx y hy
      have hx' : φ x ∈ L.map fZ.toLinearMap := (hmem _).mpr (by simpa using hx)
      have hy' : φ y ∈ L.map fZ.toLinearMap := (hmem _).mpr (by simpa using hy)
      simpa [φ.inner_map_map] using h (φ x) hx' (φ y) hy'
    · intro h x hx y hy
      have := h (φ.symm x) ((hmem x).mp hx) (φ.symm y) ((hmem y).mp hy)
      simpa [φ.symm.inner_map_map] using this
  have hnorm_iff :
      (∀ x ∈ L.map fZ.toLinearMap, ∃ m : ℤ, ‖x‖ ^ 2 = 2 * m) ↔
      (∀ x ∈ L, ∃ m : ℤ, ‖x‖ ^ 2 = 2 * m) := by
    constructor
    · intro h x hx
      have hx' : φ x ∈ L.map fZ.toLinearMap := (hmem _).mpr (by simpa using hx)
      simpa [φ.norm_map] using h (φ x) hx'
    · intro h x hx
      simpa [φ.symm.norm_map] using h (φ.symm x) ((hmem x).mp hx)
  have hroots_iff :
      L.map fZ.toLinearMap =
          Submodule.span ℤ {α ∈ (L.map fZ.toLinearMap : Set F) | ‖α‖ ^ 2 = 2} ↔
      L = Submodule.span ℤ {α ∈ (L : Set E) | ‖α‖ ^ 2 = 2} := by
    have himg : {α ∈ (L.map fZ.toLinearMap : Set F) | ‖α‖ ^ 2 = 2} =
        fZ.toLinearMap '' {α ∈ (L : Set E) | ‖α‖ ^ 2 = 2} := by
      ext y
      simp only [Set.mem_ofPred_eq, SetLike.mem_coe, hmem, Set.mem_image,
        LinearEquiv.coe_toLinearMap]
      constructor
      · intro ⟨hyL, hy2⟩
        exact ⟨φ.symm y, ⟨hyL, by simpa [φ.symm.norm_map] using hy2⟩, φ.apply_symm_apply y⟩
      · rintro ⟨x, ⟨hxL, hx2⟩, rfl⟩
        exact ⟨by simpa [fZ] using hxL, by simpa [fZ, φ.norm_map] using hx2⟩
    rw [himg, ← Submodule.map_span fZ.toLinearMap]
    exact ⟨fun h ↦ Submodule.map_injective_of_injective fZ.injective h,
      fun h ↦ congrArg (Submodule.map fZ.toLinearMap) h⟩
  rw [hmap_eq, isEvenRootLattice_def, isEvenRootLattice_def,
    hspan_iff, hinner_iff, hnorm_iff, hroots_iff]

/-- Constructor: any set `S` of squared-norm-`2` vectors spanning `E` over `ℝ` with pairwise
integer inner products generates an even integral root lattice `Submodule.span ℤ S`. -/
theorem isEvenRootLattice_span_of_norm_sq_eq_two {S : Set E}
    (hspan : Submodule.span ℝ S = ⊤)
    (hnorm : ∀ α ∈ S, ‖α‖ ^ 2 = 2)
    (hinner : ∀ α ∈ S, ∀ β ∈ S, ∃ m : ℤ, ⟪α, β⟫_ℝ = m) :
    (Submodule.span ℤ S).IsEvenRootLattice := by
  have hinner_span : ∀ x ∈ Submodule.span ℤ S, ∀ y ∈ Submodule.span ℤ S, ∃ m : ℤ, ⟪x, y⟫_ℝ = m := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem a ha =>
      intro y hy
      induction hy using Submodule.span_induction with
      | mem b hb => exact hinner a ha b hb
      | zero => exact ⟨0, by simp⟩
      | add y₁ y₂ _ _ ih₁ ih₂ =>
        obtain ⟨m₁, hm₁⟩ := ih₁; obtain ⟨m₂, hm₂⟩ := ih₂
        exact ⟨m₁ + m₂, by rw [inner_add_right, hm₁, hm₂]; push_cast; rfl⟩
      | smul c y _ ih =>
        obtain ⟨m, hm⟩ := ih
        exact ⟨c * m, by rw [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right, hm]; push_cast; rfl⟩
    | zero => intro y _; exact ⟨0, by simp⟩
    | add x₁ x₂ _ _ ih₁ ih₂ =>
      intro y hy
      obtain ⟨m₁, hm₁⟩ := ih₁ y hy; obtain ⟨m₂, hm₂⟩ := ih₂ y hy
      exact ⟨m₁ + m₂, by rw [inner_add_left, hm₁, hm₂]; push_cast; rfl⟩
    | smul c x _ ih =>
      intro y hy
      obtain ⟨m, hm⟩ := ih y hy
      exact ⟨c * m, by rw [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left, hm]; push_cast; rfl⟩
  refine ⟨?_, hinner_span, ?_, ?_⟩
  · exact eq_top_iff.mpr (hspan.symm.le.trans (Submodule.span_mono Submodule.subset_span))
  · intro x hx
    induction hx using Submodule.span_induction with
    | mem a ha => exact ⟨1, by rw [hnorm a ha]; norm_num⟩
    | zero => exact ⟨0, by simp⟩
    | add x₁ x₂ hx₁ hx₂ ih₁ ih₂ =>
      obtain ⟨m₁, hm₁⟩ := ih₁; obtain ⟨m₂, hm₂⟩ := ih₂
      obtain ⟨k, hk⟩ := hinner_span x₁ hx₁ x₂ hx₂
      refine ⟨m₁ + k + m₂, ?_⟩
      rw [norm_add_sq_real, hm₁, hm₂, hk]; push_cast; ring
    | smul c x _ ih =>
      obtain ⟨m, hm⟩ := ih
      refine ⟨c ^ 2 * m, ?_⟩
      rw [← Int.cast_smul_eq_zsmul ℝ, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hm]
      push_cast; ring
  · refine le_antisymm (Submodule.span_le.mpr fun α hα ↦ ?_)
      (Submodule.span_le.mpr fun α hα ↦ hα.1)
    exact Submodule.subset_span ⟨Submodule.subset_span hα, hnorm α hα⟩

/-- Constructor from a connected `{2, 4}`-distance configuration: if `X ⊆ E` contains `0`,
spans `E` over `ℝ`, has all distinct pairwise squared distances in `{2, 4}`, and every point of
`X` is reachable from `0` by squared-distance-`2` steps in `X`, then `Submodule.span ℤ X` is an
even integral root lattice. -/
theorem isEvenRootLattice_span_of_dist_sq_mem_two_four {X : Set E}
    (h0 : (0 : E) ∈ X) (hspan : Submodule.span ℝ X = ⊤)
    (hdist : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ‖x - y‖ ^ 2 = 2 ∨ ‖x - y‖ ^ 2 = 4)
    (hconn : ∀ x ∈ X, Relation.ReflTransGen (fun u v : E ↦ u ∈ X ∧ v ∈ X ∧ ‖u - v‖ ^ 2 = 2) 0 x) :
    (Submodule.span ℤ X).IsEvenRootLattice := by
  let S : Set E := {α | ∃ u ∈ X, ∃ v ∈ X, ‖u - v‖ ^ 2 = 2 ∧ α = u - v}
  have hdiff_even (x : E) (hx : x ∈ X) (y : E) (hy : y ∈ X) : ∃ m : ℤ, ‖x - y‖ ^ 2 = 2 * m := by
    rcases eq_or_ne x y with rfl | hne
    · exact ⟨0, by simp⟩
    · rcases hdist x hx y hy hne with h2 | h4
      · exact ⟨1, by push_cast; linarith⟩
      · exact ⟨2, by push_cast; linarith⟩
  have hinnerX (x : E) (hx : x ∈ X) (y : E) (hy : y ∈ X) : ∃ m : ℤ, ⟪x, y⟫_ℝ = m := by
    obtain ⟨a, ha⟩ := hdiff_even x hx 0 h0
    obtain ⟨b, hb⟩ := hdiff_even y hy 0 h0
    obtain ⟨c, hc⟩ := hdiff_even x hx y hy
    rw [sub_zero] at ha hb
    refine ⟨a + b - c, ?_⟩
    have hpol : 2 * ⟪x, y⟫_ℝ = ‖x‖ ^ 2 + ‖y‖ ^ 2 - ‖x - y‖ ^ 2 := by
      linarith [norm_sub_sq_real x y]
    push_cast; linarith
  have hspan_eq : Submodule.span ℤ S = Submodule.span ℤ X := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨u, hu, v, hv, -, rfl⟩
      exact Submodule.sub_mem _ (Submodule.subset_span hu) (Submodule.subset_span hv)
    · intro x hx
      have hreach : ∀ y, Relation.ReflTransGen
          (fun u v : E ↦ u ∈ X ∧ v ∈ X ∧ ‖u - v‖ ^ 2 = 2) 0 y → y ∈ Submodule.span ℤ S := by
        intro y hy
        induction hy with
        | refl => exact Submodule.zero_mem _
        | @tail u v _ huv ih =>
          have hvu : v - u ∈ S := ⟨v, huv.2.1, u, huv.1, by rw [norm_sub_rev]; exact huv.2.2, rfl⟩
          have hv : v = u + (v - u) := by abel
          rw [hv]
          exact Submodule.add_mem _ ih (Submodule.subset_span hvu)
      exact hreach x (hconn x hx)
  rw [← hspan_eq]
  refine isEvenRootLattice_span_of_norm_sq_eq_two ?_ ?_ ?_
  · refine eq_top_iff.mpr (hspan.symm.le.trans (Submodule.span_le.mpr fun x hx ↦ ?_))
    have hxS : x ∈ Submodule.span ℤ S := by rw [hspan_eq]; exact Submodule.subset_span hx
    exact mem_span_real_of_mem_span_int hxS
  · rintro _ ⟨u, -, v, -, h2, rfl⟩; exact h2
  · rintro _ ⟨u₁, hu₁, v₁, hv₁, -, rfl⟩ _ ⟨u₂, hu₂, v₂, hv₂, -, rfl⟩
    obtain ⟨a, ha⟩ := hinnerX u₁ hu₁ u₂ hu₂
    obtain ⟨b, hb⟩ := hinnerX u₁ hu₁ v₂ hv₂
    obtain ⟨c, hc⟩ := hinnerX v₁ hv₁ u₂ hu₂
    obtain ⟨d, hd⟩ := hinnerX v₁ hv₁ v₂ hv₂
    refine ⟨a - b - c + d, ?_⟩
    rw [inner_sub_left, inner_sub_right, inner_sub_right, ha, hb, hc, hd]
    push_cast; ring

end Basic

/-! ## Section 2: Finiteness of roots and existence of a simple root basis -/

section SimpleRootBasis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Helper: every finite set of nonzero vectors in a real inner product space admits a vector
having nonzero inner product with all of them (hyperplane avoidance over infinite `ℝ`). -/
private theorem exists_forall_inner_ne_zero (s : Finset E) (hs : ∀ α ∈ s, α ≠ 0) :
    ∃ v : E, ∀ α ∈ s, ⟪v, α⟫_ℝ ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert α s _ ih =>
    obtain ⟨v₀, hv₀⟩ := ih fun β hβ ↦ hs β (Finset.mem_insert_of_mem hβ)
    by_cases hα0 : ⟪v₀, α⟫_ℝ ≠ 0
    · refine ⟨v₀, fun β hβ ↦ ?_⟩
      rcases Finset.mem_insert.mp hβ with rfl | hβs
      · exact hα0
      · exact hv₀ β hβs
    · push Not at hα0
      let bad : Finset ℝ := insert 0 (s.image fun β ↦ -⟪v₀, β⟫_ℝ / ⟪α, β⟫_ℝ)
      obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
      have ht0 : t ≠ 0 := fun h ↦ ht (h ▸ Finset.mem_insert_self 0 _)
      refine ⟨v₀ + t • α, fun β hβ ↦ ?_⟩
      rcases Finset.mem_insert.mp hβ with rfl | hβs
      · rw [inner_add_left, hα0, zero_add, real_inner_smul_left, real_inner_self_eq_norm_sq]
        have hβne : β ≠ 0 := hs β (Finset.mem_insert_self β s)
        have hpos : 0 < ‖β‖ ^ 2 := by positivity
        exact mul_ne_zero ht0 hpos.ne'
      · rw [inner_add_left, real_inner_smul_left]
        by_cases hαβ : ⟪α, β⟫_ℝ = 0
        · rw [hαβ, mul_zero, add_zero]; exact hv₀ β hβs
        · intro heq
          apply ht
          refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨β, hβs, ?_⟩)
          exact (div_eq_iff hαβ).mpr (by linarith)

/-- Helper: a finite family of vectors lying in an open half-space `{w | 0 < ⟪v, w⟫_ℝ}` with
nonpositive pairwise inner products is `ℝ`-linearly independent. -/
private theorem linearIndependent_of_nonpos_inner_and_pos_dual {ι : Type*} [Finite ι]
    (u : ι → E) (v : E) (hv : ∀ i, 0 < ⟪v, u i⟫_ℝ)
    (hnonpos : ∀ i j, i ≠ j → ⟪u i, u j⟫_ℝ ≤ 0) :
    LinearIndependent ℝ u := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
  let cPos : ι → ℝ := fun i ↦ max (c i) 0
  let cNeg : ι → ℝ := fun i ↦ max (-c i) 0
  have hc_sub (i : ι) : c i = cPos i - cNeg i := by
    simp only [cPos, cNeg]
    rcases le_total (c i) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  let x : E := ∑ i : ι, cPos i • u i
  let y : E := ∑ i : ι, cNeg i • u i
  have hxy : x = y := sub_eq_zero.mp <| by
    simp only [x, y, ← Finset.sum_sub_distrib, ← sub_smul]
    convert hc using 2 with i _
    rw [hc_sub i]
  have hnorm_le : ‖x‖ ^ 2 ≤ 0 := by
    rw [← real_inner_self_eq_norm_sq]
    calc ⟪x, x⟫_ℝ = ⟪x, y⟫_ℝ := by rw [hxy]
      _ = ∑ i : ι, ∑ j : ι, cPos i * cNeg j * ⟪u i, u j⟫_ℝ := by
          simp only [x, y, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ 0 := Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij
      have hzero : cPos i * cNeg i = 0 := by
        simp only [cPos, cNeg]
        rcases le_total (c i) 0 with h | h
        · rw [max_eq_right h, zero_mul]
        · rw [max_eq_right (by linarith : -c i ≤ 0), mul_zero]
      rw [hzero, zero_mul]
    · exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (le_max_right _ _) (le_max_right _ _)) (hnonpos i j hij)
  have hx0 : x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm_le (sq_nonneg _)))
  have hy0 : y = 0 := hxy ▸ hx0
  have hvanish (d : ι → ℝ) (hd0 : ∀ i, 0 ≤ d i) (hsum0 : ∑ i : ι, d i • u i = 0) (i : ι) :
      d i = 0 := by
    have hsum : ∑ j : ι, d j * ⟪v, u j⟫_ℝ = 0 := by
      have := congrArg (fun w ↦ ⟪v, w⟫_ℝ) hsum0
      simpa only [inner_sum, real_inner_smul_right, inner_zero_right] using this
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (hd0 j) (hv j).le).mp hsum i (Finset.mem_univ i)
    exact (mul_eq_zero.mp hterm).resolve_right (hv i).ne'
  intro i
  rw [hc_sub i, hvanish cPos (fun j ↦ le_max_right _ _) hx0 i,
    hvanish cNeg (fun j ↦ le_max_right _ _) hy0 i, sub_self]

namespace IsEvenRootLattice

variable [FiniteDimensional ℝ E] {L : Submodule ℤ E}

/-- **Finiteness of roots.** In a finite-dimensional real inner product space, the set of
norm-squared-`2` vectors of an even integral root lattice is finite. -/
theorem finite_roots (hL : L.IsEvenRootLattice) :
    {α ∈ (L : Set E) | ‖α‖ ^ 2 = 2}.Finite := by
  let Φ : Set E := {α ∈ (L : Set E) | ‖α‖ ^ 2 = 2}
  have hsep : ∀ α ∈ Φ, ∀ β ∈ Φ, α ≠ β → Real.sqrt 2 ≤ dist α β := by
    intro α hα β hβ hne
    obtain ⟨m, hm⟩ := hL.exists_two_mul_norm_sq (Submodule.sub_mem L hα.1 hβ.1)
    have hpos : 0 < ‖α - β‖ ^ 2 := by
      have : 0 < ‖α - β‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      positivity
    have hm1 : 1 ≤ m := by
      have : (0 : ℝ) < (m : ℝ) := by linarith
      have : (0 : ℤ) < m := by exact_mod_cast this
      omega
    have hge2 : (2 : ℝ) ≤ ‖α - β‖ ^ 2 := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      linarith
    rw [dist_eq_norm]
    exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hge2⟩
  have hlt_sqrt2 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hclosed : IsClosed Φ := by
    rw [← closure_subset_iff_isClosed]
    intro x hx
    obtain ⟨α, hαΦ, hαd⟩ := Metric.mem_closure_iff.mp hx (1 / 2) (by norm_num)
    by_cases hxα : x = α
    · exact hxα ▸ hαΦ
    · exfalso
      have hpos : 0 < min (1 / 2 : ℝ) (dist x α) :=
        lt_min (by norm_num) (dist_pos.mpr hxα)
      obtain ⟨β, hβΦ, hβd⟩ := Metric.mem_closure_iff.mp hx _ hpos
      have hne : α ≠ β := fun h ↦ by
        rw [← h] at hβd; exact (lt_min_iff.mp hβd).2.false
      have htri : dist α β ≤ dist α x + dist x β := dist_triangle α x β
      have h1 : dist α x < 1 / 2 := by rwa [dist_comm]
      have h2 : dist x β < 1 / 2 := (lt_min_iff.mp hβd).1
      linarith [hsep α hαΦ β hβΦ hne]
  have hsub : Φ ⊆ Metric.closedBall (0 : E) (Real.sqrt 2) := by
    intro α hα
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (Real.le_sqrt (norm_nonneg α) (by norm_num)).mpr hα.2.le
  have hcomp : IsCompact Φ :=
    (isCompact_closedBall (0 : E) (Real.sqrt 2)).of_isClosed_subset hclosed hsub
  obtain ⟨t, htΦ, htfin, hcov⟩ := hcomp.elim_finite_subcover_image
    (c := fun α : E ↦ Metric.ball α 1) (fun _ _ ↦ Metric.isOpen_ball)
    (fun α hα ↦ Set.mem_biUnion hα (Metric.mem_ball_self (by norm_num)))
  refine htfin.subset fun α hα ↦ ?_
  obtain ⟨β, hβt, hαβ⟩ := Set.mem_iUnion₂.mp (hcov hα)
  have hβΦ : β ∈ Φ := htΦ hβt
  rcases eq_or_ne α β with rfl | hne
  · exact hβt
  · exfalso
    rw [Metric.mem_ball] at hαβ
    linarith [hsep α hα β hβΦ hne]

/-- **Existence of a simple root basis.** Every even integral root lattice `L` in a
finite-dimensional Euclidean space `E` admits an `ℝ`-basis `b : Module.Basis (Fin d) ℝ E`
(where `d = Module.finrank ℝ E`) of roots in `L` that spans `L` over `ℤ` and satisfies
`‖b i‖² = 2` and `⟪b i, b j⟫_ℝ ∈ {0, -1}` for all distinct `i, j`. -/
theorem exists_simpleRootBasis (hL : L.IsEvenRootLattice) :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E,
      (∀ i, b i ∈ L) ∧
      L = Submodule.span ℤ (Set.range b) ∧
      (∀ i, ‖b i‖ ^ 2 = 2) ∧
      (∀ i j, i ≠ j → ⟪b i, b j⟫_ℝ = 0 ∨ ⟪b i, b j⟫_ℝ = -1) := by
  classical
  let Φ : Set E := {α ∈ (L : Set E) | ‖α‖ ^ 2 = 2}
  have hΦfin : Φ.Finite := hL.finite_roots
  let Φfs : Finset E := hΦfin.toFinset
  have hΦne : ∀ α ∈ Φfs, α ≠ 0 := by
    intro α hα h0
    have h2 : ‖α‖ ^ 2 = 2 := (hΦfin.mem_toFinset.mp hα).2
    rw [h0, norm_zero, zero_pow two_ne_zero] at h2
    norm_num at h2
  obtain ⟨v, hv⟩ := exists_forall_inner_ne_zero Φfs hΦne
  have hvΦ : ∀ α ∈ Φ, ⟪v, α⟫_ℝ ≠ 0 := fun α hα ↦ hv α (hΦfin.mem_toFinset.mpr hα)
  let Φpos : Set E := {α ∈ Φ | 0 < ⟪v, α⟫_ℝ}
  have hΦpos_fin : Φpos.Finite := hΦfin.subset fun _ h ↦ h.1
  let Δ : Set E := {α ∈ Φpos | ¬ ∃ β ∈ Φpos, ∃ γ ∈ Φpos, α = β + γ}
  have hΔfin : Δ.Finite := hΦpos_fin.subset fun _ h ↦ h.1
  -- Step 1: Every positive root lies in `Submodule.span ℤ Δ`.
  have hpos_mem_span : ∀ α ∈ Φpos, α ∈ Submodule.span ℤ Δ := by
    let rankFn (α : E) : ℕ :=
      (hΦpos_fin.toFinset.filter fun β ↦ ⟪v, β⟫_ℝ < ⟪v, α⟫_ℝ).card
    have hstrong : ∀ n : ℕ, ∀ α ∈ Φpos, rankFn α = n → α ∈ Submodule.span ℤ Δ := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro α hα hn
        by_cases hαΔ : α ∈ Δ
        · exact Submodule.subset_span hαΔ
        · simp only [Δ, Set.mem_ofPred_eq, hα, true_and, not_not] at hαΔ
          obtain ⟨β, hβ, γ, hγ, hαeq⟩ := hαΔ
          have hvβ : ⟪v, β⟫_ℝ < ⟪v, α⟫_ℝ := by
            rw [hαeq, inner_add_right]; linarith [hγ.2]
          have hvγ : ⟪v, γ⟫_ℝ < ⟪v, α⟫_ℝ := by
            rw [hαeq, inner_add_right]; linarith [hβ.2]
          have hlt_rank (δ : E) (hδ : δ ∈ Φpos) (hvδ : ⟪v, δ⟫_ℝ < ⟪v, α⟫_ℝ) :
              rankFn δ < n := by
            rw [← hn]
            refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
            · intro ω hω
              simp only [Finset.mem_filter] at hω ⊢
              exact ⟨hω.1, hω.2.trans hvδ⟩
            · intro heq
              have hmem : δ ∈ hΦpos_fin.toFinset.filter (fun ω ↦ ⟪v, ω⟫_ℝ < ⟪v, α⟫_ℝ) :=
                Finset.mem_filter.mpr ⟨hΦpos_fin.mem_toFinset.mpr hδ, hvδ⟩
              rw [← heq, Finset.mem_filter] at hmem
              exact lt_irrefl _ hmem.2
          rw [hαeq]
          exact Submodule.add_mem _ (ih (rankFn β) (hlt_rank β hβ hvβ) β hβ rfl)
            (ih (rankFn γ) (hlt_rank γ hγ hvγ) γ hγ rfl)
    intro α hα
    exact hstrong (rankFn α) α hα rfl
  -- Step 2: `L = Submodule.span ℤ Δ` and `Submodule.span ℝ Δ = ⊤`.
  have hL_spanΔ : L = Submodule.span ℤ Δ := by
    refine le_antisymm ?_ (Submodule.span_le.mpr fun α hα ↦ hα.1.1.1)
    rw [hL.eq_span_roots]
    refine Submodule.span_le.mpr fun α hα ↦ ?_
    rcases lt_or_gt_of_ne (hvΦ α hα) with hneg | hpos
    · have hnegΦ : -α ∈ Φpos := ⟨⟨Submodule.neg_mem L hα.1, by simpa using hα.2⟩, by
        rw [inner_neg_right]; linarith⟩
      simpa using Submodule.neg_mem _ (hpos_mem_span (-α) hnegΦ)
    · exact hpos_mem_span α ⟨hα, hpos⟩
  have hspanRΔ : Submodule.span ℝ Δ = ⊤ := by
    refine eq_top_iff.mpr ?_
    rw [← hL.span_real_eq_top]
    refine Submodule.span_le.mpr fun x hx ↦ ?_
    rw [SetLike.mem_coe, hL_spanΔ] at hx
    exact mem_span_real_of_mem_span_int hx
  -- Step 3: Distinct elements of `Δ` have inner product `0` or `-1`.
  have hΔ_inner : ∀ α ∈ Δ, ∀ β ∈ Δ, α ≠ β → ⟪α, β⟫_ℝ = 0 ∨ ⟪α, β⟫_ℝ = -1 := by
    intro α hα β hβ hne
    have hneNeg : α ≠ -β := by
      intro h
      have : 0 < ⟪v, α + β⟫_ℝ := by rw [inner_add_right]; linarith [hα.1.2, hβ.1.2]
      rw [h, neg_add_cancel, inner_zero_right] at this
      exact lt_irrefl 0 this
    rcases hL.inner_eq_neg_one_or_zero_or_one hα.1.1.1 hα.1.1.2 hβ.1.1.1 hβ.1.1.2 hne hneNeg with
      hneg1 | h0 | h1
    · exact Or.inr hneg1
    · exact Or.inl h0
    · exfalso
      have hdiffΦ : α - β ∈ Φ := ⟨Submodule.sub_mem L hα.1.1.1 hβ.1.1.1, by
        rw [norm_sub_sq_real, hα.1.1.2, hβ.1.1.2, h1]; norm_num⟩
      rcases lt_or_gt_of_ne (hvΦ (α - β) hdiffΦ) with hneg | hpos
      · have hβα : β - α ∈ Φpos :=
          ⟨⟨Submodule.sub_mem L hβ.1.1.1 hα.1.1.1, by rw [norm_sub_rev]; exact hdiffΦ.2⟩, by
            rw [inner_sub_right] at hneg ⊢; linarith⟩
        exact hβ.2 ⟨α, hα.1, β - α, hβα, by abel⟩
      · exact hα.2 ⟨β, hβ.1, α - β, ⟨hdiffΦ, hpos⟩, by abel⟩
  -- Step 4: `Δ` is `ℝ`-linearly independent and packages into a `Fin (finrank ℝ E)` basis.
  have : Fintype Δ := hΔfin.fintype
  have hΔ_indep : LinearIndependent ℝ (fun α : Δ ↦ (α : E)) :=
    linearIndependent_of_nonpos_inner_and_pos_dual (fun α : Δ ↦ (α : E)) v (fun α ↦ α.2.1.2)
      fun α β hne ↦ by
        rcases hΔ_inner α α.2 β β.2 (Subtype.coe_ne_coe.mpr hne) with h0 | h1 <;> linarith
  let bΔ : Module.Basis Δ ℝ E :=
    Module.Basis.mk hΔ_indep (by rw [Subtype.range_coe, hspanRΔ])
  have hcard : Fintype.card Δ = Module.finrank ℝ E :=
    (Module.finrank_eq_card_basis bΔ).symm
  let e : Δ ≃ Fin (Module.finrank ℝ E) := Fintype.equivFinOfCardEq hcard
  let b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E := bΔ.reindex e
  have hb_apply (i : Fin (Module.finrank ℝ E)) : b i = (e.symm i : E) := by
    simp [b, bΔ]
  refine ⟨b, fun i ↦ ?_, ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [hb_apply]; exact (e.symm i).2.1.1.1
  · have hrange : Set.range b = Δ := by
      ext x
      simp only [Set.mem_range, hb_apply]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e.symm i).2,
        fun hx ↦ ⟨e ⟨x, hx⟩, by simp⟩⟩
    rw [hrange, hL_spanΔ]
  · rw [hb_apply]; exact (e.symm i).2.1.1.2
  · rw [hb_apply, hb_apply]
    exact hΔ_inner _ (e.symm i).2 _ (e.symm j).2
      (Subtype.coe_ne_coe.mpr (e.symm.injective.ne hij))

end IsEvenRootLattice

end SimpleRootBasis

/-! ## Section 3: Orthogonal decomposition and ADE coordinate-model classification -/

section ADEClassification

open TauCeti

/-- Helper: two `ℝ`-bases with identical Gram matrices induce a `LinearIsometryEquiv` mapping
one basis to the other. -/
private noncomputable def linearIsometryEquivOfGramEq {ι E F : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (b₁ : Module.Basis ι ℝ E) (b₂ : Module.Basis ι ℝ F)
    (hgram : ∀ i j : ι, ⟪b₁ i, b₁ j⟫_ℝ = ⟪b₂ i, b₂ j⟫_ℝ) :
    E ≃ₗᵢ[ℝ] F := by
  let ψ : E ≃ₗ[ℝ] F := b₁.equiv b₂ (Equiv.refl ι)
  have hinner (x y : E) : ⟪ψ x, ψ y⟫_ℝ = ⟪x, y⟫_ℝ := by
    conv_lhs => rw [← b₁.sum_repr x, ← b₁.sum_repr y]
    conv_rhs => rw [← b₁.sum_repr x, ← b₁.sum_repr y]
    simp only [map_sum, map_smul, ψ, Module.Basis.equiv_apply, Equiv.refl_apply,
      sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hgram j i]
  exact
    { toLinearEquiv := ψ
      norm_map' := fun x ↦ by
        have hsq : ‖ψ x‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hinner]
        nlinarith [norm_nonneg (ψ x), norm_nonneg x] }

private theorem linearIsometryEquivOfGramEq_apply_basis {ι E F : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (b₁ : Module.Basis ι ℝ E) (b₂ : Module.Basis ι ℝ F)
    (hgram : ∀ i j : ι, ⟪b₁ i, b₁ j⟫_ℝ = ⟪b₂ i, b₂ j⟫_ℝ) (i : ι) :
    linearIsometryEquivOfGramEq b₁ b₂ hgram (b₁ i) = b₂ i := by
  simp [linearIsometryEquivOfGramEq]

/-- The `k`-th simple root `e_k - e_{k+1}` of type `A_d` inside
`EuclideanSpace.zeroSumHyperplane (d + 1)`. -/
private noncomputable def euclidTypeASimpleRoot (d : ℕ) (k : Fin d) :
    EuclideanSpace.zeroSumHyperplane (d + 1) :=
  ⟨EuclideanSpace.single k.castSucc (1 : ℝ) - EuclideanSpace.single k.succ (1 : ℝ), by
    rw [EuclideanSpace.mem_zeroSumHyperplane_iff]
    simp [Finset.sum_sub_distrib, EuclideanSpace.single, PiLp.single_apply]⟩

private theorem coe_euclidTypeASimpleRoot_apply (d : ℕ) (k : Fin d) (j : Fin (d + 1)) :
    (euclidTypeASimpleRoot d k : EuclideanSpace ℝ (Fin (d + 1))) j =
      (if j = k.castSucc then (1 : ℝ) else 0) - (if j = k.succ then 1 else 0) := by
  simp [euclidTypeASimpleRoot, EuclideanSpace.single, PiLp.single_apply]

private theorem inner_euclidTypeASimpleRoot (d : ℕ) (i j : Fin d) :
    ⟪euclidTypeASimpleRoot d i, euclidTypeASimpleRoot d j⟫_ℝ =
      ((CartanMatrix.A d i j : ℤ) : ℝ) := by
  change ⟪(euclidTypeASimpleRoot d i : EuclideanSpace ℝ (Fin (d + 1))),
    (euclidTypeASimpleRoot d j : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ = _
  simp only [euclidTypeASimpleRoot, inner_sub_left, inner_sub_right,
    EuclideanSpace.inner_single_left, EuclideanSpace.single, PiLp.single_apply,
    CartanMatrix.A, Matrix.of_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> first | (exfalso; omega) | norm_num

private theorem sum_Iic_euclidTypeASimpleRoot (d : ℕ) (k : Fin d) (m : Fin (d + 1)) :
    ∑ j ∈ Finset.Iic m, (euclidTypeASimpleRoot d k : EuclideanSpace ℝ (Fin (d + 1))) j =
      (if k.castSucc ≤ m then (1 : ℝ) else 0) - (if k.succ ≤ m then 1 else 0) := by
  simp only [coe_euclidTypeASimpleRoot_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_Iic]

private theorem sum_Iic_castSucc_sum_smul_typeA (d : ℕ) (c : Fin d → ℝ) (k : Fin d) :
    ∑ j ∈ Finset.Iic k.castSucc,
        ((∑ i : Fin d, c i • euclidTypeASimpleRoot d i : EuclideanSpace.zeroSumHyperplane (d + 1)) :
          EuclideanSpace ℝ (Fin (d + 1))) j = c k := by
  have hcoord (j : Fin (d + 1)) :
      ((∑ i : Fin d, c i • euclidTypeASimpleRoot d i : EuclideanSpace.zeroSumHyperplane (d + 1)) :
        EuclideanSpace ℝ (Fin (d + 1))) j =
      ∑ i : Fin d, c i * (euclidTypeASimpleRoot d i : EuclideanSpace ℝ (Fin (d + 1))) j := by
    simp only [Submodule.coe_sum, Submodule.coe_smul, WithLp.ofLp_sum, WithLp.ofLp_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [hcoord]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, sum_Iic_euclidTypeASimpleRoot, Fin.castSucc_le_castSucc_iff,
    Fin.succ_le_castSucc_iff]
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hik
    rcases lt_or_gt_of_ne hik with h | h
    · simp [h.le, h]
    · simp [not_le.mpr h, not_lt.mpr h.le]
  · simp

private theorem sum_smul_euclidTypeASimpleRoot (d : ℕ)
    (z : EuclideanSpace.zeroSumHyperplane (d + 1)) :
    ∑ k : Fin d, (∑ j ∈ Finset.Iic k.castSucc,
      (z : EuclideanSpace ℝ (Fin (d + 1))) j) • euclidTypeASimpleRoot d k = z := by
  let w : EuclideanSpace.zeroSumHyperplane (d + 1) :=
    ∑ k : Fin d, (∑ j ∈ Finset.Iic k.castSucc,
      (z : EuclideanSpace ℝ (Fin (d + 1))) j) • euclidTypeASimpleRoot d k
  have hpart (m : Fin (d + 1)) :
      ∑ j ∈ Finset.Iic m, (w : EuclideanSpace ℝ (Fin (d + 1))) j =
        ∑ j ∈ Finset.Iic m, (z : EuclideanSpace ℝ (Fin (d + 1))) j := by
    induction m using Fin.lastCases with
    | last =>
      have hw0 : ∑ j : Fin (d + 1), (w : EuclideanSpace ℝ (Fin (d + 1))) j = 0 := w.2
      have hz0 : ∑ j : Fin (d + 1), (z : EuclideanSpace ℝ (Fin (d + 1))) j = 0 := z.2
      have htop : Finset.Iic (Fin.last d) = Finset.univ := by ext; simp [Fin.le_last]
      rw [htop, hw0, hz0]
    | cast k => exact sum_Iic_castSucc_sum_smul_typeA d _ k
  change w = z
  apply Subtype.ext
  ext m
  by_cases hm0 : m.val = 0
  · have hm : m = 0 := Fin.ext hm0
    subst hm
    have hIic0 : Finset.Iic (0 : Fin (d + 1)) = {0} := by
      ext j; simp
    simpa [hIic0] using hpart 0
  · let m' : Fin (d + 1) := ⟨m.val - 1, by omega⟩
    have hm_succ : Finset.Iic m = insert m (Finset.Iic m') := by
      ext j; simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff, m']
      omega
    have hm_notMem : m ∉ Finset.Iic m' := by
      simp only [Finset.mem_Iic, Fin.le_def, m']; omega
    have h1 := hpart m
    have h2 := hpart m'
    rw [hm_succ, Finset.sum_insert hm_notMem, Finset.sum_insert hm_notMem, h2] at h1
    exact add_right_cancel h1

/-- The Bourbaki simple roots `e_k - e_{k+1}` form an `ℝ`-basis of `zeroSumHyperplane (d + 1)`. -/
private noncomputable def euclidTypeABasis (d : ℕ) :
    Module.Basis (Fin d) ℝ (EuclideanSpace.zeroSumHyperplane (d + 1)) :=
  Module.Basis.mk
    (Fintype.linearIndependent_iff.mpr fun c hc k ↦ by
      rw [← sum_Iic_castSucc_sum_smul_typeA d c k, hc]; simp)
    (fun z _ ↦ by
      rw [Submodule.mem_span_range_iff_exists_fun]
      exact ⟨fun k ↦ ∑ j ∈ Finset.Iic k.castSucc, (z : EuclideanSpace ℝ (Fin (d + 1))) j,
        sum_smul_euclidTypeASimpleRoot d z⟩)

private theorem euclidTypeABasis_apply (d : ℕ) (k : Fin d) :
    euclidTypeABasis d k = euclidTypeASimpleRoot d k :=
  Module.Basis.mk_apply _ _ _

private theorem mem_span_euclidTypeABasis_iff (d : ℕ)
    (z : EuclideanSpace.zeroSumHyperplane (d + 1)) :
    z ∈ Submodule.span ℤ (Set.range (euclidTypeABasis d)) ↔
      ∀ i : Fin (d + 1), ∃ m : ℤ, (z : EuclideanSpace ℝ (Fin (d + 1))) i = m := by
  constructor
  · intro hz
    induction hz using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨k, rfl⟩ := hw
      intro i
      rw [euclidTypeABasis_apply, coe_euclidTypeASimpleRoot_apply]
      refine ⟨(if i = k.castSucc then 1 else 0) - (if i = k.succ then 1 else 0), ?_⟩
      split_ifs <;> simp
    | zero => exact fun _ ↦ ⟨0, by simp⟩
    | add x y _ _ ihx ihy =>
      intro i
      obtain ⟨a, ha⟩ := ihx i; obtain ⟨b, hb⟩ := ihy i
      exact ⟨a + b, by simp [ha, hb]⟩
    | smul c x _ ihx =>
      intro i
      obtain ⟨a, ha⟩ := ihx i
      exact ⟨c * a, by simp [ha]⟩
  · intro hz
    choose m hm using hz
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun k ↦ ∑ j ∈ Finset.Iic k.castSucc, m j, ?_⟩
    conv_rhs => rw [← sum_smul_euclidTypeASimpleRoot d z]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [euclidTypeABasis_apply, ← Int.cast_smul_eq_zsmul ℝ]
    congr 1
    push_cast
    exact Finset.sum_congr rfl fun j _ ↦ (hm j).symm

/-- The `k`-th Bourbaki simple root of type `D_d` inside `EuclideanSpace ℝ (Fin d)`. -/
private noncomputable def euclidTypeDSimpleRoot (d : ℕ) (hd : 4 ≤ d) (k : Fin d) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j : Fin d ↦ (DynkinType.typeDSimpleRoot d hd k j : ℝ)

private theorem inner_euclidTypeDSimpleRoot (d : ℕ) (hd : 4 ≤ d) (i j : Fin d) :
    ⟪euclidTypeDSimpleRoot d hd i, euclidTypeDSimpleRoot d hd j⟫_ℝ =
      ((CartanMatrix.D d i j : ℤ) : ℝ) := by
  rw [euclidTypeDSimpleRoot, euclidTypeDSimpleRoot, EuclideanSpace.inner_toLp_toLp]
  have hdot := DynkinType.typeDSimpleRoot_dotProduct_typeDSimpleRoot hd i j
  rw [← hdot]
  simp only [star_trivial, dotProduct, Int.cast_sum, Int.cast_mul]
  exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _

/-- The Bourbaki simple roots of type `D_d` (`4 ≤ d`) form an `ℝ`-basis of
`EuclideanSpace ℝ (Fin d)`. -/
private noncomputable def euclidTypeDBasis (d : ℕ) (hd : 4 ≤ d) :
    Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
  (DynkinType.typeDSimpleRootBasis ℝ d hd).map (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm

private theorem euclidTypeDBasis_apply (d : ℕ) (hd : 4 ≤ d) (k : Fin d) :
    euclidTypeDBasis d hd k = euclidTypeDSimpleRoot d hd k := by
  ext j
  simp [euclidTypeDBasis, euclidTypeDSimpleRoot]

private theorem mem_span_euclidTypeDBasis_iff (d : ℕ) (hd : 4 ≤ d)
    (z : EuclideanSpace ℝ (Fin d)) :
    z ∈ Submodule.span ℤ (Set.range (euclidTypeDBasis d hd)) ↔
      (∀ i : Fin d, ∃ m : ℤ, z i = m) ∧ ∃ k : ℤ, ∑ i : Fin d, z i = 2 * k := by
  let toE : (Fin d → ℤ) →ₗ[ℤ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun v ↦ WithLp.toLp 2 fun j ↦ (v j : ℝ)
      map_add' := fun u v ↦ by ext j; simp
      map_smul' := fun c v ↦ by ext j; simp }
  have hcomp : toE ∘ DynkinType.typeDSimpleRoot d hd = euclidTypeDBasis d hd :=
    funext fun k ↦ by rw [Function.comp_apply, euclidTypeDBasis_apply]; rfl
  have hmap : Submodule.span ℤ (Set.range (euclidTypeDBasis d hd)) =
      Submodule.map toE (Submodule.span ℤ (Set.range (DynkinType.typeDSimpleRoot d hd))) := by
    rw [Submodule.map_span, ← Set.range_comp, hcomp]
  rw [hmap, Submodule.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨k, hk⟩ := (DynkinType.mem_span_range_typeDSimpleRoot_iff hd).mp hv
    refine ⟨fun i ↦ ⟨v i, rfl⟩, k, ?_⟩
    have hsum : ∑ i : Fin d, (v i : ℝ) = ((∑ i : Fin d, v i : ℤ) : ℝ) := by push_cast; rfl
    change ∑ i : Fin d, (v i : ℝ) = _
    rw [hsum, hk]; push_cast; ring
  · rintro ⟨hint, k, hk⟩
    choose v hv using hint
    have hsumZ : ∑ i : Fin d, v i = 2 * k := by
      have hcast : ((∑ i : Fin d, v i : ℤ) : ℝ) = ((2 * k : ℤ) : ℝ) := by
        push_cast
        rw [← hk]
        exact (Finset.sum_congr rfl fun i _ ↦ hv i).symm
      exact_mod_cast hcast
    refine ⟨v, (DynkinType.mem_span_range_typeDSimpleRoot_iff hd).mpr ⟨k, by omega⟩, ?_⟩
    ext i
    exact (hv i).symm

/-- Helper: when the simple-root adjacency graph is disconnected, the lattice splits orthogonally
into two positive-dimensional subspaces. -/
private theorem reducible_of_not_connected_simpleRootGraph {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {L : Submodule ℤ E} {d : ℕ} (hd : 1 ≤ d)
    (b : Module.Basis (Fin d) ℝ E) (hbL : ∀ i, b i ∈ L)
    (hLspan : L = Submodule.span ℤ (Set.range b)) (hb2 : ∀ i, ‖b i‖ ^ 2 = 2)
    (hb_off : ∀ i j, i ≠ j → ⟪b i, b j⟫_ℝ = 0 ∨ ⟪b i, b j⟫_ℝ = -1)
    {G : SimpleGraph (Fin d)} (hG : ∀ i j, G.Adj i j ↔ ⟪b i, b j⟫_ℝ = -1)
    (hConn : ¬ G.Connected) :
    ∃ (E₁ E₂ : Submodule ℝ E), E₁ ⟂ E₂ ∧ E₁ ⊔ E₂ = ⊤ ∧
      1 ≤ Module.finrank ℝ E₁ ∧ 1 ≤ Module.finrank ℝ E₂ ∧
      ∀ x ∈ L, ∃ u ∈ L, ∃ v ∈ L, u ∈ E₁ ∧ v ∈ E₂ ∧ x = u + v := by
  classical
  let i₀ : Fin d := ⟨0, hd⟩
  have : Nonempty (Fin d) := ⟨i₀⟩
  let S₁ : Set (Fin d) := {i | G.Reachable i₀ i}
  let S₂ : Set (Fin d) := {i | ¬ G.Reachable i₀ i}
  have hi₀ : i₀ ∈ S₁ := SimpleGraph.Reachable.refl i₀
  have hj₀_ex : ∃ j₀, j₀ ∈ S₂ := by
    by_contra hall
    push Not at hall
    apply hConn
    refine ⟨fun u v ↦ ?_⟩
    have hu : G.Reachable i₀ u := by by_contra hnu; exact hall u hnu
    have hv : G.Reachable i₀ v := by by_contra hnv; exact hall v hnv
    exact hu.symm.trans hv
  obtain ⟨j₀, hj₀⟩ := hj₀_ex
  let E₁ : Submodule ℝ E := Submodule.span ℝ (b '' S₁)
  let E₂ : Submodule ℝ E := Submodule.span ℝ (b '' S₂)
  have horth : E₁ ⟂ E₂ := by
    rw [Submodule.isOrtho_iff_inner_eq]
    intro u hu v hv
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      induction hv using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨j, hj, rfl⟩ := hy
        have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
        have hnadj : ¬ G.Adj i j := fun hadj ↦ hj (hi.trans hadj.reachable)
        exact (hb_off i j hij).resolve_right (mt (hG i j).mpr hnadj)
      | zero => simp
      | add y₁ y₂ _ _ ih₁ ih₂ => rw [inner_add_right, ih₁, ih₂, add_zero]
      | smul c y _ ih => rw [real_inner_smul_right, ih, mul_zero]
    | zero => simp
    | add x₁ x₂ _ _ ih₁ ih₂ => rw [inner_add_left, ih₁, ih₂, add_zero]
    | smul c x _ ih => rw [real_inner_smul_left, ih, mul_zero]
  have hsup : E₁ ⊔ E₂ = ⊤ := by
    rw [← Submodule.span_union, ← Set.image_union]
    have hunion : S₁ ∪ S₂ = Set.univ := by
      ext i; simp only [S₁, S₂, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact em _
    rw [hunion, Set.image_univ, b.span_eq]
  have hfin_pos (S : Set (Fin d)) (k : Fin d) (hk : k ∈ S) :
      1 ≤ Module.finrank ℝ (Submodule.span ℝ (b '' S)) := by
    have hne : b k ≠ 0 := fun h0 ↦ by
      have := hb2 k; rw [h0, norm_zero, zero_pow two_ne_zero] at this; norm_num at this
    have hpos : 0 < Module.finrank ℝ (Submodule.span ℝ (b '' S)) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨b k, Submodule.subset_span ⟨k, hk, rfl⟩⟩,
        fun h ↦ hne (congrArg Subtype.val h)⟩
    omega
  refine ⟨E₁, E₂, horth, hsup, hfin_pos S₁ i₀ hi₀, hfin_pos S₂ j₀ hj₀, fun x hx ↦ ?_⟩
  rw [hLspan, Submodule.mem_span_range_iff_exists_fun] at hx
  obtain ⟨c, rfl⟩ := hx
  let u : E := ∑ i ∈ Finset.univ.filter (fun i ↦ G.Reachable i₀ i), c i • b i
  let v : E := ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ G.Reachable i₀ i), c i • b i
  refine ⟨u, ?_, v, ?_, ?_, ?_, ?_⟩
  · exact Submodule.sum_mem L fun i _ ↦ Submodule.smul_mem L (c i) (hbL i)
  · exact Submodule.sum_mem L fun i _ ↦ Submodule.smul_mem L (c i) (hbL i)
  · refine Submodule.sum_mem E₁ fun i hi ↦ ?_
    rw [← Int.cast_smul_eq_zsmul ℝ]
    exact Submodule.smul_mem E₁ _
      (Submodule.subset_span ⟨i, (Finset.mem_filter.mp hi).2, rfl⟩)
  · refine Submodule.sum_mem E₂ fun i hi ↦ ?_
    rw [← Int.cast_smul_eq_zsmul ℝ]
    exact Submodule.smul_mem E₂ _
      (Submodule.subset_span ⟨i, (Finset.mem_filter.mp hi).2, rfl⟩)
  · exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ G.Reachable i₀ i)
      (fun i ↦ c i • b i)).symm

/-- Helper: the graph Cartan matrix over `ℚ` of a simple root basis is positive definite. -/
private theorem posDef_graphCartanMatrix_of_simpleRootBasis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {d : ℕ} (b : Module.Basis (Fin d) ℝ E)
    {G : SimpleGraph (Fin d)} [DecidableRel G.Adj]
    (hgramQ : ∀ i j : Fin d, ((G.graphCartanMatrix ℚ i j : ℚ) : ℝ) = ⟪b i, b j⟫_ℝ) :
    (G.graphCartanMatrix ℚ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (SimpleGraph.isSymm_graphCartanMatrix G),
    fun x hx ↦ ?_⟩
  have hcast :
      ((star x ⬝ᵥ (G.graphCartanMatrix ℚ).mulVec x : ℚ) : ℝ) =
        ‖∑ i : Fin d, (x i : ℝ) • b i‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp only [inner_sum, real_inner_smul_left, real_inner_smul_right,
      star_trivial, dotProduct, Matrix.mulVec, Rat.cast_sum, Rat.cast_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hgramQ i j]; ring
  have hne : ∑ i : Fin d, (x i : ℝ) • b i ≠ 0 := by
    intro h0
    apply hx
    funext i
    have hzero := Fintype.linearIndependent_iff.mp b.linearIndependent (fun j ↦ (x j : ℝ)) h0 i
    exact_mod_cast hzero
  have hpos : (0 : ℝ) < ‖∑ i : Fin d, (x i : ℝ) • b i‖ ^ 2 := by
    have : 0 < ‖∑ i : Fin d, (x i : ℝ) • b i‖ := norm_pos_iff.mpr hne
    positivity
  rw [← hcast] at hpos
  exact_mod_cast hpos

namespace IsEvenRootLattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Witt / ADE Orthogonal Decomposition and Coordinate-Model Classification.**
Every even integral root lattice `L` in a Euclidean space `E` of dimension
`d = Module.finrank ℝ E ≥ 1` satisfies at least one of the following four structural outcomes:
1. **Reducible**: `E` splits orthogonally as `E₁ ⟂ E₂` with `E₁ ⊔ E₂ = ⊤`,
   `1 ≤ Module.finrank ℝ E₁`, `1 ≤ Module.finrank ℝ E₂`, and `L` splits additively across
   `E₁` and `E₂`;
2. **Type `A_d`**: `L` is linearly isometric to the zero-sum integral lattice
   `{z ∈ ℤ^{d+1} | ∑ zᵢ = 0}` inside `EuclideanSpace.zeroSumHyperplane (d + 1)`;
3. **Type `D_d`**: `4 ≤ d` and `L` is linearly isometric to the checkerboard lattice
   `{z ∈ ℤ^d | ∃ k : ℤ, ∑ zᵢ = 2 k}` inside `EuclideanSpace ℝ (Fin d)`;
4. **Type `E`**: `d = 6 ∨ d = 7 ∨ d = 8`. -/
theorem reducible_or_ade {L : Submodule ℤ E} (hL : L.IsEvenRootLattice)
    (hd : 1 ≤ Module.finrank ℝ E) :
    (∃ (E₁ E₂ : Submodule ℝ E), E₁ ⟂ E₂ ∧ E₁ ⊔ E₂ = ⊤ ∧
        1 ≤ Module.finrank ℝ E₁ ∧ 1 ≤ Module.finrank ℝ E₂ ∧
        ∀ x ∈ L, ∃ u ∈ L, ∃ v ∈ L, u ∈ E₁ ∧ v ∈ E₂ ∧ x = u + v) ∨
      (∃ φ : E ≃ₗᵢ[ℝ] EuclideanSpace.zeroSumHyperplane (Module.finrank ℝ E + 1),
        ∀ x : E, x ∈ L ↔
          ∀ i : Fin (Module.finrank ℝ E + 1),
            ∃ m : ℤ, (φ x : EuclideanSpace ℝ (Fin (Module.finrank ℝ E + 1))) i = m) ∨
      (4 ≤ Module.finrank ℝ E ∧
        ∃ φ : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
          ∀ x : E, x ∈ L ↔
            (∀ i : Fin (Module.finrank ℝ E), ∃ m : ℤ, (φ x) i = m) ∧
            ∃ k : ℤ, ∑ i : Fin (Module.finrank ℝ E), (φ x) i = 2 * k) ∨
      (Module.finrank ℝ E = 6 ∨ Module.finrank ℝ E = 7 ∨ Module.finrank ℝ E = 8) := by
  classical
  set d := Module.finrank ℝ E
  obtain ⟨b, hbL, hLspan, hb2, hb_off⟩ := hL.exists_simpleRootBasis
  let G : SimpleGraph (Fin d) :=
    { Adj := fun i j ↦ ⟪b i, b j⟫_ℝ = -1
      symm := ⟨fun i j h ↦ by rwa [real_inner_comm]⟩
      loopless := ⟨fun i h ↦ by
        rw [real_inner_self_eq_norm_sq, hb2 i] at h; norm_num at h⟩ }
  by_cases hConn : G.Connected
  · have hgram (i j : Fin d) :
        ((G.graphCartanMatrix ℤ i j : ℤ) : ℝ) = ⟪b i, b j⟫_ℝ := by
      rw [SimpleGraph.graphCartanMatrix_apply]
      by_cases hij : i = j
      · subst hij; simp [hb2]
      · simp only [hij, ↓reduceIte]
        by_cases hadj : G.Adj i j
        · simp only [hadj, ↓reduceIte, Int.cast_neg, Int.cast_one]; exact Eq.symm hadj
        · simp only [hadj, ↓reduceIte, Int.cast_zero]
          exact ((hb_off i j hij).resolve_right hadj).symm
    have hgramQ (i j : Fin d) :
        ((G.graphCartanMatrix ℚ i j : ℚ) : ℝ) = ⟪b i, b j⟫_ℝ := by
      rw [SimpleGraph.graphCartanMatrix_apply]
      by_cases hij : i = j
      · subst hij; simp [hb2]
      · simp only [hij, ↓reduceIte]
        by_cases hadj : G.Adj i j
        · simp only [hadj, ↓reduceIte, Rat.cast_neg, Rat.cast_one]; exact Eq.symm hadj
        · simp only [hadj, ↓reduceIte, Rat.cast_zero]
          exact ((hb_off i j hij).resolve_right hadj).symm
    have hpd := posDef_graphCartanMatrix_of_simpleRootBasis b hgramQ
    obtain ⟨t, ht, hsl, ⟨φg⟩⟩ := (SimpleGraph.posDef_graphCartanMatrix_iff hConn).mp hpd
    let e : Fin t.rank ≃ Fin d := φg.toEquiv.symm
    have hrank : t.rank = d := by simpa using Fintype.card_congr e
    let β : Module.Basis (Fin t.rank) ℝ E := b.reindex e.symm
    have hβ_gram (i j : Fin t.rank) : ⟪β i, β j⟫_ℝ = ((t.cartanMatrix i j : ℤ) : ℝ) := by
      have hsub : G.graphCartanMatrix ℤ (φg.symm i) (φg.symm j) =
          (diagramGraph t.cartanMatrix).graphCartanMatrix ℤ i j := by
        simp only [SimpleGraph.graphCartanMatrix_apply, φg.symm.injective.eq_iff]
        have hadj : G.Adj (φg.symm i) (φg.symm j) ↔ (diagramGraph t.cartanMatrix).Adj i j := by
          simpa using φg.symm.map_rel_iff (a := i) (b := j)
        simp only [hadj]
      have hsl_mat : t.cartanMatrix.IsSimplyLaced :=
        (DynkinType.isSimplyLaced_cartanMatrix_iff_of_valid ht).mpr hsl
      have hdiag := SimpleGraph.graphCartanMatrix_diagramGraph_cartanMatrix hsl_mat
      have hβi (k : Fin t.rank) : β k = b (φg.symm k) := by
        simp only [β, Module.Basis.reindex_apply, Equiv.symm_symm, e]; rfl
      rw [hβi, hβi, ← hgram, hsub, hdiag]
    have hL_spanβ : L = Submodule.span ℤ (Set.range β) := by
      rw [hLspan]; congr 1; ext x
      simp only [Set.mem_range, β, Module.Basis.reindex_apply, Equiv.symm_symm]
      exact ⟨fun ⟨j, hj⟩ ↦ ⟨e.symm j, by simpa using hj⟩, fun ⟨i, hi⟩ ↦ ⟨e i, hi⟩⟩
    cases t with
    | A n =>
      have hnd : n = d := by simpa using hrank
      subst hnd
      right; left
      let βA : Module.Basis (Fin d) ℝ E := β
      have hgramA (i j : Fin d) :
          ⟪βA i, βA j⟫_ℝ = ⟪euclidTypeABasis d i, euclidTypeABasis d j⟫_ℝ := by
        have h := hβ_gram i j
        rw [DynkinType.cartanMatrix_A] at h
        change ⟪β i, β j⟫_ℝ = _
        rw [h, euclidTypeABasis_apply, euclidTypeABasis_apply, inner_euclidTypeASimpleRoot]
      let φ : E ≃ₗᵢ[ℝ] EuclideanSpace.zeroSumHyperplane (d + 1) :=
        linearIsometryEquivOfGramEq βA (euclidTypeABasis d) hgramA
      refine ⟨φ, fun x ↦ ?_⟩
      rw [← mem_span_euclidTypeABasis_iff d (φ x)]
      have hφ_span : Submodule.map (φ.toLinearMap.restrictScalars ℤ) L =
          Submodule.span ℤ (Set.range (euclidTypeABasis d)) := by
        rw [hL_spanβ, Submodule.map_span, ← Set.range_comp]
        congr 1; congr 1
        exact funext fun i ↦
          linearIsometryEquivOfGramEq_apply_basis βA (euclidTypeABasis d) hgramA i
      exact ⟨fun hx ↦ hφ_span ▸ Submodule.mem_map_of_mem hx,
        fun hφx ↦ by
          obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp (hφ_span.symm ▸ hφx)
          exact φ.injective hyx ▸ hy⟩
    | D n =>
      have hnd : n = d := by simpa using hrank
      have hd4 : 4 ≤ d := hnd ▸ DynkinType.valid_D.mp ht
      subst hnd
      right; right; left
      let βD : Module.Basis (Fin d) ℝ E := β
      have hgramD (i j : Fin d) :
          ⟪βD i, βD j⟫_ℝ = ⟪euclidTypeDBasis d hd4 i, euclidTypeDBasis d hd4 j⟫_ℝ := by
        have h := hβ_gram i j
        rw [DynkinType.cartanMatrix_D] at h
        change ⟪β i, β j⟫_ℝ = _
        rw [h, euclidTypeDBasis_apply, euclidTypeDBasis_apply, inner_euclidTypeDSimpleRoot]
      let φ : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
        linearIsometryEquivOfGramEq βD (euclidTypeDBasis d hd4) hgramD
      refine ⟨hd4, φ, fun x ↦ ?_⟩
      rw [← mem_span_euclidTypeDBasis_iff d hd4 (φ x)]
      have hφ_span : Submodule.map (φ.toLinearMap.restrictScalars ℤ) L =
          Submodule.span ℤ (Set.range (euclidTypeDBasis d hd4)) := by
        rw [hL_spanβ, Submodule.map_span, ← Set.range_comp]
        congr 1; congr 1
        exact funext fun i ↦
          linearIsometryEquivOfGramEq_apply_basis βD (euclidTypeDBasis d hd4) hgramD i
      exact ⟨fun hx ↦ hφ_span ▸ Submodule.mem_map_of_mem hx,
        fun hφx ↦ by
          obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp (hφ_span.symm ▸ hφx)
          exact φ.injective hyx ▸ hy⟩
    | E6 => right; right; right; left; exact hrank.symm
    | E7 => right; right; right; right; left; exact hrank.symm
    | E8 => right; right; right; right; right; exact hrank.symm
    | B _ | C _ | F4 | G2 => simp at hsl
  · left
    exact reducible_of_not_connected_simpleRootGraph hd b hbL hLspan hb2 hb_off
      (fun _ _ ↦ Iff.rfl) hConn

end IsEvenRootLattice

end ADEClassification

/-! ## Section 4: Nontrivial positive, negative, and reducible witnesses -/

section Witnesses

/-- The type `A₂` root lattice inside `EuclideanSpace.zeroSumHyperplane 3`, consisting of all
zero-sum vectors in `ℤ³`. -/
def typeATwoRootLattice : Submodule ℤ (EuclideanSpace.zeroSumHyperplane 3) where
  carrier := {z | ∀ i : Fin 3, ∃ m : ℤ, (z : EuclideanSpace ℝ (Fin 3)) i = m}
  add_mem' {x y} hx hy i := by
    obtain ⟨a, ha⟩ := hx i; obtain ⟨b, hb⟩ := hy i
    exact ⟨a + b, by simp [ha, hb]⟩
  zero_mem' _ := ⟨0, by simp⟩
  smul_mem' c x hx i := by
    obtain ⟨a, ha⟩ := hx i
    exact ⟨c * a, by simp [ha]⟩

theorem typeATwoRootLattice_def :
    (typeATwoRootLattice : Set (EuclideanSpace.zeroSumHyperplane 3)) =
      {z : EuclideanSpace.zeroSumHyperplane 3 |
        ∀ i : Fin 3, ∃ m : ℤ, (z : EuclideanSpace ℝ (Fin 3)) i = m} := (rfl)

@[simp, grind =]
theorem mem_typeATwoRootLattice_iff (z : EuclideanSpace.zeroSumHyperplane 3) :
    z ∈ typeATwoRootLattice ↔ ∀ i : Fin 3, ∃ m : ℤ, (z : EuclideanSpace ℝ (Fin 3)) i = m :=
  Iff.rfl

/-- `EuclideanSpace.zeroSumHyperplane 3` is nontrivial (2-dimensional). -/
theorem nontrivial_zeroSumHyperplane_three :
    Nontrivial (EuclideanSpace.zeroSumHyperplane 3) := by
  refine ⟨⟨euclidTypeABasis 2 0, 0, fun h ↦ ?_⟩⟩
  have h0 := congrArg (fun z : EuclideanSpace.zeroSumHyperplane 3 ↦
    (z : EuclideanSpace ℝ (Fin 3)) 0) h
  simp [euclidTypeABasis_apply, coe_euclidTypeASimpleRoot_apply] at h0

/-- Positive `[Nontrivial]` witness: the `A₂` root lattice is an even integral root lattice. -/
theorem isEvenRootLattice_typeATwoRootLattice :
    typeATwoRootLattice.IsEvenRootLattice := by
  have heq : typeATwoRootLattice = Submodule.span ℤ (Set.range (euclidTypeABasis 2)) := by
    ext z
    rw [mem_typeATwoRootLattice_iff, mem_span_euclidTypeABasis_iff]
  rw [heq]
  refine isEvenRootLattice_span_of_norm_sq_eq_two ?_ ?_ ?_
  · exact (euclidTypeABasis 2).span_eq
  · rintro _ ⟨i, rfl⟩
    rw [← real_inner_self_eq_norm_sq, euclidTypeABasis_apply, inner_euclidTypeASimpleRoot]
    fin_cases i <;> simp [CartanMatrix.A]
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    refine ⟨CartanMatrix.A 2 i j, ?_⟩
    rw [euclidTypeABasis_apply, euclidTypeABasis_apply, inner_euclidTypeASimpleRoot]

/-- The standard integer lattice `ℤ²` inside `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def stdIntLatticeTwo : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) :=
  Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 2) ℝ))

theorem stdIntLatticeTwo_def :
    stdIntLatticeTwo = Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 2) ℝ)) := (rfl)

/-- Negative `[Nontrivial]` witness: `ℤ²` in `EuclideanSpace ℝ (Fin 2)` is not an even root
lattice, because the unit coordinate vector `e₀` has odd squared norm `1`. -/
theorem not_isEvenRootLattice_stdIntLatticeTwo :
    ¬ stdIntLatticeTwo.IsEvenRootLattice := by
  intro h
  have he0 : EuclideanSpace.basisFun (Fin 2) ℝ 0 ∈ stdIntLatticeTwo :=
    Submodule.subset_span ⟨0, rfl⟩
  obtain ⟨m, hm⟩ := h.exists_two_mul_norm_sq he0
  have hnorm : ‖EuclideanSpace.basisFun (Fin 2) ℝ 0‖ ^ 2 = 1 := by simp
  rw [hnorm] at hm
  have h2m : (2 : ℤ) * m = 1 := by exact_mod_cast hm.symm
  omega

/-- The orthogonal sum root lattice `A₁ ⊥ A₁` inside `EuclideanSpace ℝ (Fin 2)`, generated over
`ℤ` by `√2 • e₀` and `√2 • e₁`. -/
noncomputable def aOneOrthAOneLattice : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) :=
  Submodule.span ℤ (Set.range fun i : Fin 2 ↦ Real.sqrt 2 • EuclideanSpace.basisFun (Fin 2) ℝ i)

theorem aOneOrthAOneLattice_def :
    aOneOrthAOneLattice =
      Submodule.span ℤ
        (Set.range fun i : Fin 2 ↦ Real.sqrt 2 • EuclideanSpace.basisFun (Fin 2) ℝ i) := (rfl)

/-- `A₁ ⊥ A₁` inside `EuclideanSpace ℝ (Fin 2)` is an even integral root lattice. -/
theorem isEvenRootLattice_aOneOrthAOneLattice :
    aOneOrthAOneLattice.IsEvenRootLattice := by
  rw [aOneOrthAOneLattice_def]
  refine isEvenRootLattice_span_of_norm_sq_eq_two ?_ ?_ ?_
  · refine eq_top_iff.mpr ?_
    rw [← (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.span_eq]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    have hsqrt : (Real.sqrt 2) ≠ 0 := by positivity
    have heq : (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i =
        (Real.sqrt 2)⁻¹ • (Real.sqrt 2 • EuclideanSpace.basisFun (Fin 2) ℝ i) := by
      rw [OrthonormalBasis.coe_toBasis, smul_smul, inv_mul_cancel₀ hsqrt, one_smul]
    rw [SetLike.mem_coe, heq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rintro _ ⟨i, rfl⟩
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
      (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one i, mul_one, Real.sq_sqrt (by norm_num)]
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rw [real_inner_smul_left, real_inner_smul_right]
    rcases eq_or_ne i j with rfl | hij
    · refine ⟨2, ?_⟩
      have h1 : ⟪EuclideanSpace.basisFun (Fin 2) ℝ i, EuclideanSpace.basisFun (Fin 2) ℝ i⟫_ℝ = 1 :=
        (EuclideanSpace.basisFun (Fin 2) ℝ).inner_eq_one i
      rw [h1, mul_one, Real.mul_self_sqrt (by norm_num)]; norm_num
    · refine ⟨0, ?_⟩
      have h0 : ⟪EuclideanSpace.basisFun (Fin 2) ℝ i, EuclideanSpace.basisFun (Fin 2) ℝ j⟫_ℝ = 0 :=
        (EuclideanSpace.basisFun (Fin 2) ℝ).inner_eq_zero hij
      rw [h0, mul_zero, mul_zero, Int.cast_zero]

/-- Reducible witness: `A₁ ⊥ A₁` decomposes orthogonally along the two coordinate axes of
`EuclideanSpace ℝ (Fin 2)`. -/
theorem reducible_aOneOrthAOneLattice :
    ∃ (E₁ E₂ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))),
      E₁ ⟂ E₂ ∧ E₁ ⊔ E₂ = ⊤ ∧
      1 ≤ Module.finrank ℝ E₁ ∧ 1 ≤ Module.finrank ℝ E₂ ∧
      ∀ x ∈ aOneOrthAOneLattice,
        ∃ u ∈ aOneOrthAOneLattice, ∃ v ∈ aOneOrthAOneLattice,
          u ∈ E₁ ∧ v ∈ E₂ ∧ x = u + v := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let E₁ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e 0}
  let E₂ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e 1}
  have horth : E₁ ⟂ E₂ := by
    rw [Submodule.isOrtho_iff_inner_eq]
    intro u hu v hv
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [real_inner_smul_left, real_inner_smul_right, e.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1),
      mul_zero, mul_zero]
  have hsup : E₁ ⊔ E₂ = ⊤ := by
    rw [← Submodule.span_union]
    have hrange : ({e 0} ∪ {e 1} : Set (EuclideanSpace ℝ (Fin 2))) = Set.range e.toBasis := by
      ext x; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_range,
        OrthonormalBasis.coe_toBasis]
      exact ⟨fun h ↦ h.elim (fun h0 ↦ ⟨0, h0.symm⟩) (fun h1 ↦ ⟨1, h1.symm⟩),
        fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [← hi]⟩
    rw [hrange, e.toBasis.span_eq]
  have hfin1 : 1 ≤ Module.finrank ℝ E₁ := by
    have hpos : 0 < Module.finrank ℝ E₁ :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨e 0, Submodule.subset_span rfl⟩,
        fun h ↦ by
          have h0 : e 0 = 0 := congrArg Subtype.val h
          have := e.norm_eq_one 0; rw [h0, norm_zero] at this; norm_num at this⟩
    omega
  have hfin2 : 1 ≤ Module.finrank ℝ E₂ := by
    have hpos : 0 < Module.finrank ℝ E₂ :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨e 1, Submodule.subset_span rfl⟩,
        fun h ↦ by
          have h1 : e 1 = 0 := congrArg Subtype.val h
          have := e.norm_eq_one 1; rw [h1, norm_zero] at this; norm_num at this⟩
    omega
  refine ⟨E₁, E₂, horth, hsup, hfin1, hfin2, fun x hx ↦ ?_⟩
  rw [aOneOrthAOneLattice_def, Submodule.mem_span_range_iff_exists_fun] at hx
  obtain ⟨c, rfl⟩ := hx
  rw [Fin.sum_univ_two]
  refine ⟨c 0 • (Real.sqrt 2 • e 0), ?_, c 1 • (Real.sqrt 2 • e 1), ?_, ?_, ?_, rfl⟩
  · exact Submodule.smul_mem _ (c 0) (Submodule.subset_span ⟨0, rfl⟩)
  · exact Submodule.smul_mem _ (c 1) (Submodule.subset_span ⟨1, rfl⟩)
  · rw [← Int.cast_smul_eq_zsmul ℝ, smul_smul]
    exact Submodule.smul_mem E₁ _ (Submodule.subset_span rfl)
  · rw [← Int.cast_smul_eq_zsmul ℝ, smul_smul]
    exact Submodule.smul_mem E₂ _ (Submodule.subset_span rfl)

end Witnesses

end Submodule
