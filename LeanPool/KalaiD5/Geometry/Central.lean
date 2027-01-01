/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import LeanPool.KalaiD5.Geometry.Face

/-!
# Central symmetry: image, centre membership, uniqueness of the centre

If `P` is centrally symmetric about `c` then the point reflection maps `P` onto `P`
(`CentralAt.image_eq`); for a nonempty convex `P` the centre lies in `P` (`CentralAt.center_mem`).
A nonempty polytope has at most one centre (`CentralAt.unique`): two centres `c ≠ c'` would make
`P` invariant under translation by `2 (c' - c)`, but a linear functional that is nonzero on
`c' - c` is bounded on `conv S` (it is bounded on the finite set `S`) and unbounded on the
translates of a point of `P`. No topology and no finite-dimensionality is used.

Everything here is general: no reference to the dimension-five ambient space.
-/

@[expose] public section

open Set

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E} {c c' : E}

/-- The point reflection in `c` is `x ↦ 2 c - x`. -/
private theorem pointReflection_apply' (c x : E) :
    AffineEquiv.pointReflection ℝ c x = (2 : ℝ) • c - x := by
  rw [AffineEquiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add, two_smul]
  abel

/-- A centrally symmetric set is mapped onto itself by the point reflection in its centre. -/
theorem CentralAt.image_eq (hc : CentralAt c P) : AffineEquiv.pointReflection ℝ c '' P = P := by
  refine Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact hc x hx) fun x hx ↦
    ⟨AffineEquiv.pointReflection ℝ c x, hc x hx, ?_⟩
  rw [pointReflection_apply', pointReflection_apply']
  abel

/-- The centre of a nonempty convex centrally symmetric set belongs to it: it is the midpoint of
any point and its reflection. -/
theorem CentralAt.center_mem (hconv : Convex ℝ P) (hne : P.Nonempty) (hc : CentralAt c P) :
    c ∈ P := by
  obtain ⟨x, hx⟩ := hne
  have hmid : midpoint ℝ x (AffineEquiv.pointReflection ℝ c x) = c := by
    rw [midpoint_eq_smul_add, pointReflection_apply', invOf_eq_inv]
    module
  rw [← hmid]
  exact hconv.midpoint_mem hx (hc x hx)

/-- A linear functional is bounded on the convex hull of a finite set. -/
private theorem exists_abs_le_of_mem_convexHull (S : Finset E) (ℓ : E →ₗ[ℝ] ℝ) :
    ∃ M : ℝ, ∀ x ∈ convexHull ℝ (S : Set E), |ℓ x| ≤ M := by
  refine ⟨∑ s ∈ S, |ℓ s|, fun x hx ↦ ?_⟩
  have hsub : convexHull ℝ (S : Set E) ⊆ {x | ℓ x ∈ Icc (-∑ s ∈ S, |ℓ s|) (∑ s ∈ S, |ℓ s|)} := by
    refine convexHull_min (fun s hs ↦ ?_) ((convex_Icc _ _).linear_preimage ℓ)
    have h : |ℓ s| ≤ ∑ s ∈ S, |ℓ s| :=
      Finset.single_le_sum (f := fun s ↦ |ℓ s|) (fun _ _ ↦ abs_nonneg _) hs
    exact abs_le.1 h
  exact abs_le.2 (hsub hx)

/-- A nonempty polytope has at most one centre of symmetry. The proof needs neither
a topology nor finite dimensionality: two centres make `P` invariant under translation by
`2 (c' - c)`, contradicting the boundedness of any linear functional on `conv S`. -/
theorem CentralAt.unique (hP : PolytopeSet P) (hne : P.Nonempty) (hc : CentralAt c P)
    (hc' : CentralAt c' P) : c = c' := by
  by_contra hcc
  obtain ⟨S, rfl⟩ := hP
  set v : E := (2 : ℝ) • (c' - c) with hv
  have hv0 : v ≠ 0 := by
    rw [hv]
    exact smul_ne_zero two_ne_zero (sub_ne_zero.2 (Ne.symm hcc))
  -- `P` is invariant under translation by `v`
  have htrans : ∀ x ∈ convexHull ℝ (S : Set E), x + v ∈ convexHull ℝ (S : Set E) := by
    intro x hx
    have h := hc' _ (hc x hx)
    convert h using 1
    rw [pointReflection_apply', pointReflection_apply', hv]
    module
  have hmul : ∀ (k : ℕ) (x : E), x ∈ convexHull ℝ (S : Set E) →
      x + (k : ℝ) • v ∈ convexHull ℝ (S : Set E) := by
    intro k
    induction k with
    | zero => intro x hx; simpa using hx
    | succ k ih =>
      intro x hx
      have := htrans _ (ih x hx)
      convert this using 1
      rw [Nat.cast_succ, add_smul, one_smul, add_assoc]
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Module.Dual ℝ E, ℓ v ≠ 0 := by
    by_contra h
    exact hv0 ((Module.forall_dual_apply_eq_zero_iff ℝ v).1 fun φ ↦ not_not.1 fun hφ ↦ h ⟨φ, hφ⟩)
  obtain ⟨M, hM⟩ := exists_abs_le_of_mem_convexHull S ℓ
  obtain ⟨x, hx⟩ := hne
  obtain ⟨k, hk⟩ := exists_nat_gt ((M + |ℓ x|) / |ℓ v|)
  have hpos : 0 < |ℓ v| := abs_pos.2 hℓ
  have h1 := hM _ (hmul k x hx)
  rw [map_add, map_smul, smul_eq_mul] at h1
  have h2 : (k : ℝ) * |ℓ v| ≤ |ℓ x + k * ℓ v| + |ℓ x| := by
    have := abs_sub (ℓ x + k * ℓ v) (ℓ x)
    rw [add_sub_cancel_left, abs_mul, Nat.abs_cast] at this
    exact this
  rw [div_lt_iff₀ hpos] at hk
  linarith [hM x hx]

end KalaiD5
