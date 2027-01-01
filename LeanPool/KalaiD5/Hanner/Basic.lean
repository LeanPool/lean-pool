/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Analysis.Convex.Segment

/-!
# Hanner polytopes: definitions and linear invariance

Two definitions:

* the intrinsic form `HannerIn V A`, `Hanner P := HannerIn ⊤ P`, which works inside one vector
  space: the product of `A ⊆ V` and `B ⊆ W` with `V ⊓ W = ⊥` is realised as `A + B`, the free sum
  as `convexHull ℝ (A ∪ B)`. This is the working definition used by later proofs.
* the standard recursive family `StdHanner n H` in `Fin n → ℝ`, glued by the linear append
  equivalence `finAppendLinearEquiv`. Its agreement with the intrinsic form ("invertible linear
  image of a standard one") is proved separately.

Proved here: `finAppendLinearEquiv_apply`, closure of `HannerIn` under injective linear maps
(`HannerIn.map`) and invariance of `Hanner` under linear equivalences
(`hanner_image_linearEquiv_iff`).

Everything here is general: no reference to the dimension-five ambient space.
-/

@[expose] public section

open Set
open scoped Pointwise

namespace KalaiD5

section Hanner

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- `HannerIn V A`: `A` is a geometric Hanner polytope spanning the subspace `V` of `E`.
Products and free sums are formed in complementary subspaces of `E`. -/
inductive HannerIn : Submodule ℝ E → Set E → Prop
  /-- The zero-dimensional unit: the one-point polytope `{0}`, spanning `⊥`. -/
  | zero : HannerIn ⊥ {0}
  /-- The centred segment `[-v, v]`, spanning the line `ℝ ∙ v`. -/
  | interval {v : E} (hv : v ≠ 0) : HannerIn (ℝ ∙ v) (segment ℝ (-v) v)
  /-- Cartesian product in complementary subspaces, realised inside `E` as `A + B`. -/
  | prod {V W : Submodule ℝ E} {A B : Set E} (hA : HannerIn V A) (hB : HannerIn W B)
      (hVW : Disjoint V W) : HannerIn (V ⊔ W) (A + B)
  /-- Free sum in complementary subspaces, realised inside `E` as `conv (A ∪ B)`. -/
  | freeSum {V W : Submodule ℝ E} {A B : Set E} (hA : HannerIn V A) (hB : HannerIn W B)
      (hVW : Disjoint V W) : HannerIn (V ⊔ W) (convexHull ℝ (A ∪ B))

/-- `P` is a (full-dimensional) geometric Hanner polytope in `E`. -/
def Hanner (P : Set E) : Prop :=
  HannerIn ⊤ P

/-! #### The standard recursive family -/

/-- The linear append equivalence `(Fin n → ℝ) × (Fin m → ℝ) ≃ₗ[ℝ] (Fin (n + m) → ℝ)`. -/
def finAppendLinearEquiv (n m : ℕ) : ((Fin n → ℝ) × (Fin m → ℝ)) ≃ₗ[ℝ] (Fin (n + m) → ℝ) :=
  (LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin m) ℝ ℝ).symm.trans
    (LinearEquiv.funCongrLeft ℝ ℝ finSumFinEquiv.symm)

/-- The standard recursive Hanner polytopes in `Fin n → ℝ`: `{0}` in dimension zero, `[-1, 1]`
in dimension one, closed under products and free sums glued by `finAppendLinearEquiv`. -/
inductive StdHanner : (n : ℕ) → Set (Fin n → ℝ) → Prop
  /-- The one-point polytope in dimension zero. -/
  | point : StdHanner 0 {0}
  /-- The centred segment `[-1, 1]` in dimension one. -/
  | interval : StdHanner 1 (Set.Icc (-1) 1)
  /-- The Cartesian product `A × B`, glued into `Fin (n + m) → ℝ`. -/
  | prod {n m : ℕ} {A : Set (Fin n → ℝ)} {B : Set (Fin m → ℝ)} (hA : StdHanner n A)
      (hB : StdHanner m B) : StdHanner (n + m) (finAppendLinearEquiv n m '' (A ×ˢ B))
  /-- The free sum `conv ((A × {0}) ∪ ({0} × B))`, glued into `Fin (n + m) → ℝ`. -/
  | freeSum {n m : ℕ} {A : Set (Fin n → ℝ)} {B : Set (Fin m → ℝ)} (hA : StdHanner n A)
      (hB : StdHanner m B) :
      StdHanner (n + m)
        (finAppendLinearEquiv n m '' convexHull ℝ ((A ×ˢ {0}) ∪ ({0} ×ˢ B)))

/-- `finAppendLinearEquiv` is `Fin.append` of the two components. -/
theorem finAppendLinearEquiv_apply {n m : ℕ} (p : (Fin n → ℝ) × (Fin m → ℝ)) :
    finAppendLinearEquiv n m p = Fin.append p.1 p.2 := by
  obtain ⟨a, b⟩ := p
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [finAppendLinearEquiv]

/-! #### Invariance under injective linear maps and linear equivalences -/

/-- An injective linear map sends a Hanner polytope spanning `V` to one spanning `V.map f`. -/
theorem HannerIn.map {F : Type*} [AddCommGroup F] [Module ℝ F] {V : Submodule ℝ E} {A : Set E}
    (h : HannerIn V A) (f : E →ₗ[ℝ] F) (hf : Function.Injective f) :
    HannerIn (V.map f) (f '' A) := by
  induction h with
  | zero => simpa using (HannerIn.zero : HannerIn (⊥ : Submodule ℝ F) {0})
  | interval hv =>
    rename_i v
    have hseg : f '' segment ℝ (-v) v = segment ℝ (-f v) (f v) := by
      simpa using image_segment ℝ f.toAffineMap (-v) v
    rw [hseg, Submodule.map_span, Set.image_singleton]
    exact .interval ((hf.ne_iff' f.map_zero).mpr hv)
  | prod _ _ hVW ihA ihB =>
    rw [Submodule.map_sup, Set.image_add]
    exact .prod ihA ihB (Submodule.disjoint_map hf hVW)
  | freeSum _ _ hVW ihA ihB =>
    rw [Submodule.map_sup, LinearMap.image_convexHull, Set.image_union]
    exact .freeSum ihA ihB (Submodule.disjoint_map hf hVW)

/-- Being a (full-dimensional) Hanner polytope is invariant under linear equivalences. -/
theorem hanner_image_linearEquiv_iff {F : Type*} [AddCommGroup F] [Module ℝ F] (e : E ≃ₗ[ℝ] F)
    {P : Set E} : Hanner (e '' P) ↔ Hanner P := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' := h.map e.symm.toLinearMap e.symm.injective
    rw [Submodule.map_top, LinearEquiv.range, LinearEquiv.coe_toLinearMap, Set.image_image] at h'
    simpa [Hanner] using h'
  · have h' := h.map e.toLinearMap e.injective
    rwa [Submodule.map_top, LinearEquiv.range] at h'

end Hanner

end KalaiD5
