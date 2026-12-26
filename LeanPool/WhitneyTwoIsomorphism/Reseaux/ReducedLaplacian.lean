/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import LeanPool.WhitneyTwoIsomorphism.Reseaux.Laplacian
public import LeanPool.WhitneyTwoIsomorphism.Reseaux.Dirichlet

/-! # Reduced Laplacians with a prescribed boundary
The interior is indexed by the subtype of vertices outside a finite boundary.
The zero extension and Dirichlet uniqueness imply nonsingularity over ℝ.
-/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {V E : Type*} [DecidableEq V]

/-- Extend an interior vector by zero at the boundary. -/
def zeroExtend {R : Type*} [Zero R] (B : Finset V)
    (z : {v : V // v ∉ B} → R) (v : V) : R :=
  if h : v ∉ B then z ⟨v, h⟩ else 0

/-- The extension is zero on the boundary. -/
theorem zeroExtend_boundary {R : Type*} [Zero R] (B : Finset V)
    (z : {v : V // v ∉ B} → R) {v : V} (hv : v ∈ B) :
    zeroExtend B z v = 0 := by
  simp [zeroExtend, hv]

/-- The extension recovers the interior vector. -/
theorem zeroExtend_interior {R : Type*} [Zero R] (B : Finset V)
    (z : {v : V // v ∉ B} → R) (v : {v : V // v ∉ B}) :
    zeroExtend B z v.val = z v := by
  simp [zeroExtend, v.property]

/-- Restrict a potential after subtracting its value at the ground. -/
def normalizedPotential {R : Type*} [AddGroup R] (b : V) (f : V → R) :
    {v : V // v ∉ ({b} : Finset V)} → R :=
  fun v => f v.val - f b

/-- Zero extension recovers the potential normalized at the ground. -/
theorem zeroExtend_normalizedPotential {R : Type*} [AddGroup R]
    (b : V) (f : V → R) :
    zeroExtend {b} (normalizedPotential b f) = f - (fun _ => f b) := by
  funext v
  by_cases hv : v ∈ ({b} : Finset V)
  · have hb : v = b := by simpa using hv
    subst v
    rw [zeroExtend_boundary _ _ hv]
    simp
  · exact zeroExtend_interior {b} (normalizedPotential b f) ⟨v, hv⟩

/-- The principal submatrix of the Laplacian on interior vertices. -/
noncomputable def Network.reducedLaplacian [Fintype E]
    (G : Network V E) (B : Finset V) (R : Type*) [Ring R] :
    Matrix {v : V // v ∉ B} {v : V // v ∉ B} R :=
  (G.laplacian R).submatrix Subtype.val Subtype.val

/-- Multiplication by the reduced matrix equals multiplication by the full
    matrix after zero extension, restricted to interior rows. -/
theorem Network.reducedLaplacian_mulVec [Fintype V] [Fintype E]
    (G : Network V E) (B : Finset V) {R : Type*} [Ring R]
    (z : {v : V // v ∉ B} → R) (v : {v : V // v ∉ B}) :
    (G.reducedLaplacian B R *ᵥ z) v =
      (G.laplacian R *ᵥ zeroExtend B z) v.val := by
  change (∑ j : {j : V // j ∉ B}, G.laplacian R v.val j.val * z j) =
    ∑ j : V, G.laplacian R v.val j * zeroExtend B z j
  let f : V → R := fun j => G.laplacian R v.val j * zeroExtend B z j
  calc
    (∑ j : {j : V // j ∉ B}, G.laplacian R v.val j.val * z j) =
        ∑ j : {j : V // j ∉ B}, f j.val := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [f, zeroExtend_interior]
    _ = ∑ j ∈ (Finset.univ : Finset V).filter (fun j => j ∉ B), f j := by
      exact (Finset.sum_subtype _ (fun j => by simp) f).symm
    _ = ∑ j : V, f j := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j ∈ B
      · simp [hj, f, zeroExtend_boundary B z hj]
      · simp [hj]
    _ = _ := rfl

omit [DecidableEq V] in
/-- The reduced Laplacian is symmetric over a commutative ring. -/
theorem Network.reducedLaplacian_transpose [Fintype E]
    (G : Network V E) (B : Finset V) (R : Type*) [CommRing R] :
    (G.reducedLaplacian B R)ᵀ = G.reducedLaplacian B R := by
  ext i j
  change G.laplacian R j.val i.val = G.laplacian R i.val j.val
  exact congrFun (congrFun (G.laplacian_transpose R) i.val) j.val

/-- If every vertex reaches the boundary, the real reduced Laplacian
    defines an injective map on interior potentials. -/
theorem Network.reducedLaplacian_injective [Fintype V] [Fintype E]
    (G : Network V E) (B : Finset V)
    (hreach : ∀ a : V, ∃ b : V, b ∈ B ∧ G.Reaches a b) :
    Function.Injective (G.reducedLaplacian B ℝ).mulVec := by
  intro z w hzw
  have hpot : zeroExtend B z = zeroExtend B w := by
    apply G.dirichlet_unique (↑B : Set V)
    · exact hreach
    · intro a ha
      change a ∈ B at ha
      rw [zeroExtend_boundary B z ha, zeroExtend_boundary B w ha]
    · intro a ha
      change a ∉ B at ha
      let v : {v : V // v ∉ B} := ⟨a, ha⟩
      have h := congrFun hzw v
      change (G.reducedLaplacian B ℝ *ᵥ z) v =
        (G.reducedLaplacian B ℝ *ᵥ w) v at h
      rw [G.reducedLaplacian_mulVec B z v, G.reducedLaplacian_mulVec B w v,
        G.laplacian_mulVec_divergence, G.laplacian_mulVec_divergence] at h
      exact h
  funext v
  have h := congrFun hpot v.val
  rw [zeroExtend_interior B z v, zeroExtend_interior B w v] at h
  exact h

/-- The real reduced Laplacian is a unit in the matrix ring. -/
theorem Network.reducedLaplacian_isUnit [Fintype V] [Fintype E]
    (G : Network V E) (B : Finset V)
    (hreach : ∀ a : V, ∃ b : V, b ∈ B ∧ G.Reaches a b) :
    IsUnit (G.reducedLaplacian B ℝ) := by
  exact Matrix.mulVec_injective_iff_isUnit.mp (G.reducedLaplacian_injective B hreach)

/-- In particular, its determinant is nonzero. -/
theorem Network.reducedLaplacian_det_ne_zero [Fintype V] [Fintype E]
    (G : Network V E) (B : Finset V)
    (hreach : ∀ a : V, ∃ b : V, b ∈ B ∧ G.Reaches a b) :
    (G.reducedLaplacian B ℝ).det ≠ 0 := by
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (G.reducedLaplacian_isUnit B hreach)).ne_zero

end Theorie.Reseaux
