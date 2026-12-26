/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Reseaux.ReducedLaplacian

/-! # Change of coefficients and rational Dirichlet solutions -/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {V E : Type*}

/-- The Laplacian commutes with a homomorphism of coefficient rings. -/
theorem Network.laplacian_map [Fintype E] {R S : Type*} [Ring R] [Ring S]
    (G : Network V E) (f : R →+* S) :
    (G.laplacian R).map f = G.laplacian S := by
  ext i j
  change f (∑ e : E, G.incidence R i e * G.incidence R j e) =
    ∑ e : E, G.incidence S i e * G.incidence S j e
  simp only [map_sum, map_mul, G.incidence_map]

/-- The reduced Laplacian also commutes with change of coefficients. -/
theorem Network.reducedLaplacian_map [Fintype E]
    {R S : Type*} [Ring R] [Ring S] (G : Network V E)
    (B : Finset V) (f : R →+* S) :
    (G.reducedLaplacian B R).map f = G.reducedLaplacian B S := by
  ext i j
  change f (G.laplacian R i.val j.val) = G.laplacian S i.val j.val
  exact congrFun (congrFun (G.laplacian_map f) i.val) j.val

/-- Injectivity over a larger field descends to the smaller field. -/
theorem matrix_mulVec_injective_of_map {ι K F : Type*} [Fintype ι]
    [Field K] [Field F] (f : K →+* F) (A : Matrix ι ι K)
    (h : Function.Injective (A.map f).mulVec) :
    Function.Injective A.mulVec := by
  intro x y hxy
  have heq : (A.map f).mulVec (f ∘ x) = (A.map f).mulVec (f ∘ y) := by
    funext i
    rw [← f.map_mulVec A x i, ← f.map_mulVec A y i, hxy]
  funext i
  exact f.injective (congrFun (h heq) i)

/-- A square system nonsingular after extension of fields is solvable
    over the original field for every right-hand side. -/
theorem matrix_mulVec_surjective_of_map {ι K F : Type*} [Fintype ι]
    [Field K] [Field F] (f : K →+* F)
    (A : Matrix ι ι K) (h : Function.Injective (A.map f).mulVec) :
    Function.Surjective A.mulVec := by
  classical
  apply Matrix.mulVec_surjective_iff_isUnit.mpr
  exact Matrix.mulVec_injective_iff_isUnit.mp (matrix_mulVec_injective_of_map f A h)

/-- The rational reduced Laplacian is invertible when every vertex
    reaches the boundary. -/
theorem Network.reducedLaplacian_rat_isUnit [Fintype V] [DecidableEq V]
    [Fintype E] (G : Network V E) (B : Finset V)
    (hreach : ∀ a : V, ∃ b : V, b ∈ B ∧ G.Reaches a b) :
    IsUnit (G.reducedLaplacian B ℚ) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  apply matrix_mulVec_injective_of_map (Rat.castHom ℝ)
  rw [G.reducedLaplacian_map B]
  exact G.reducedLaplacian_injective B hreach

/-- Rational boundary values admit a rational harmonic extension.
    The values of q outside the boundary are arbitrary. -/
theorem Network.exists_rat_dirichlet [Fintype V] [Fintype E]
    (G : Network V E) (B : Finset V) (q : V → ℚ)
    (hreach : ∀ a : V, ∃ b : V, b ∈ B ∧ G.Reaches a b) :
    ∃ r : V → ℚ, (∀ a ∈ B, r a = q a) ∧
      (∀ a : V, a ∉ B → (G.laplacian ℚ *ᵥ r) a = 0) := by
  classical
  let b : {v : V // v ∉ B} → ℚ := fun v => -(G.laplacian ℚ *ᵥ q) v.val
  have hsurj := Matrix.mulVec_surjective_iff_isUnit.mpr
    (G.reducedLaplacian_rat_isUnit B hreach)
  obtain ⟨z, hz⟩ := hsurj b
  refine ⟨q + zeroExtend B z, ?_, ?_⟩
  · intro a ha
    change q a + zeroExtend B z a = q a
    rw [zeroExtend_boundary B z ha, add_zero]
  · intro a ha
    let v : {v : V // v ∉ B} := ⟨a, ha⟩
    have he := congrFun hz v
    change (G.reducedLaplacian B ℚ *ᵥ z) v = -(G.laplacian ℚ *ᵥ q) a at he
    rw [G.reducedLaplacian_mulVec B z v] at he
    rw [Matrix.mulVec_add]
    change (G.laplacian ℚ *ᵥ q) a + (G.laplacian ℚ *ᵥ zeroExtend B z) a = 0
    change (G.laplacian ℚ *ᵥ zeroExtend B z) a = _ at he
    rw [he, add_neg_cancel]

/-- Every real harmonic potential with rational boundary values is rational
    on all vertices (in fact one rational vector lifts to the entire potential). -/
theorem Network.rat_of_real_dirichlet [Finite V] [Fintype E]
    (G : Network V E) (B : Finset V) (q : V → ℚ) (u : V → ℝ)
    (hreach : ∀ a : V, ∃ b : V, b ∈ B ∧ G.Reaches a b)
    (hB : ∀ a ∈ B, u a = (q a : ℝ))
    (hu : ∀ a : V, a ∉ B → G.divergence u a = 0) :
    ∃ r : V → ℚ, ∀ a : V, u a = (r a : ℝ) := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨r, hrB, hrD⟩ := G.exists_rat_dirichlet B q hreach
  let w : V → ℝ := fun a => (r a : ℝ)
  have hw : ∀ a : V, a ∉ B → G.divergence w a = 0 := by
    intro a ha
    have h := (Rat.castHom ℝ).map_mulVec (G.laplacian ℚ) r a
    rw [G.laplacian_map (Rat.castHom ℝ)] at h
    change ((G.laplacian ℚ *ᵥ r) a : ℝ) = (G.laplacian ℝ *ᵥ w) a at h
    rw [hrD a ha, Rat.cast_zero, G.laplacian_mulVec_divergence] at h
    exact h.symm
  have heq : u = w := by
    apply G.dirichlet_unique (↑B : Set V)
    · exact hreach
    · intro a ha
      change a ∈ B at ha
      change u a = (r a : ℝ)
      rw [hrB a ha]
      exact hB a ha
    · intro a ha
      change a ∉ B at ha
      rw [hu a ha, hw a ha]
  exact ⟨r, fun a => congrFun heq a⟩

end Theorie.Reseaux
