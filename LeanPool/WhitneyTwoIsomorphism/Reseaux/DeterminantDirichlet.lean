/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Reseaux.Rational
public import LeanPool.WhitneyTwoIsomorphism.Fondations.IntegerSystems

/-! # Integral multiples of Dirichlet potentials

For unit conductances, integral boundary data and integral interior
sources imply that the determinant of the reduced integer Laplacian
clears the denominators of real potentials, currents and divergences.
The multiplication identity holds even for a singular reduced matrix;
reachability is used separately to guarantee a nonzero multiplier.
-/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {V E : Type*}

/-- The reduced integer Laplacian has nonzero determinant whenever every
    vertex reaches the boundary in the underlying undirected network. -/
theorem Network.reducedLaplacian_int_det_ne_zero [Fintype V] [DecidableEq V]
    [Fintype E] (G : Network V E) (B : Finset V)
    (hreach : ∀ a : V, ∃ b : V, b ∈ B ∧ G.Reaches a b) :
    (G.reducedLaplacian B ℤ).det ≠ 0 := by
  have hm := (Int.castRingHom ℝ).map_det (G.reducedLaplacian B ℤ)
  change ((G.reducedLaplacian B ℤ).det : ℝ) =
    ((G.reducedLaplacian B ℤ).map (Int.castRingHom ℝ)).det at hm
  rw [G.reducedLaplacian_map B] at hm
  intro h
  rw [h, Int.cast_zero] at hm
  exact G.reducedLaplacian_det_ne_zero B hreach hm.symm

/-- The integer reduced determinant times every real potential is an
    integer if the boundary values and the interior divergences are
    integral. The values of q in the interior and of j on the boundary
    are irrelevant. No nonsingularity assumption is needed. -/
theorem Network.det_mul_potential_integral [Fintype V] [DecidableEq V]
    [Fintype E] (G : Network V E) (B : Finset V) (q j : V → ℤ)
    (u : V → ℝ) (hq : ∀ v ∈ B, u v = (q v : ℝ))
    (hj : ∀ v : V, v ∉ B → G.divergence u v = (j v : ℝ)) :
    ∀ v : V, ∃ k : ℤ, ((G.reducedLaplacian B ℤ).det : ℝ) * u v = (k : ℝ) := by
  let A := G.reducedLaplacian B ℤ
  let w : V → ℝ := fun v => (q v : ℝ)
  let z : {v : V // v ∉ B} → ℝ := fun v => u v.val - w v.val
  let b : {v : V // v ∉ B} → ℤ :=
    fun v => j v.val - (G.laplacian ℤ *ᵥ q) v.val
  have hz : u = w + zeroExtend B z := by
    funext v
    change u v = w v + zeroExtend B z v
    by_cases hv : v ∈ B
    · rw [zeroExtend_boundary B z hv, add_zero]
      exact hq v hv
    · let i : {v : V // v ∉ B} := ⟨v, hv⟩
      change u v = w v + zeroExtend B z i.val
      rw [zeroExtend_interior]
      change u v = w v + (u v - w v)
      ring
  have hfull : G.laplacian ℝ *ᵥ u =
      G.laplacian ℝ *ᵥ w + G.laplacian ℝ *ᵥ zeroExtend B z := by
    calc
      G.laplacian ℝ *ᵥ u = G.laplacian ℝ *ᵥ (w + zeroExtend B z) :=
        congrArg (fun t => G.laplacian ℝ *ᵥ t) hz
      _ = _ := by rw [Matrix.mulVec_add]
  have heq : (Int.castRingHom ℝ).mapMatrix A *ᵥ z =
      (Int.castRingHom ℝ) ∘ b := by
    have hmap : (Int.castRingHom ℝ).mapMatrix A = G.reducedLaplacian B ℝ :=
      G.reducedLaplacian_map B (Int.castRingHom ℝ)
    rw [hmap]
    funext v
    rw [G.reducedLaplacian_mulVec B z v]
    have hv := congrFun hfull v.val
    change (G.laplacian ℝ *ᵥ u) v.val =
      (G.laplacian ℝ *ᵥ w) v.val +
        (G.laplacian ℝ *ᵥ zeroExtend B z) v.val at hv
    have hd := hj v.val v.property
    rw [← G.laplacian_mulVec_divergence u] at hd
    have hw : ((G.laplacian ℤ *ᵥ q) v.val : ℝ) =
        (G.laplacian ℝ *ᵥ w) v.val := by
      have hh := (Int.castRingHom ℝ).map_mulVec (G.laplacian ℤ) q v.val
      rw [G.laplacian_map (Int.castRingHom ℝ)] at hh
      exact hh
    change (G.laplacian ℝ *ᵥ zeroExtend B z) v.val =
      ((j v.val - (G.laplacian ℤ *ᵥ q) v.val : ℤ) : ℝ)
    rw [Int.cast_sub, hw]
    linarith only [hv, hd]
  intro v
  change ∃ k : ℤ, (A.det : ℝ) * u v = (k : ℝ)
  by_cases hv : v ∈ B
  · refine ⟨A.det * q v, ?_⟩
    rw [hq v hv, Int.cast_mul]
  · let i : {v : V // v ∉ B} := ⟨v, hv⟩
    have hs := det_mul_solution_of_map (Int.castRingHom ℝ) A b z heq i
    change (A.det : ℝ) * (u v - (q v : ℝ)) =
      (((A.adjugate *ᵥ b) i : ℤ) : ℝ) at hs
    refine ⟨(A.adjugate *ᵥ b) i + A.det * q v, ?_⟩
    calc
      (A.det : ℝ) * u v =
          (A.det : ℝ) * (u v - (q v : ℝ)) + (A.det : ℝ) * (q v : ℝ) := by ring
      _ = _ := by rw [hs, Int.cast_add, Int.cast_mul]

/-- Any integer multiplier clearing the vertex potentials also clears
    every edge current, without finiteness or Kirchhoff assumptions. -/
theorem Network.current_integral_of_potential_integral (G : Network V E)
    (u : V → ℝ) (D : ℤ)
    (h : ∀ v : V, ∃ k : ℤ, (D : ℝ) * u v = (k : ℝ)) :
    ∀ e : E, ∃ k : ℤ, (D : ℝ) * G.current u e = (k : ℝ) := by
  intro e
  obtain ⟨a, ha⟩ := h (G.tail e)
  obtain ⟨b, hb⟩ := h (G.head e)
  refine ⟨a - b, ?_⟩
  rw [Network.current, mul_sub, ha, hb, Int.cast_sub]

/-- Any integer multiplier clearing the edge currents clears every
    divergence. Only finiteness of the edge type is required. -/
theorem Network.divergence_integral_of_current_integral [Fintype E]
    (G : Network V E) (u : V → ℝ) (D : ℤ)
    (h : ∀ e : E, ∃ k : ℤ, (D : ℝ) * G.current u e = (k : ℝ)) :
    ∀ v : V, ∃ k : ℤ, (D : ℝ) * G.divergence u v = (k : ℝ) := by
  classical
  choose k hk using h
  intro v
  have hsum (f : E → V) :
      (∑ e : E, (D : ℝ) * (if f e = v then G.current u e else 0)) =
        ((∑ e : E, if f e = v then k e else 0 : ℤ) : ℝ) := by
    rw [Int.cast_sum]
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : f e = v
    · simpa only [he, ite_true] using hk e
    · simp [he]
  refine ⟨(∑ e : E, if G.tail e = v then k e else 0) -
    (∑ e : E, if G.head e = v then k e else 0), ?_⟩
  simp only [Network.divergence, mul_sub, Finset.mul_sum, Int.cast_sub]
  rw [hsum G.tail, hsum G.head]

/-- Integral boundary values and integral interior divergence imply a
    common nonzero integer multiplier for potentials, currents and all
    divergences: the determinant of the reduced integer Laplacian. -/
theorem Network.det_mul_dirichlet_integral [Fintype V] [DecidableEq V]
    [Fintype E] (G : Network V E) (B : Finset V) (q j : V → ℤ)
    (u : V → ℝ) (hq : ∀ v ∈ B, u v = (q v : ℝ))
    (hj : ∀ v : V, v ∉ B → G.divergence u v = (j v : ℝ))
    (hreach : ∀ a : V, ∃ b : V, b ∈ B ∧ G.Reaches a b) :
    let D := (G.reducedLaplacian B ℤ).det
    D ≠ 0 ∧
      (∀ v : V, ∃ k : ℤ, (D : ℝ) * u v = (k : ℝ)) ∧
      (∀ e : E, ∃ k : ℤ, (D : ℝ) * G.current u e = (k : ℝ)) ∧
      (∀ v : V, ∃ k : ℤ, (D : ℝ) * G.divergence u v = (k : ℝ)) := by
  have hp := G.det_mul_potential_integral B q j u hq hj
  have hc := G.current_integral_of_potential_integral u
    (G.reducedLaplacian B ℤ).det hp
  exact ⟨G.reducedLaplacian_int_det_ne_zero B hreach, hp, hc,
    G.divergence_integral_of_current_integral u _ hc⟩

end Theorie.Reseaux
