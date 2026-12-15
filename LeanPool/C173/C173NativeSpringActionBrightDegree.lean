/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringDarkForce
import Mathlib.Tactic.Ring

/-! # C173 Native Spring Action Bright Degree -/

public section
noncomputable section
open Matrix
open scoped BigOperators

namespace C173.SpringBridge

open C173.Call38 C173.Call43

private theorem pair_stiffness_apply_symm (G : PairGraph) (α κ : ℝ) (i j : Site) :
    pairStiffness G α κ i j = pairStiffness G α κ j i := by
  have hd : Call38.diag i j = Call38.diag j i := by
    by_cases h : i=j
    · simp [h]
    · simp [Call38.diag, h, Ne.symm h]
  simp only [pairStiffness, hd, (adjacency_relations G).1 i j]

/-- The original physical bulk force translated by the native scalar
bright line. In particular its degree-three bright term vanishes on
the actual dark hyperplane; the degree-two coefficient is exactly
three times the quadratic dark force, with both native (K) and
(alpha I) terms. -/
theorem native_spring_force_bright_translation
    (G : PairGraph) (α κ m : ℝ) (z : Site → ℝ) (hz : (∑ i : Site, z i) = 0) :
    let K := pairStiffness G α κ
    let x := fun i => z i + m
    let D := K *ᵥ z
    (∑ i : Site, (x i) ^ 3 * (K *ᵥ x) i) =
      16 * α * m ^ 4 + 3 * m ^ 2 * (∑ i : Site, z i * (D i + α * z i))+
      m * (∑ i : Site, (3 * (z i) ^ 2 * D i + α * (z i) ^ 3))+
      ∑ i : Site, (z i) ^ 3 * D i := by
  let K := pairStiffness G α κ
  let x := fun i : Site => z i + m
  let D := K *ᵥ z
  have hCols (j : Site) : (∑ i : Site, K i j) = α := by
    have h : (∑ i : Site, K i j) = ∑ i : Site, K j i :=
      Finset.sum_congr rfl (fun i _ => pair_stiffness_apply_symm G α κ i j)
    exact h.trans (real_stiffness_rows G α κ j)
  have hD : (∑ i : Site, D i) = 0 := by
    change (∑ i : Site, ∑ j : Site, K i j * z j) = 0
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hCols, ← Finset.mul_sum, hz, mul_zero]
  have hXZ (i : Site) : (K *ᵥ x) i = D i + α * m := by
    change (∑ j : Site, K i j * (z j + m)) = (∑ j : Site, K i j * z j) + α * m
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [real_stiffness_rows G α κ i]
  have head (i : Site) :
      (x i) ^ 3 * (K *ᵥ x) i =
      α * m ^ 4 + m ^ 3 * (D i + 3 * α * z i) + 3 * m ^ 2 * (z i * (D i + α * z i))+
      m * (3 * (z i) ^ 2 * D i + α * (z i) ^ 3) + (z i) ^ 3 * D i := by
    rw [hXZ]
    dsimp only [x]
    ring
  change (∑ i : Site, (x i) ^ 3 * (K *ᵥ x) i) = _
  simp only [head, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  rw [hD, hz]
  ring

/-- Original quartic endpoint on the same dark hyperplane. Its
nonconstant-in-dark terms have bright degree at most two. -/
theorem native_spring_endpoint_bright_translation (m : ℝ) (z : Site → ℝ)
    (hz : (∑ i : Site, z i) = 0) :
    (∑ i : Site, (z i + m) ^ 4) =
      16 * m ^ 4 + 6 * m ^ 2 * (∑ i : Site, (z i) ^ 2) +
        4 * m * (∑ i : Site, (z i) ^ 3) + ∑ i : Site, (z i) ^ 4 := by
  have head (i : Site) :
      (z i + m) ^ 4 = m ^ 4 + 4 * m ^ 3 * z i + 6 * m ^ 2 * (z i) ^ 2 + 4 * m * (z i) ^ 3 +
        (z i) ^ 4 := by ring
  simp only [head, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, hz, mul_zero, add_zero]

end C173.SpringBridge
