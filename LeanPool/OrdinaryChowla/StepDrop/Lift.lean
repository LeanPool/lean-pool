/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.StepDrop.Through
public import LeanPool.OrdinaryChowla.StepDrop.Outer
public import LeanPool.OrdinaryChowla.StepDrop.TransportCost

/-! # Pullback of the middle group across one quotient

Only the slow and rational factors are lifted linearly. The middle
factor is defined by solving the group identity and therefore has
exactly the required image in the quotient. -/

@[expose] public section
noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct

namespace Chowla.StepDrop

universe u

variable {L : Type u} {M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s t d e : ℕ} (D : RationalFilteredNilmanifold L s d)
  (E : RationalFilteredNilmanifold M t e)

theorem transport_outer (A : L →ₗ[ℚ] M) (hA : Filtered D.filtration E.filtration A)
    {p H : ℝ} (hp : 0 ≤ p) (hH : 0 < H) (hd : (d : ℝ) ≤ p) (he : (e : ℝ) ≤ p)
    (h : MatrixBound D E A p) {x z : PolyGroup D.filtration.realification}
    (ho : Outer D H p x z) :
    Outer E H ((p + 3) ^ 4) (transport D.filtration E.filtration A hA x)
      (transport D.filtration E.filtration A hA z) := by
  obtain ⟨hx, m, hm, hm', hz⟩ := ho
  refine ⟨?_, transport_grid D E A hA z hp hd he h hm hm' hz⟩
  have hcost : 3 * p ≤ (p + 3) ^ 4 := by
    have h1 : 3 * p ≤ (p + 3) ^ 2 := by nlinarith
    exact h1.trans (pow_le_pow_right₀ (by linarith) (by decide))
  exact E.filtration.polynomialSlowBound_mono E.basis wt _ (fun _ => hH)
    (Real.exp_le_exp.mpr hcost) _ (transport_slow D E A hA x hp hd h hH hx)

theorem split_preimage (ψ : L →ₗ⁅ℚ⁆ M) (hψ : Filtered D.filtration E.filtration ψ.toLinearMap)
    (B : M →ₗ[ℚ] L) (hB : Filtered E.filtration D.filtration B)
    (hr : Function.RightInverse B ψ) {p H : ℝ} (hp : 0 ≤ p) (hH : 0 < H)
    (hd : (d : ℝ) ≤ p) (he : (e : ℝ) ≤ p) (h : MatrixBound E D B p)
    (y : PolyGroup D.filtration.realification) (K : LieSubalgebra ℚ M)
    (hs : Split E (push D.filtration E.filtration ψ hψ y) K H p) :
    Split D y (K.comap ψ) H ((p + 3) ^ 4) := by
  obtain ⟨X, b, Z, hx, ho, hb⟩ := (split_iff E).mp hs
  let ρ := transport E.filtration D.filtration B hB
  let m := (ρ X)⁻¹ * y * (ρ Z)⁻¹
  have hm : push D.filtration E.filtration ψ hψ m = b := by
    dsimp only [m, ρ]
    rw [map_mul, map_mul, map_inv, map_inv, push_section _ _ ψ hψ B hB hr,
      push_section _ _ ψ hψ B hB hr, ← hx]
    group
  refine (split_iff D).mpr ⟨ρ X, m, ρ Z, ?_, transport_outer E D B hB hp hH he hd h ho, ?_⟩
  · dsimp only [m]
    group
  · intro α
    rw [real_comap]
    change realificationLieHom ψ (coefficients (m.coord : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] L)) α) ∈
      realificationLieSubalgebra K
    rw [← push_coeff D.filtration E.filtration ψ hψ m α, hm]
    exact hb α

theorem split_image (φ : L →ₗ⁅ℚ⁆ M) (hφ : Filtered D.filtration E.filtration φ.toLinearMap)
    {p H : ℝ} (hp : 0 ≤ p) (hH : 0 < H) (hd : (d : ℝ) ≤ p) (he : (e : ℝ) ≤ p)
    (h : MatrixBound D E φ.toLinearMap p)
    (y : PolyGroup D.filtration.realification) (K : LieSubalgebra ℚ L)
    (hs : Split D y K H p) :
    Split E (push D.filtration E.filtration φ hφ y) (K.map φ) H ((p + 3) ^ 4) := by
  obtain ⟨X, b, Z, hx, ho, hb⟩ := (split_iff D).mp hs
  let f := push D.filtration E.filtration φ hφ
  refine (split_iff E).mpr ⟨f X, f b, f Z, ?_, transport_outer D E _ hφ hp hH hd he h ho, ?_⟩
  · dsimp only [f]
    rw [← map_mul, ← map_mul, hx]
  · intro α
    dsimp only [f]
    rw [realificationLieSubalgebra_map, push_coeff]
    exact ⟨_, hb α, rfl⟩

private theorem sandwich_eq {G : Type*} [Monoid G] (x z : G)
    {X b Z y : G} (he : X * b * Z = y) : x * X * b * (Z * z) = x * y * z := by
  rw [← he]
  simp only [mul_assoc]

theorem split_outer {C : ℕ} (hc : ProductLaw.{u} s C) (w : Fin d → ℕ)
    (hw : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i}))
    {p H : ℝ} (hp : 0 ≤ p) (hH : 0 < H) (hD : D.GeometryComplexityLE p)
    {x y z : PolyGroup D.filtration.realification} {K : LieSubalgebra ℚ L}
    (ho : Outer D H p x z) (hs : Split D y K H p) : Split D (x * y * z) K H ((p + C) ^ C) := by
  obtain ⟨X, b, Z, hx, ho', hb⟩ := (split_iff D).mp hs
  have hprod := hc D w hw hp hH hD ho ho'
  exact (split_iff D).mpr ⟨x * X, b, Z * z, sandwich_eq x z hx, hprod, hb⟩

end Chowla.StepDrop
