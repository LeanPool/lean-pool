/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.WordSpanStabilization
public import LeanPool.C179Clock.C179Cover.NativeDeckAction
public import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Ring

/-! Appendix E: Actual Guest Monomial55. -/

@[expose] public section
namespace C179Cover

open Matrix Set Module UpperHalfPlane A62U5.Deck C179Cover.CalibratedAcquisition
open scoped MatrixGroups UpperHalfPlane BigOperators
noncomputable section

/-- The indices of the constant, linear, and distinct quadratic coordinate monomials. -/
abbrev CoverFeatureIndex :=
  Unit ⊕ (Fin 9 ⊕ {p : Fin 9 × Fin 9 // p.1 ≤ p.2})

theorem c179_cover_feature_card : Fintype.card CoverFeatureIndex = 55 := by
  decide

/-- Evaluation of the constant, linear, and quadratic features of the nine matrix entries. -/
def c179CoverFeature (x : Fin 9 → ℝ) : CoverFeatureIndex → ℝ
  | .inl _ => 1
  | .inr (.inl i) => x i
  | .inr (.inr p) => x p.val.1 * x p.val.2

/-- The feature index for the product of two coordinates, ordered by their indices. -/
def c179CoverPair (i j : Fin 9) : CoverFeatureIndex :=
  .inr (.inr ⟨(min i j, max i j), min_le_max⟩)

theorem c179_cover_feature_pair (x : Fin 9 → ℝ) (i j : Fin 9) :
    c179CoverFeature x (c179CoverPair i j) = x i * x j := by
  change x (min i j) * x (max i j) = x i * x j
  rcases le_total i j with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, mul_comm]

/-- The coefficient of one coordinate in a linear functional on flattened matrices. -/
def c179FeatureCoeff (L : (Fin 9 → ℝ) →ₗ[ℝ] ℝ) (a : Fin 9) : ℝ :=
  L (fun j => if a = j then 1 else 0)

private theorem c179_feature_coeff_eval (L : (Fin 9 → ℝ) →ₗ[ℝ] ℝ) (x : Fin 9 → ℝ) :
    L x = ∑ a : Fin 9, c179FeatureCoeff L a * x a := by
  calc
    L x = ∑ a : Fin 9, x a • L (fun j => if a = j then 1 else 0) :=
      LinearMap.pi_apply_eq_sum_univ L x
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      change x a * c179FeatureCoeff L a = c179FeatureCoeff L a * x a
      exact mul_comm _ _

/-- The linear readout on features associated with a linear functional of the matrix entries. -/
def c179CoverFeatureLinear (L : (Fin 9 → ℝ) →ₗ[ℝ] ℝ) :
    (CoverFeatureIndex → ℝ) →ₗ[ℝ] ℝ :=
  ∑ a : Fin 9, c179FeatureCoeff L a • LinearMap.proj (Sum.inr (Sum.inl a))

/-- The linear readout on features for the product of two linear functionals. -/
def c179CoverFeatureProduct (L M : (Fin 9 → ℝ) →ₗ[ℝ] ℝ) :
    (CoverFeatureIndex → ℝ) →ₗ[ℝ] ℝ :=
  ∑ a : Fin 9, ∑ b : Fin 9,
    (c179FeatureCoeff L a * c179FeatureCoeff M b) • LinearMap.proj (c179CoverPair a b)

theorem c179_cover_feature_linear_read (L : (Fin 9 → ℝ) →ₗ[ℝ] ℝ) (x : Fin 9 → ℝ) :
    c179CoverFeatureLinear L (c179CoverFeature x) = L x := by
  simp only [c179CoverFeatureLinear, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, LinearMap.proj_apply, c179CoverFeature]
  exact (c179_feature_coeff_eval L x).symm

theorem c179_cover_feature_product_read (L M : (Fin 9 → ℝ) →ₗ[ℝ] ℝ) (x : Fin 9 → ℝ) :
    c179CoverFeatureProduct L M (c179CoverFeature x) = L x * M x := by
  simp only [c179CoverFeatureProduct, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, LinearMap.proj_apply, c179_cover_feature_pair]
  rw [c179_feature_coeff_eval L x, c179_feature_coeff_eval M x, Fintype.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- The linear action on features induced by a linear map of the flattened matrix entries. -/
def c179CoverFeatureAction (L : (Fin 9 → ℝ) →ₗ[ℝ] (Fin 9 → ℝ)) :
    (CoverFeatureIndex → ℝ) →ₗ[ℝ] (CoverFeatureIndex → ℝ) :=
  LinearMap.pi (fun
    | .inl _ => LinearMap.proj (Sum.inl ())
    | .inr (.inl i) => c179CoverFeatureLinear ((LinearMap.proj i).comp L)
    | .inr (.inr p) =>
      c179CoverFeatureProduct ((LinearMap.proj p.val.1).comp L) ((LinearMap.proj p.val.2).comp L))

theorem c179_cover_feature_action (L : (Fin 9 → ℝ) →ₗ[ℝ] (Fin 9 → ℝ)) (x : Fin 9 → ℝ) :
    c179CoverFeatureAction L (c179CoverFeature x) = c179CoverFeature (L x) := by
  funext k
  rcases k with k | k
  · cases k
    rfl
  · rcases k with i | p
    · exact c179_cover_feature_linear_read ((LinearMap.proj i).comp L) x
    · exact c179_cover_feature_product_read
        ((LinearMap.proj p.val.1).comp L) ((LinearMap.proj p.val.2).comp L) x

/-- The equivalence between pairs of three-dimensional matrix indices and nine coordinate
slots. -/
def c179CoverMatIndex : (Fin 3 × Fin 3) ≃ Fin 9 := finProdFinEquiv

/-- The nine-coordinate vector obtained by flattening a Lorentz matrix. -/
def c179CoverMatFlat (X : CoverMatrix) (j : Fin 9) : ℝ :=
  X (c179CoverMatIndex.symm j).1 (c179CoverMatIndex.symm j).2

/-- The linear map restoring a three-by-three matrix from its nine coordinates. -/
def c179CoverMatUnflat : (Fin 9 → ℝ) →ₗ[ℝ] CoverMatrix where
  toFun x := Matrix.of (fun i j => x (c179CoverMatIndex (i, j)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem c179_cover_unflat_flat (X : CoverMatrix) :
    c179CoverMatUnflat (c179CoverMatFlat X) = X := by
  apply Matrix.ext
  intro i j
  change X (c179CoverMatIndex.symm (c179CoverMatIndex (i, j))).1
    (c179CoverMatIndex.symm (c179CoverMatIndex (i, j))).2 = X i j
  rw [Equiv.symm_apply_apply]

/-- Right multiplication by a fixed matrix in flattened coordinates. -/
def c179CoverMatRight (A : CoverMatrix) : (Fin 9 → ℝ) →ₗ[ℝ] (Fin 9 → ℝ) where
  toFun x := c179CoverMatFlat (c179CoverMatUnflat x * A)
  map_add' x y := by
    change c179CoverMatFlat (c179CoverMatUnflat (x + y) * A) =
      c179CoverMatFlat (c179CoverMatUnflat x * A) + c179CoverMatFlat (c179CoverMatUnflat y * A)
    rw [map_add, Matrix.add_mul]
    rfl
  map_smul' r x := by
    change c179CoverMatFlat (c179CoverMatUnflat (r • x) * A) =
      r • c179CoverMatFlat (c179CoverMatUnflat x * A)
    rw [map_smul, Matrix.smul_mul]
    rfl

/-- The constant, linear, and quadratic features of an original guest deck matrix. -/
def c179NativeGuestFeature (Λ : Subgroup PGL(2, ℝ)) (g : Λ) : CoverFeatureIndex → ℝ :=
  c179CoverFeature (c179CoverMatFlat (actualDeckMatrix (g : PGL(2, ℝ))))

theorem c179_native_feature_right_action (Λ : Subgroup PGL(2, ℝ)) (a g : Λ) :
    c179CoverFeatureAction (c179CoverMatRight (actualDeckMatrix (a : PGL(2, ℝ))))
      (c179NativeGuestFeature Λ g) = c179NativeGuestFeature Λ (g * a) := by
  unfold c179NativeGuestFeature
  rw [c179_cover_feature_action]
  apply congrArg c179CoverFeature
  change c179CoverMatFlat (c179CoverMatUnflat
      (c179CoverMatFlat (actualDeckMatrix (g : PGL(2, ℝ)))) *
      actualDeckMatrix (a : PGL(2, ℝ))) = _
  rw [c179_cover_unflat_flat, Subgroup.coe_mul, actual_deck_mul]

theorem c179_native_depth54_feature_span (Λ : Subgroup PGL(2, ℝ))
    [ProperlyDiscontinuousSMul Λ ℍ] (v₀ : ℍ) {D : ℝ}
    (hD : DiamLe Λ D) (h0 : 0 ≤ D) :
    wordReachSpan ℝ (alphabet Λ v₀ D) (c179NativeGuestFeature Λ) 54 =
      Submodule.span ℝ (Set.range (c179NativeGuestFeature Λ)) := by
  obtain ⟨_, hSym, hGen⟩ := actual_short_alphabet Λ hD h0 v₀
  let W := wordReachSpan ℝ (alphabet Λ v₀ D) (c179NativeGuestFeature Λ) 55
  let _ : FiniteDimensional ℝ W := Submodule.finiteDimensional_of_le
    (show W ≤ (⊤ : Submodule ℝ (CoverFeatureIndex → ℝ)) from le_top)
  have hDim : finrank ℝ W ≤ 55 := by
    have hh := LinearMap.finrank_le_finrank_of_injective (f := W.subtype) Subtype.val_injective
    simpa only [Module.finrank_pi, c179_cover_feature_card] using hh
  have hone : c179NativeGuestFeature Λ 1 ≠ 0 := by
    intro h
    have hh := congrFun h (Sum.inl ())
    change (1 : ℝ) = 0 at hh
    exact one_ne_zero hh
  exact word_span_eq_all_from_rank_cap ℝ (alphabet Λ v₀ D) (c179NativeGuestFeature Λ)
    (fun a => c179CoverFeatureAction (c179CoverMatRight (actualDeckMatrix (a : PGL(2, ℝ)))))
    (c179_native_feature_right_action Λ) hSym hGen (d := 55) (r := 54)
    hone hDim (by decide)

theorem c179_native_feature_vanishes_all_of_depth85 (Λ : Subgroup PGL(2, ℝ))
    [ProperlyDiscontinuousSMul Λ ℍ] (v₀ : ℍ) {D : ℝ}
    (hD : DiamLe Λ D) (h0 : 0 ≤ D)
    (L : (CoverFeatureIndex → ℝ) →ₗ[ℝ] ℝ)
    (h85 : ∀ g ∈ wordBall (alphabet Λ v₀ D) 85, L (c179NativeGuestFeature Λ g) = 0)
    (g : Λ) : L (c179NativeGuestFeature Λ g) = 0 := by
  have hSpan : wordReachSpan ℝ (alphabet Λ v₀ D) (c179NativeGuestFeature Λ) 54 ≤ L.ker := by
    apply Submodule.span_le.2
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨w, hw, hn, hprod⟩ := ha
    exact LinearMap.mem_ker.2 (h85 a ⟨w, hw, hn.trans (by decide), hprod⟩)
  have hg : c179NativeGuestFeature Λ g ∈
      wordReachSpan ℝ (alphabet Λ v₀ D) (c179NativeGuestFeature Λ) 54 := by
    rw [c179_native_depth54_feature_span Λ v₀ hD h0]
    exact Submodule.subset_span (Set.mem_range_self g)
  exact LinearMap.mem_ker.1 (hSpan hg)

end
end C179Cover
