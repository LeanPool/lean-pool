/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import LeanPool.DynamicalPhi43.RegularityStructures.Abstract.Singular.KGamma.Defs
public import LeanPool.DynamicalPhi43.RegularityStructures.Abstract.Integration.SchauderComp
public import LeanPool.DynamicalPhi43.RegularityStructures.Abstract.Profile.JMap
public import LeanPool.DynamicalPhi43.RegularityStructures.Abstract.Model
public import LeanPool.DynamicalPhi43.RegularityStructures.Analysis.Heat.Schauder.TaylorKernel

/-!
# Singular `𝒦_γ`: the `X^k`-components of `J(x) τ` and `N_γ f(x)`

The `X^k`-components of `J(x) τ` (`jMapP`) and of `N_γ f(x)` (`nVecS`), and the action of `Γ`:
`Γ_{yx} N f(x)` has `X^k`-coefficient `(1/k!) ∑_l (y−x)^l/l! · nCoeffS f x (k+l)`.
-/

public section

open Set

namespace RegularityStructures

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {𝒯 : RegularityStructure ι} {N' : ℕ}

namespace Model

theorem jMapP_apply_emb (M : Model 𝒯 parabolicSemigroup) (h : ParabolicSpace → ℝ)
    (P : PolynomialSector 𝒯 N') (y : ParabolicSpace) (τ : ι → ℝ) (k : PolyIndex N') :
    jMapP M h P y τ (P.emb k) = ∑ i, τ i * (if polyDeg N' k < 𝒯.deg i + 2 then
      jCoeffP M h y i k.val / multiFactorial k.val else 0) := by
  classical
  simp only [jMapP, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, jVecP,
    smul_eq_mul, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [Finset.sum_eq_single k]
  · by_cases hp : polyDeg N' k < 𝒯.deg i + 2 <;> simp [hp]
  · intro c _ hc
    by_cases hp : polyDeg N' c < 𝒯.deg i + 2 <;> simp [hp, single_emb_apply, hc]
  · simp

theorem nVecS_mem_subspace (M : Model 𝒯 parabolicSemigroup) (h : ParabolicSpace → ℝ)
    (P : PolynomialSector 𝒯 N') (γ : ℝ) (f : ParabolicSpace → ι → ℝ) (x : ParabolicSpace) :
    M.nVecS h P γ f x ∈ P.subspace := by
  classical
  unfold nVecS
  refine Submodule.sum_mem _ fun k _ => ?_
  split_ifs
  · exact Submodule.smul_mem _ _ (single_emb_mem_subspace P k)
  · exact Submodule.zero_mem _

theorem nVecS_apply_emb (M : Model 𝒯 parabolicSemigroup) (h : ParabolicSpace → ℝ)
    (P : PolynomialSector 𝒯 N') (γ : ℝ) (f : ParabolicSpace → ι → ℝ) (y : ParabolicSpace)
    (k : PolyIndex N') :
    M.nVecS h P γ f y (P.emb k) = if polyDeg N' k < γ + 2 then
      M.nCoeffS h f y k.val / multiFactorial k.val else 0 := by
  classical
  simp only [nVecS, Finset.sum_apply]
  rw [Finset.sum_eq_single k]
  · by_cases hp : polyDeg N' k < γ + 2 <;> simp [hp]
  · intro c _ hc
    by_cases hp : polyDeg N' c < γ + 2 <;> simp [hp, single_emb_apply, hc]
  · simp

theorem gammaMap_nVecS_apply_emb {M : Model 𝒯 parabolicSemigroup} {h : ParabolicSpace → ℝ} {P :
  PolynomialSector 𝒯 N'}
    (hM : M.IsPolyCompatible P) (γ : ℝ) (f : ParabolicSpace → ι → ℝ)
    (x y : ParabolicSpace) (k : PolyIndex N')
    (hNγ : ∀ l : Fin 4 →₀ ℕ, (multiDeg l : ℝ) < γ + 2 → multiDeg l < N') :
    M.gammaMap y x (nVecS M h P γ f x) (P.emb k) * multiFactorial k.val =
      ∑ l ∈ taylorIdx (γ + 2 - multiDeg k.val), coeffT (parabolicCoords (y - x)) l *
        nCoeffS M h f x (k.val + l) := by
  classical
  set c := parabolicCoords (y - x) with hc
  have hcomp : ∀ l' : PolyIndex N', M.gammaMap y x (if polyDeg N' l' < γ + 2 then
      (nCoeffS M h f x l'.val / multiFactorial l'.val) • (Pi.single (P.emb l') 1 : ι → ℝ) else 0)
      (P.emb k) = if polyDeg N' l' < γ + 2 then (nCoeffS M h f x l'.val / multiFactorial l'.val) *
        (if k.val ≤ l'.val then
          ∏ i, (c i ^ (l'.val i - k.val i) * ((l'.val i).choose (k.val i) : ℕ))
          else 0) else 0 := by
    intro l'
    by_cases hp : polyDeg N' l' < γ + 2
    · simp only [hp, ite_true, map_smul, Pi.smul_apply, smul_eq_mul]
      rw [gammaMap_single_emb hM y x l', Finset.sum_apply, Finset.sum_eq_single k]
      · simp only [Pi.smul_apply, smul_eq_mul, single_emb_apply, ite_true, mul_one]
        rw [polyTranslate_single_apply]
      · intro m _ hm
        simp [single_emb_apply, hm]
      · simp
    · simp [hp]
  unfold nVecS
  rw [map_sum, Finset.sum_apply]
  simp only [hcomp]
  set g : PolyIndex N' → ℝ := fun l' => (nCoeffS M h f x l'.val / multiFactorial l'.val) *
    ∏ i, (c i ^ (l'.val i - k.val i) * ((l'.val i).choose (k.val i) : ℕ)) with hg
  have hsum : ∑ l' : PolyIndex N', (if polyDeg N' l' < γ + 2 then
      (nCoeffS M h f x l'.val / multiFactorial l'.val) *
        (if k.val ≤ l'.val then
          ∏ i, (c i ^ (l'.val i - k.val i) * ((l'.val i).choose (k.val i) : ℕ))
          else 0) else 0) =
      ∑ l' ∈ Finset.univ.filter (fun l' : PolyIndex N' => polyDeg N' l' < γ + 2 ∧ k.val ≤ l'.val),
        g l' := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun l' _ => ?_
    by_cases hp : polyDeg N' l' < γ + 2 <;> by_cases hk : k.val ≤ l'.val <;> simp [hp, hk, hg]
  rw [hsum, Finset.sum_mul]
  refine Finset.sum_bij' (fun l' _ => l'.val - k.val)
    (fun l hl => (⟨k.val + l, ?_⟩ : PolyIndex N')) ?_ ?_ ?_ ?_ ?_
  · have hl' := (mem_taylorIdx_iff _).1 hl
    have hadd : multiDeg (k.val + l) = multiDeg k.val + multiDeg l := map_add _ _ _
    have : (multiDeg (k.val + l) : ℝ) < γ + 2 := by
      rw [hadd]; push_cast; linarith
    exact hNγ _ this
  · intro l' hl'
    obtain ⟨hp, hkl⟩ := Finset.mem_filter.1 hl' |>.2
    rw [mem_taylorIdx_iff]
    have hw := weight_add_tsub hkl
    have : (multiDeg (l'.val - k.val) : ℝ) = multiDeg l'.val - multiDeg k.val := by
      have : multiDeg l'.val = multiDeg k.val + multiDeg (l'.val - k.val) := hw
      rw [this]; push_cast; ring
    rw [this]
    have hp' : (multiDeg l'.val : ℝ) < γ + 2 := hp
    linarith
  · intro l hl
    have hl' := (mem_taylorIdx_iff _).1 hl
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
    · have hadd : multiDeg (k.val + l) = multiDeg k.val + multiDeg l := map_add _ _ _
      change ((Finsupp.weight parabolicWeight (k.val + l) : ℕ) : ℝ) < γ + 2
      change (multiDeg (k.val + l) : ℝ) < γ + 2
      rw [hadd]; push_cast; linarith
    · exact le_self_add
  · intro l' hl'
    obtain ⟨hp, hkl⟩ := Finset.mem_filter.1 hl' |>.2
    exact Subtype.ext (add_tsub_cancel_of_le hkl)
  · intro l hl
    simp
  · intro l' hl'
    obtain ⟨hp, hkl⟩ := Finset.mem_filter.1 hl' |>.2
    have hl'1 : l'.val = k.val + (l'.val - k.val) := (add_tsub_cancel_of_le hkl).symm
    have hc := coeff_translate_eq c k.val (l'.val - k.val)
    rw [← hl'1] at hc
    simp only [hg]
    rw [← hc]
    rw [← hl'1]
    ring

end Model

end RegularityStructures

end
