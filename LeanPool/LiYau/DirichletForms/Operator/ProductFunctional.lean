/-
Copyright (c) 2026 Yuka Ota. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuka Ota
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.DirichletForms.Operator.SubMarkov
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Positive functional on the product space

Use M. Riesz's positive-extension theorem before Riesz–Markov–Kakutani.
The key positivity argument uses a countable dense set of section parameters,
not an assumed transition kernel and not a finite-total-mass assumption.
-/

@[expose] public section

namespace DirichletForms

open MeasureTheory Filter Topology BigOperators
open scoped CompactlySupported

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- A product of compactly supported continuous functions. -/
def ccTensor (f g : C_c(X, ℝ)) : C_c(X × X, ℝ) :=
  ⟨⟨fun z => f z.1 * g z.2,
    (f.continuous.comp continuous_fst).mul (g.continuous.comp continuous_snd)⟩,
    HasCompactSupport.intro (f.hasCompactSupport.isCompact.prod g.hasCompactSupport.isCompact)
      (by
        intro z hz
        by_cases hf : z.1 ∈ tsupport (f : X → ℝ)
        · have hg : z.2 ∉ tsupport (g : X → ℝ) := fun h => hz ⟨hf, h⟩
          have h0 : g z.2 = 0 := by
            by_contra hn
            exact hg (subset_closure hn)
          simp [h0]
        · have h0 : f z.1 = 0 := by
            by_contra hn
            exact hf (subset_closure hn)
          simp [h0])⟩

@[simp] theorem ccTensor_apply (f g : C_c(X, ℝ)) (z : X × X) :
    ccTensor f g z = f z.1 * g z.2 := rfl

/-- Finite formal linear combinations of products. -/
abbrev ProductCoeffs (X : Type*) [TopologicalSpace X] :=
  (C_c(X, ℝ) × C_c(X, ℝ)) →₀ ℝ

/-- Evaluate a finitely supported coefficient family as a sum of separated functions. -/
noncomputable def productEval : ProductCoeffs X →ₗ[ℝ] C_c(X × X, ℝ) :=
  Finsupp.linearCombination ℝ (fun p => ccTensor p.1 p.2)

variable [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasureOnCompacts μ]

/-- Pair the factors of each separated function using the given L² operator. -/
noncomputable def productValue (J : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) :
    ProductCoeffs X →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ (fun p => inner ℝ (ccToL2 μ p.1) (J (ccToL2 μ p.2)))

/-- Positivity for finite sums of separated functions. The section at each
point of a countable dense set is nonnegative. Remove the countable union of
exceptional null sets, then use continuity in the first variable. -/
theorem productValue_nonneg [SecondCountableTopology X]
    (J : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (hJ : IsSubMarkovOperator μ J)
    (a : ProductCoeffs X) (ha : 0 ≤ productEval a) : 0 ≤ productValue μ J a := by
  classical
  let s := a.support
  let f := fun p : C_c(X, ℝ) × C_c(X, ℝ) => p.1
  let g := fun p : C_c(X, ℝ) × C_c(X, ℝ) => p.2
  let w := fun p => J (ccToL2 μ (g p))
  let sectionAt := fun x : X => ∑ p ∈ s, (a p * f p x) • g p
  have hsection (x : X) (y : X) : 0 ≤ sectionAt x y := by
    have h := (CompactlySupportedContinuousMap.le_def.mp ha) (x, y)
    simpa [sectionAt, productEval, Finsupp.linearCombination_apply, Finsupp.sum,
      s, f, g, CompactlySupportedContinuousMap.sum_apply, smul_eq_mul, mul_assoc] using h
  have hval (x : X) : ∀ᵐ y ∂μ, 0 ≤ ∑ p ∈ s, (a p * f p x) * w p y := by
    have hp := IsSubMarkovOperator.nonneg_cc μ hJ (sectionAt x) (hsection x)
    have he : J (ccToL2 μ (sectionAt x)) = ∑ p ∈ s, (a p * f p x) • w p := by
      change J (ccToL2Linear μ (sectionAt x)) = _
      simp only [sectionAt, map_sum, map_smul, ccToL2Linear_apply, w]
    rw [he] at hp
    have hsm (p : C_c(X, ℝ) × C_c(X, ℝ)) : ∀ᵐ y ∂μ,
        ((a p * f p x) • w p) y = (a p * f p x) * w p y :=
      Lp.coeFn_smul _ _
    have hsm' : ∀ᵐ y ∂μ, ∀ p : ↥s,
        ((a p.val * f p.val x) • w p.val) y = (a p.val * f p.val x) * w p.val y :=
      ae_all_iff.2 (fun p => hsm p.val)
    filter_upwards [hp, Lp.coeFn_fun_finsetSum s (fun p => (a p * f p x) • w p), hsm']
      with y hy hs hsm''
    rw [hs] at hy
    exact le_trans hy (le_of_eq (Finset.sum_congr rfl (fun p hp => hsm'' ⟨p, hp⟩)))
  obtain ⟨d, hdcount, hdense⟩ := TopologicalSpace.exists_countable_dense X
  let : Countable d := hdcount.to_subtype
  have hall : ∀ᵐ y ∂μ, ∀ x : d, 0 ≤ ∑ p ∈ s, (a p * f p (x : X)) * w p y :=
    ae_all_iff.2 (fun x => hval x)
  have hdiag : ∀ᵐ y ∂μ, 0 ≤ ∑ p ∈ s, (a p * f p y) * w p y := by
    filter_upwards [hall] with y hy
    let T : Set X := {x | 0 ≤ ∑ p ∈ s, (a p * f p x) * w p y}
    have ht : IsClosed T := by
      apply isClosed_le continuous_const
      exact continuous_finsetSum s (fun p _ =>
        (continuous_const.mul (f p).continuous).mul continuous_const)
    have hsub : d ⊆ T := fun x hx => hy ⟨x, hx⟩
    exact closure_minimal hsub ht (hdense y)
  have hrep : ∀ᵐ y ∂μ, ∀ p : ↥s, ccToL2 μ (f p.val) y = f p.val y :=
    ae_all_iff.2 (fun p => ccToL2_ae_eq μ (f p.val))
  have hnon : ∀ᵐ y ∂μ, 0 ≤ ∑ p ∈ s,
      a p * inner ℝ (ccToL2 μ (f p) y) (w p y) := by
    filter_upwards [hdiag, hrep] with y hy hr
    have he : (∑ p ∈ s, a p * inner ℝ (ccToL2 μ (f p) y) (w p y)) =
        ∑ p ∈ s, (a p * f p y) * w p y := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [hr ⟨p, hp⟩, Real.inner_apply]
      ring
    rwa [he]
  have he : productValue μ J a = ∫ y, ∑ p ∈ s,
      a p * inner ℝ (ccToL2 μ (f p) y) (w p y) ∂μ := by
    rw [integral_finsetSum s (fun p _ =>
      (L2.integrable_inner (ccToL2 μ (f p)) (w p)).const_mul (a p))]
    unfold productValue
    rw [Finsupp.linearCombination_apply]
    simp only [Finsupp.sum, smul_eq_mul, integral_const_mul, L2.inner_def, s, f, g, w]
  rw [he]
  exact integral_nonneg_of_ae hnon

/-- A general range-factorization lemma for positive functionals. -/
noncomputable def factorProductValue (J : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    [SecondCountableTopology X] (hJ : IsSubMarkovOperator μ J) :
    (productEval (X := X)).range →ₗ[ℝ] ℝ := by
  classical
  let A := productEval (X := X)
  let B := productValue μ J
  have hker (a : ProductCoeffs X) (ha : A a = 0) : B a = 0 := by
    have hp := productValue_nonneg μ J hJ a (show 0 ≤ A a by rw [ha])
    have hn := productValue_nonneg μ J hJ (-a) (show 0 ≤ A (-a) by rw [map_neg, ha, neg_zero])
    change 0 ≤ B a at hp
    change 0 ≤ B (-a) at hn
    rw [map_neg] at hn
    linarith
  let pre : A.range → ProductCoeffs X := fun x => Classical.choose x.property
  have hpre (x : A.range) : A (pre x) = x := Classical.choose_spec x.property
  have heq (a b : ProductCoeffs X) (h : A a = A b) : B a = B b := by
    have hz := hker (a - b) (by rw [map_sub, h, sub_self])
    rwa [map_sub, sub_eq_zero] at hz
  exact {
    toFun := fun x => B (pre x)
    map_add' := by
      intro x y
      rw [← map_add]
      apply heq
      rw [hpre, map_add, hpre, hpre]; rfl
    map_smul' := by
      intro c x
      change B (pre (c • x)) = c • B (pre x)
      rw [← map_smul]
      apply heq
      rw [hpre, map_smul, hpre]; rfl }

/-- Every representative of a finite sum gives the same functional value. -/
theorem factorProductValue_apply [SecondCountableTopology X]
    (J : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (hJ : IsSubMarkovOperator μ J)
    (a : ProductCoeffs X) :
    factorProductValue μ J hJ ((productEval (X := X)).rangeRestrict a) = productValue μ J a := by
  classical
  let A := productEval (X := X)
  let B := productValue μ J
  let x := A.rangeRestrict a
  let b := Classical.choose x.property
  have hb : A b = A a := Classical.choose_spec x.property
  have h0 : A (b - a) = 0 := by rw [map_sub, hb, sub_self]
  have hp := productValue_nonneg μ J hJ (b - a) (show 0 ≤ A (b - a) by rw [h0])
  have hn := productValue_nonneg μ J hJ (-(b - a))
    (show 0 ≤ A (-(b - a)) by rw [map_neg, h0, neg_zero])
  change 0 ≤ B (b - a) at hp
  change 0 ≤ B (-(b - a)) at hn
  rw [map_neg, map_sub] at hn
  rw [map_sub] at hp
  change B b = B a
  linarith

variable [LocallyCompactSpace X] [SecondCountableTopology X]

omit [MeasurableSpace X] [BorelSpace X] in
/-- The product range majorizes every compactly supported continuous function.
Use compact projections and Urysohn cutoffs. -/
theorem productEval_majorizes (h : C_c(X × X, ℝ)) :
    ∃ a : ProductCoeffs X, 0 ≤ productEval a + h := by
  classical
  let K := tsupport (h : X × X → ℝ)
  have hK : IsCompact K := h.hasCompactSupport.isCompact
  obtain ⟨f, hf, _, hfc, hfr⟩ := exists_continuous_one_zero_of_isCompact
    (hK.image continuous_fst) isClosed_empty (Set.disjoint_empty _)
  obtain ⟨g, hg, _, hgc, hgr⟩ := exists_continuous_one_zero_of_isCompact
    (hK.image continuous_snd) isClosed_empty (Set.disjoint_empty _)
  let f' : C_c(X, ℝ) := ⟨f, hfc⟩
  let g' : C_c(X, ℝ) := ⟨g, hgc⟩
  let M := ‖h.toBoundedContinuousFunction‖
  refine ⟨Finsupp.single (f', g') M, CompactlySupportedContinuousMap.le_def.mpr ?_⟩
  intro z
  change 0 ≤ (productEval (Finsupp.single (f', g') M) + h) z
  rw [show productEval (Finsupp.single (f', g') M) = M • ccTensor f' g' by
    simp [productEval]]
  change 0 ≤ M * (f z.1 * g z.2) + h z
  by_cases hz : z ∈ K
  · have hfz : f z.1 = 1 := hf ⟨z, hz, rfl⟩
    have hgz : g z.2 = 1 := hg ⟨z, hz, rfl⟩
    simp only [hfz, hgz, mul_one]
    have hb := BoundedContinuousFunction.norm_coe_le_norm h.toBoundedContinuousFunction z
    change ‖h z‖ ≤ M at hb
    rw [Real.norm_eq_abs] at hb
    linarith [(abs_le.mp hb).1]
  · have hzero : h z = 0 := by
      by_contra hn
      exact hz (subset_closure hn)
    rw [hzero, add_zero]
    exact mul_nonneg (norm_nonneg _) (mul_nonneg (hfr _).1 (hgr _).1)

/-- Apply mathlib's M. Riesz extension theorem to the product functional. -/
theorem exists_productFunctional (J : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hJ : IsSubMarkovOperator μ J) :
    ∃ Λ : C_c(X × X, ℝ) →ₚ[ℝ] ℝ,
      ∀ f g : C_c(X, ℝ), Λ (ccTensor f g) = inner ℝ (ccToL2 μ f) (J (ccToL2 μ g)) := by
  classical
  let A := productEval (X := X)
  let F : C_c(X × X, ℝ) →ₗ.[ℝ] ℝ := ⟨A.range, factorProductValue μ J hJ⟩
  -- The order on compactly supported continuous functions is pointwise.
  -- Supply the missing ordered scalar-action instance locally.
  let : PosSMulMono ℝ (C_c(X × X, ℝ)) := by
    apply PosSMulMono.of_smul_nonneg
    intro c hc b hb
    apply CompactlySupportedContinuousMap.le_def.mpr
    intro z
    have hbz := (CompactlySupportedContinuousMap.le_def.mp hb) z
    change 0 ≤ b z at hbz
    change 0 ≤ c * b z
    exact mul_nonneg hc hbz
  let cone := PointedCone.positive ℝ (C_c(X × X, ℝ))
  have hcone (u : C_c(X × X, ℝ)) : u ∈ cone ↔ 0 ≤ u :=
    PointedCone.mem_positive ℝ (C_c(X × X, ℝ))
  have hp : ∀ x : F.domain, (x : C_c(X × X, ℝ)) ∈ cone → 0 ≤ F x := by
    intro x hx
    obtain ⟨a, ha⟩ := x.property
    have hax : A.rangeRestrict a = x := Subtype.ext ha
    change 0 ≤ factorProductValue μ J hJ x
    rw [← hax, factorProductValue_apply]
    apply productValue_nonneg μ J hJ a
    change 0 ≤ A a
    rw [ha]
    exact (hcone _).mp hx
  have hd : ∀ y : C_c(X × X, ℝ), ∃ x : F.domain, (x : C_c(X × X, ℝ)) + y ∈ cone := by
    intro y
    obtain ⟨a, ha⟩ := productEval_majorizes y
    exact ⟨A.rangeRestrict a, (hcone _).mpr ha⟩
  obtain ⟨L, hL, hpos⟩ := riesz_extension cone F hp hd
  let Λ : C_c(X × X, ℝ) →ₚ[ℝ] ℝ := {
    toLinearMap := L
    monotone' := by
      intro u v huv
      have h := hpos (v - u) ((hcone _).mpr (sub_nonneg.mpr huv))
      rw [map_sub] at h
      exact sub_nonneg.mp h }
  refine ⟨Λ, fun f g => ?_⟩
  let a : ProductCoeffs X := Finsupp.single (f, g) 1
  have ha : A a = ccTensor f g := by simp [a, A, productEval]
  change L (ccTensor f g) = _
  rw [← ha]
  calc
    L (A a) = F (A.rangeRestrict a) := hL (A.rangeRestrict a)
    _ = productValue μ J a := factorProductValue_apply μ J hJ a
    _ = _ := by simp [a, productValue]

end DirichletForms
