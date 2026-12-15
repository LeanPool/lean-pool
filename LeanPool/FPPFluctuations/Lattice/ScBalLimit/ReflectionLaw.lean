/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ScBalLimit.Reflection
public import LeanPool.FPPFluctuations.Lattice.ScBalLimit.Mean
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Metrizable.ContinuousMap

/-! Rotating the strip and its center variables in the limiting law. -/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Field" => C(Plane, ℝ)
local notation "diag" => (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + EuclideanSpace.single 1 1)

/-- The continuous affine reflection obtained by translating the linear reflection along the
diagonal. -/
@[expose] noncomputable def scBalLimitAffineReflect (s : ℝ) : C(Plane, Plane) :=
  ⟨fun z => scBalLimitReflect z + s • diag, sc_bal_limit_reflect_continuous.add continuous_const⟩

/-- Pull back the field by the affine reflection. -/
@[expose] noncomputable def scBalLimitReflectField (s : ℝ) (f : Field) : Field :=
  f.comp (scBalLimitAffineReflect s)

theorem sc_bal_limit_reflectField_continuous : Continuous (fun p : Field × ℝ =>
    scBalLimitReflectField p.2 p.1) := by
  have ha : Continuous scBalLimitAffineReflect :=
    ContinuousMap.continuous_of_continuous_uncurry _ (by
      change Continuous (fun p : ℝ × Plane => scBalLimitReflect p.2 + p.1 • (diag : Plane))
      exact (sc_bal_limit_reflect_continuous.comp continuous_snd).add
        (continuous_fst.smul continuous_const))
  exact ContinuousMap.continuous_comp'.comp ((ha.comp continuous_snd).prodMk continuous_fst)

theorem sc_bal_limit_reflectField_zero_continuous : Continuous (scBalLimitReflectField 0) :=
  sc_bal_limit_reflectField_continuous.comp (continuous_id.prodMk continuous_const)

/-- The coordinate reflection as a continuous real-linear map. -/
@[expose] noncomputable def scBalLimitLinearReflect : Plane →L[ℝ] Plane where
  toFun := scBalLimitReflect
  map_add' x y := by
    ext i
    fin_cases i <;> simp [sc_bal_limit_reflect_zero, sc_bal_limit_reflect_one, PiLp.add_apply,
      add_comm]
  map_smul' a x := by
    ext i
    fin_cases i <;>
      simp [sc_bal_limit_reflect_zero, sc_bal_limit_reflect_one, PiLp.smul_apply, mul_neg]
  cont := sc_bal_limit_reflect_continuous

theorem sc_bal_limit_reflect_involutive : Function.Involutive scBalLimitReflect := by
  intro z
  ext i
  fin_cases i <;> simp [sc_bal_limit_reflect_zero, sc_bal_limit_reflect_one]

theorem sc_bal_limit_reflected_fderiv (f : Field) (z : Plane)
    (hf : DifferentiableAt ℝ (f : Plane → ℝ) z) :
    let g := scBalLimitReflectField 0 f
    DifferentiableAt ℝ (g : Plane → ℝ) (scBalLimitReflect z) ∧
    ∀ i : Fin 2, -fderiv ℝ (g : Plane → ℝ) (scBalLimitReflect z) (EuclideanSpace.single i 1) =
      fderiv ℝ (f : Plane → ℝ) z (EuclideanSpace.single (1 - i) 1) := by
  let R := scBalLimitLinearReflect
  have hpoint : R (scBalLimitReflect z) = z := sc_bal_limit_reflect_involutive z
  have houter : HasFDerivAt (f : Plane → ℝ) (fderiv ℝ (f : Plane → ℝ) z)
      (R (scBalLimitReflect z)) := hpoint.symm ▸ hf.hasFDerivAt
  have hder := houter.comp (scBalLimitReflect z) R.hasFDerivAt
  have hg : (scBalLimitReflectField 0 f : Plane → ℝ) = (f : Plane → ℝ) ∘ R := by
    funext x
    change f (scBalLimitReflect x + (0 : ℝ) • diag) = f (scBalLimitReflect x)
    rw [zero_smul, add_zero]
  dsimp only
  rw [hg]
  refine ⟨hder.differentiableAt, fun i => ?_⟩
  rw [hder.fderiv, ContinuousLinearMap.comp_apply]
  have hi : R (EuclideanSpace.single i 1) = -(EuclideanSpace.single (1 - i) 1) := by
    change scBalLimitReflect (EuclideanSpace.single i 1) = _
    ext k
    fin_cases i <;> fin_cases k <;>
      norm_num [sc_bal_limit_reflect_zero, sc_bal_limit_reflect_one, PiLp.neg_apply,
        PiLp.single_apply]
  rw [hi, map_neg, neg_neg]

theorem sc_bal_limit_reflected_axis_bound (f : Field) (L : ℝ)
    (h : ∀ x y : Plane, |f x - f y| ≤ L * (|x 0 - y 0| + |x 1 - y 1|)) :
    ∀ x y : Plane, |scBalLimitReflectField 0 f x - scBalLimitReflectField 0 f y| ≤
      L * (|x 0 - y 0| + |x 1 - y 1|) := by
  intro x y
  change |f (scBalLimitReflect x + (0 : ℝ) • diag) -
    f (scBalLimitReflect y + (0 : ℝ) • diag)| ≤ _
  rw [zero_smul, add_zero, add_zero]
  simpa only [sc_bal_limit_reflect_zero, sc_bal_limit_reflect_one, neg_sub_neg,
    abs_sub_comm (y 1), abs_sub_comm (y 0), add_comm (|x 1 - y 1|)] using
    h (scBalLimitReflect x) (scBalLimitReflect y)

theorem sc_bal_limit_reflected_law
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (c : ℕ → ScStripFrame) (μ : PtNorm 1) (N : ℕ → ℕ) (mode : ScPenaltyChoice) (lam : ℝ)
    (m : ℕ → ℤ) (s : ℕ → ℝ)
    (hs : ∀ j, s j = ((m j : ℝ) - (c j).t * N j) / (c j).width μ)
    (hs₀ : Tendsto s atTop (𝓝 0))
    (U : ℕ → Config 1 → Field) (hU : ∀ j, Measurable (U j))
    (hrep : ∀ᶠ j in atTop, ∀ᵐ ω ∂P, ∀ z,
      (c j).penalized μ 0 (N j) ((c j).penalty μ mode lam) ω z = (U j ω z : EReal))
    (Λ : ProbabilityMeasure Field)
    (hlim : Tendsto (fun j => ProbabilityMeasure.map (⟨P, inferInstance⟩ :
      ProbabilityMeasure (Config 1)) (U j)) atTop (𝓝 Λ)) :
    Tendsto (fun j => ProbabilityMeasure.map (⟨P, inferInstance⟩ :
      ProbabilityMeasure (Config 1)) (U j)) atTop (𝓝 (Λ.map (scBalLimitReflectField 0))) := by
  let V (j : ℕ) (ω : Config 1) := scBalLimitReflectField (s j) (U j ω)
  let law (j : ℕ) := ProbabilityMeasure.map (⟨P, inferInstance⟩ :
    ProbabilityMeasure (Config 1)) (U j)
  let A (p : Field × ℝ) := scBalLimitReflectField p.2 p.1
  have hA : Continuous A := sc_bal_limit_reflectField_continuous
  have hcont (r : ℝ) : Continuous (scBalLimitReflectField r) :=
    hA.comp (continuous_id.prodMk continuous_const)
  have hVlaw : ∀ᶠ j in atTop, ProbabilityMeasure.map (⟨P, inferInstance⟩ :
      ProbabilityMeasure (Config 1)) (V j) = law j := by
    filter_upwards [hrep] with j hj
    let τ := transport (scBalLimitRotate (N j) (m j))
    have hτ : MeasurePreserving τ P P := IsIIDWeights.measurePreserving_transport hP _
    have hV : ∀ᵐ ω ∂P, ∀ z,
        (c j).penalized μ 0 (N j) ((c j).penalty μ mode lam) (τ ω) z = (V j ω z : EReal) := by
      filter_upwards [hj] with ω hω z
      rw [sc_bal_limit_penalized_rotate, ← hs, hω]
      rfl
    have htransport : V j =ᵐ[P] U j ∘ τ := by
      filter_upwards [hV, hτ.quasiMeasurePreserving.ae hj] with ω h₁ h₂
      ext z
      exact EReal.coe_eq_coe_iff.mp ((h₁ z).symm.trans (h₂ z))
    apply Subtype.ext
    change Measure.map (V j) P = Measure.map (U j) P
    rw [Measure.map_congr htransport, ← Measure.map_map (hU j) hτ.measurable, hτ.map_eq]
  have hVlim : Tendsto (fun j => ProbabilityMeasure.map (⟨P, inferInstance⟩ :
      ProbabilityMeasure (Config 1)) (V j)) atTop (𝓝 (Λ.map (scBalLimitReflectField 0))) := by
    have hh := (ProbabilityMeasure.continuous_prod.tendsto (Λ, diracProba (0 : ℝ))).comp
      (hlim.prodMk_nhds ((continuous_diracProba.tendsto (0 : ℝ)).comp hs₀))
    have he (ν : ProbabilityMeasure Field) (r : ℝ) :
        (ν.prod (diracProba r)).map A = ν.map (scBalLimitReflectField r) := by
      apply Subtype.ext
      change Measure.map A ((ν : Measure Field).prod (Measure.dirac r)) =
        Measure.map (scBalLimitReflectField r) (ν : Measure Field)
      rw [Measure.prod_dirac, Measure.map_map hA.measurable measurable_prodMk_right]
      rfl
    have hm := ((ProbabilityMeasure.continuous_map hA).tendsto _).comp hh
    change Tendsto (fun j => ((law j).prod (diracProba (s j))).map A) atTop
      (𝓝 ((Λ.prod (diracProba 0)).map A)) at hm
    simp_rw [he] at hm
    refine hm.congr' (.of_forall fun j => ?_)
    apply Subtype.ext
    exact Measure.map_map (hcont _).measurable (hU j)
  exact hVlim.congr' hVlaw

end FPPLattice
