/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173StaticEq30CenteredProfile
public import LeanPool.C173.C173StaticEq30ObservedDensity
public import LeanPool.C173.C173StaticEq30SquaredHellinger
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The stationary density and Hellinger results of Eqs. (27)–(30). The graph Gibbs
pushforwards give the scalar likelihood, centered Hermite profile, and unhalved
squared Hellinger integral for observation at time zero. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace C173.StaticEq30

open Call38 (PairGraph Site pairStiffness)
open RootDensity (initialBright)
open SpringProfile (staticFactor staticH2Weight staticH4Weight staticHermiteContrast
  physical_static_contrast_sq)

/-- Physical common harmonic law of the unweighted scalar observation. -/
def staticReference (α T : ℝ) : Measure ℝ :=
  gaussianReal 0 (Real.toNNReal (16 * T/α))

/-- Actual stationary quartic Gibbs pushforward at the scalar readout. -/
def actualStaticObservedLaw (G : PairGraph) (α κ T u : ℝ) : Measure ℝ :=
  (gibbsMeasure (fun _ ↦ u) 0 (pairStiffness G α κ) T).map
    (initialBright : (Site → ℝ) → ℝ)

/-- Its Radon–Nikodym derivative for right physical coupling is the
exact scalar Gibbs quotient, not a polynomial approximation. -/
theorem actual_static_rnDeriv (G : PairGraph) {α κ T u : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) (hu : 0 ≤ u) :
    (actualStaticObservedLaw G α κ T u).rnDeriv (staticReference α T) =ᵐ[staticReference α T]
      fun y ↦ ENNReal.ofReal (exactStaticScalarRatio G α κ T u y) := by
  let Q := staticReference α T
  let f (y : ℝ) := ENNReal.ofReal (exactStaticScalarRatio G α κ T u y)
  have hQ : observedReference G α κ T = Q := observedReference_eq_gaussian G hα hκ hT
  have hL : actualStaticObservedLaw G α κ T u = Q.withDensity f := by
    have h := scalarDensity_exact G hα hκ hT hu
    rw [hQ] at h
    exact h
  let _ : IsProbabilityMeasure Q := by
    change IsProbabilityMeasure (gaussianReal 0 (Real.toNNReal (16 * T/α)))
    infer_instance
  have hf : Measurable f :=
    ENNReal.continuous_ofReal.measurable.comp (normalized_scalar_quotient_measurable G α κ T u)
  change (actualStaticObservedLaw G α κ T u).rnDeriv Q =ᵐ[Q] f
  rw [hL]
  filter_upwards [Measure.rnDeriv_withDensity_left (μ := Q) (ν := Q)
    hf.aemeasurable (Eventually.of_forall fun _ ↦ ENNReal.ofReal_ne_top),
    Measure.rnDeriv_self Q] with y hy hyQ
  rw [hy, hyQ, mul_one]

/-- Manuscript squared Hellinger divergence with no extra factor of 1/2,
using Radon–Nikodym derivatives in a common dominating measure. -/
def squaredHellingerAgainst (ν P Q : Measure ℝ) : ℝ :=
  ∫ y, (Real.sqrt ((P.rnDeriv ν y).toReal) - Real.sqrt ((Q.rnDeriv ν y).toReal)) ^ 2 ∂ν

/-- The manuscript Hellinger integrand is literally that of the two actual
Gibbs scalar laws, dominated by their common harmonic reference. -/
theorem actual_static_hellinger_eq_integral {α κ T u : ℝ} (hα : 0 < α)
    (hκ : 0 ≤ κ) (hT : 0 < T) (hu : 0 ≤ u) :
    squaredHellingerAgainst (staticReference α T)
      (actualStaticObservedLaw .rook α κ T u) (actualStaticObservedLaw .shrikhande α κ T u) =
      ∫ y, (Real.sqrt (exactStaticScalarRatio .rook α κ T u y) -
        Real.sqrt (exactStaticScalarRatio .shrikhande α κ T u y)) ^ 2 ∂staticReference α T := by
  unfold squaredHellingerAgainst
  apply integral_congr_ae
  filter_upwards [actual_static_rnDeriv .rook hα hκ hT hu,
    actual_static_rnDeriv .shrikhande hα hκ hT hu] with y hr hs
  rw [hr, hs,
    ENNReal.toReal_ofReal (show 0 ≤ exactStaticScalarRatio .rook α κ T u y from
      normalized_scalar_quotient_nonneg .rook α κ T u y),
    ENNReal.toReal_ofReal (show 0 ≤ exactStaticScalarRatio .shrikhande α κ T u y from
      normalized_scalar_quotient_nonneg .shrikhande α κ T u y)]

/-- The native centered profile is exactly the physical Hermite combination. -/
theorem native_centered_fourth_eq_profile {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) :
    nativeCenteredFourth α κ T = fun y ↦
      (T/α ^ 2) ^ 4 * staticHermiteContrast (κ/α) (standardObservation α T y) := by
  funext y
  exact centeredFourthContrast_eq_hermite hα hκ hT

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']

/-- The density expansion of Eqs. (27)–(28) relative to the common harmonic
measure, in the exact manuscript coordinate ε = u T / α². The graph
likelihoods are representatives of the actual Radon–Nikodym derivatives. -/
theorem actual_static_density_eq30 {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (pairStiffness .rook α κ) 0 0 T)
    (S : GibbsQuarticPath P' (pairStiffness .shrikhande α κ) 0 0 T)
    (hiR : R.InitialNoiseIndependent) (hiS : S.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ u : ℝ, 0 < u → u ≤ δ →
      let Q := staticReference α T
      let ε := u * T/α ^ 2
      let f := fun y ↦ ((actualStaticObservedLaw .rook α κ T u).rnDeriv Q y).toReal -
        ((actualStaticObservedLaw .shrikhande α κ T u).rnDeriv Q y).toReal -
        ε ^ 4 * staticHermiteContrast (κ/α) (standardObservation α T y)
      MemLp f 2 Q ∧ eLpNorm f 2 Q ≤ ENNReal.ofReal (C * ε ^ 5) := by
  let Q := staticReference α T
  let c := T/α ^ 2
  have hc : 0 < c := by unfold c; positivity
  have hF := native_centered_fourth_eq_profile hα hκ hT
  obtain ⟨δ, B, hδ, hB, h⟩ := native_normalized_static_contrast_l2_error
    hα hκ hT R S hiR hiS hH
  refine ⟨δ, B/c ^ 5, hδ, by positivity, ?_⟩
  intro u hu hU
  have heps : u * T/α ^ 2 = u * c := mul_div_assoc _ _ _
  let Rn := exactStaticScalarRatio .rook α κ T u
  let Sn := exactStaticScalarRatio .shrikhande α κ T u
  let f (y : ℝ) := (u ^ 4)⁻¹ * (Rn y-Sn y)-nativeCenteredFourth α κ T y
  let e (y : ℝ) := ((actualStaticObservedLaw .rook α κ T u).rnDeriv Q y).toReal -
    ((actualStaticObservedLaw .shrikhande α κ T u).rnDeriv Q y).toReal -
    (u * T/α ^ 2) ^ 4 * staticHermiteContrast (κ/α) (standardObservation α T y)
  have hErr : MemLp f 2 Q ∧ eLpNorm f 2 Q ≤ ENNReal.ofReal (B * u) := h u hu hU
  have he : e =ᵐ[Q] (u ^ 4) • f := by
    filter_upwards [actual_static_rnDeriv .rook hα hκ hT hu.le,
      actual_static_rnDeriv .shrikhande hα hκ hT hu.le] with y hyR hyS
    change e y = u ^ 4 * f y
    unfold e f
    rw [hyR, hyS,
      ENNReal.toReal_ofReal (show 0 ≤ exactStaticScalarRatio .rook α κ T u y from
      normalized_scalar_quotient_nonneg .rook α κ T u y),
      ENNReal.toReal_ofReal (show 0 ≤ exactStaticScalarRatio .shrikhande α κ T u y from
      normalized_scalar_quotient_nonneg .shrikhande α κ T u y), hF]
    rw [heps]
    change Rn y-Sn y-(u * c) ^ 4 * staticHermiteContrast (κ/α) (standardObservation α T y) =
      u ^ 4 * ((u ^ 4)⁻¹ * (Rn y-Sn y)-c ^ 4 * staticHermiteContrast (κ/α)
        (standardObservation α T y))
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hu.ne'), one_mul, mul_pow]
    ring
  have hbound : eLpNorm e 2 Q ≤ ENNReal.ofReal ((B/c ^ 5) * (u * T/α ^ 2) ^ 5) := by
    rw [eLpNorm_congr_ae he, eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hu.le _)]
    calc
      _ ≤ ENNReal.ofReal (u ^ 4) * ENNReal.ofReal (B * u) := mul_le_mul' le_rfl hErr.2
      _ = _ := by
        rw [← ENNReal.ofReal_mul (pow_nonneg hu.le _)]
        congr 1
        rw [heps]
        field_simp [hc.ne']
  have hErr : MemLp e 2 Q := by
    rw [memLp_iff_eLpNorm_of_pos (by norm_num : (0 : ℝ≥0∞) < 2)]
    exact hbound.trans_lt ENNReal.ofReal_lt_top
  exact ⟨hErr, hbound⟩

/-- At fixed positive spring, Eqs. (27)–(28) and the square-root expansion of Appendix B
give the stationary Hellinger coefficient as the squared Hermite-profile norm divided by four. -/
theorem actual_static_hellinger_profile_limit {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 < κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (pairStiffness .rook α κ) 0 0 T)
    (S : GibbsQuarticPath P' (pairStiffness .shrikhande α κ) 0 0 T)
    (hiR : R.InitialNoiseIndependent) (hiS : S.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) :
    Tendsto (fun u ↦ squaredHellingerAgainst (staticReference α T)
      (actualStaticObservedLaw .rook α κ T u) (actualStaticObservedLaw .shrikhande α κ T u) / u ^ 8)
      (𝓝[Set.Ioi (0 : ℝ)] 0)
      (𝓝 (((T/α ^ 2) ^ 8 * (2 * staticH2Weight (κ/α) ^ 2 + 24 * staticH4Weight (κ/α) ^ 2))/4)) := by
  let Q := staticReference α T
  have hp : (∫ y, (nativeCenteredFourth α κ T y) ^ 2 ∂Q) =
      (T/α ^ 2) ^ 8 * (2 * staticH2Weight (κ/α) ^ 2 + 24 * staticH4Weight (κ/α) ^ 2) := by
    rw [native_centered_fourth_eq_profile hα hκ.le hT]
    exact (physical_static_contrast_sq (standardObservation_hasLaw hα hT) hα hκ hT).1
  have hm := native_static_squared_hellinger_limit hα hκ.le hT R S hiR hiS hH
  change Tendsto _ _ (𝓝 ((∫ y, (nativeCenteredFourth α κ T y) ^ 2 ∂Q)/4)) at hm
  rw [hp] at hm
  apply hm.congr'
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with u hu
  have hu' : 0 < u := hu
  rw [actual_static_hellinger_eq_integral hα hκ.le hT hu'.le]
  rfl

/-- The unit-parameter Hermite profile in the physical coordinate of Eq. (29). -/
theorem actual_static_unit_profile (y : ℝ) :
    nativeCenteredFourth 1 1 1 y =
      (8/307546875 : ℝ) * ((y/4) ^ 2-1) +
        (1/205031250 : ℝ) * ((y/4) ^ 4-6 * (y/4) ^ 2 + 3) := by
  rw [native_centered_fourth_eq_profile (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 1)]
  have hs : Real.sqrt (16 : ℝ) = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
  norm_num [standardObservation, staticHermiteContrast, staticH2Weight, staticH4Weight,
    staticFactor, hs]

/-- The frozen numerical unit-parameter Hellinger limit in Eq. (30), for
the Radon–Nikodym Hellinger of the actual stationary observed laws. -/
theorem actual_static_unit_hellinger_eq30
    (R : GibbsQuarticPath P (pairStiffness .rook 1 1) 0 0 1)
    (S : GibbsQuarticPath P' (pairStiffness .shrikhande 1 1) 0 0 1)
    (hiR : R.InitialNoiseIndependent) (hiS : S.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) :
    Tendsto (fun u ↦ squaredHellingerAgainst (staticReference 1 1)
      (actualStaticObservedLaw .rook 1 1 1 u) (actualStaticObservedLaw .shrikhande 1 1 1 u) / u ^ 8)
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (91/189170160644531250 : ℝ)) := by
  have h := actual_static_hellinger_profile_limit (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1) R S hiR hiS hH
  norm_num [staticH2Weight, staticH4Weight, staticFactor] at h
  exact h

end C173.StaticEq30
