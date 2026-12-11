/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173StaticEq30ScalarQuotient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Literal finite normalized donor contrast for the two static Gibbs laws.
The normalizing donors are actual harmonic averages, not formal series. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal BigOperators ProbabilityTheory

namespace C173.StaticEq30

open Call38 (PairGraph Site pairStiffness)
open RootDensity (initialBright)

/-- Fourth Call 36 donor integrated by the actual shifted observation kernel. -/
def fourthObservedDonor (G : PairGraph) (α κ T u y : ℝ) : ℝ :=
  ∫ x, Call36.staticDonorJet T u x ∂scalarKernel G α κ T y

/-- Harmonic mean of the actual fourth numerator contrast. -/
def fourthContrastMean (α κ T : ℝ) : ℝ :=
  ∫ y, fourthRawContrast α κ T y ∂gaussianReal 0 (Real.toNNReal (16 * T/α))

private theorem stiffness_posDef (G : PairGraph) {α κ : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) : (pairStiffness G α κ).PosDef := by
  rw [pairStiffness_eq_harmonicGraphMatrix]
  exact RootDensity.harmonicGraphMatrix_posDef (pairSimpleGraph G) hα hκ

private theorem power_integrable (G : PairGraph) {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) (n : ℕ) :
    Integrable (fun x : Site → ℝ ↦ (Call36.staticQuartic T x) ^ n)
      (initialReference G α κ T) := by
  change Integrable (fun x : Site → ℝ ↦ (Call36.staticQuartic T x) ^ n)
    (gibbsMeasure 0 0 (pairStiffness G α κ) T)
  let _ : IsProbabilityMeasure (gibbsMeasure 0 0 (pairStiffness G α κ) T) :=
    initial_reference_isProbability G hα hκ hT
  have hp (x : Site → ℝ) : 0 ≤ Call36.staticQuartic T x := by
    unfold Call36.staticQuartic
    positivity
  by_cases hn : n = 0
  · subst n
    simp
  · have h := Call36.staticQuartic_memLp _ (stiffness_posDef G hα hκ) hT n hn
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hp _)] using h.integrable_norm_pow hn

private theorem kernel_comp (G : PairGraph) {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) :
    scalarKernel G α κ T ∘ₘ observedReference G α κ T = initialReference G α κ T := by
  let Q := initialReference G α κ T
  let B : (Site → ℝ) → ℝ := initialBright
  let _ : IsProbabilityMeasure Q := initial_reference_isProbability G hα hκ hT
  have hb : Measurable B := by unfold B initialBright; fun_prop
  have hk : condDistrib id B Q =ᵐ[Q.map B] scalarKernel G α κ T :=
    scalarKernel_condDistrib G hα hκ hT
  change scalarKernel G α κ T ∘ₘ (Q.map B) = Q
  calc
    _ = condDistrib id B Q ∘ₘ (Q.map B) := Measure.comp_congr hk.symm
    _ = Q.map id := condDistrib_comp_map hb.aemeasurable measurable_id.aemeasurable
    _ = Q := Measure.map_id

private theorem physicalDonorTerms (T u : ℝ) (x : Site → ℝ) :
    Call36.staticDonorJet T u x =
      ∑ n ∈ Finset.range 5, u ^ n * (((-1 : ℝ) ^ n / (n.factorial : ℝ)) *
        (Call36.staticQuartic T x) ^ n) := by
  norm_num [Call36.staticDonorJet, Call36.fourthExpPolynomial, Finset.sum_range_succ, Nat.factorial]
  ring

/-- The scalar donor is the actual finite sum of the conditional Gibbs jets
on the correct harmonic conull set. Coupling imposes no sign here. -/
theorem fourthObservedDonor_eq_sum (G : PairGraph) {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) (u : ℝ) :
    ∀ᵐ y ∂observedReference G α κ T, fourthObservedDonor G α κ T u y =
      ∑ n ∈ Finset.range 5, u ^ n * numeratorJet G α κ T y n := by
  have hi (n : ℕ) :
      ∀ᵐ y ∂observedReference G α κ T,
        Integrable (fun x ↦ (Call36.staticQuartic T x) ^ n) (scalarKernel G α κ T y) := by
    apply Measure.ae_integrable_of_integrable_comp
    rw [kernel_comp G hα hκ hT]
    exact power_integrable G hα hκ hT n
  have hAll := (Finset.eventually_all (Finset.range 5)).2 (fun n _ ↦ hi n)
  filter_upwards [hAll] with y hy
  change (∫ x, Call36.staticDonorJet T u x ∂scalarKernel G α κ T y) = _
  simp_rw [physicalDonorTerms T u]
  rw [integral_finsetSum (Finset.range 5) (fun n hn ↦ ((hy n hn).const_mul _).const_mul _)]
  apply Finset.sum_congr rfl
  intro n _
  rw [integral_const_mul, integral_const_mul]
  rfl

/-- The scalar normalizing donor is the actual finite sum of the spatial
Taylor coefficients, with the original graph law in each coefficient. -/
theorem fourthSpatialDonor_eq_sum (G : PairGraph) {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) (u : ℝ) :
    fourthSpatialDonor G α κ T u =
      ∑ n ∈ Finset.range 5, u ^ n * denominatorJet G α κ T n := by
  change (∫ x, Call36.staticDonorJet T u x ∂initialReference G α κ T) = _
  simp_rw [physicalDonorTerms T u]
  rw [integral_finsetSum (Finset.range 5)
    (fun n _ ↦ ((power_integrable G hα hκ hT n).const_mul _).const_mul _)]
  apply Finset.sum_congr rfl
  intro n _
  rw [integral_const_mul, integral_const_mul]
  rfl

private theorem finite_four_diff (u : ℝ) (N M : ℕ → ℝ)
    (h : ∀ n < 4, N n = M n) :
    (∑ n ∈ Finset.range 5, u ^ n * N n) -
      (∑ n ∈ Finset.range 5, u ^ n * M n) = u ^ 4 * (N 4-M 4) := by
  have h₄ : (∑ n ∈ Finset.range 4, u ^ n * N n) =
      ∑ n ∈ Finset.range 4, u ^ n * M n := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [h n (Finset.mem_range.1 hn)]
  rw [Finset.sum_range_succ (fun n ↦ u ^ n * N n) 4,
    Finset.sum_range_succ (fun n ↦ u ^ n * M n) 4, h₄]
  ring

private theorem den_coeff_contrast {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (hLower : ∀ y n, n < 4 →
      numeratorJet .rook α κ T y n = numeratorJet .shrikhande α κ T y n)
    (hFourth : ∀ y, numeratorJet .rook α κ T y 4 - numeratorJet .shrikhande α κ T y 4 =
      fourthRawContrast α κ T y) :
    (∀ n < 4, denominatorJet .rook α κ T n = denominatorJet .shrikhande α κ T n) ∧
      denominatorJet .rook α κ T 4 - denominatorJet .shrikhande α κ T 4 =
        fourthContrastMean α κ T := by
  let Q := gaussianReal 0 (Real.toNNReal (16 * T/α))
  have hr : observedReference .rook α κ T = Q := observedReference_eq_gaussian .rook hα hκ hT
  have hs : observedReference .shrikhande α κ T = Q := observedReference_eq_gaussian
    .shrikhande hα hκ hT
  have hR n := denominatorJet_integral_numeratorJet .rook hα hκ hT n
  have hS n := denominatorJet_integral_numeratorJet .shrikhande hα hκ hT n
  constructor
  · intro n hn
    rw [(hR n).2, (hS n).2, hr, hs]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ hLower y n hn)
  · have hRI : Integrable (fun y ↦ numeratorJet .rook α κ T y 4) Q := by
      rw [← hr]
      exact (hR 4).1
    have hSI : Integrable (fun y ↦ numeratorJet .shrikhande α κ T y 4) Q := by
      rw [← hs]
      exact (hS 4).1
    change denominatorJet .rook α κ T 4 - denominatorJet .shrikhande α κ T 4 =
      ∫ y, fourthRawContrast α κ T y ∂Q
    rw [(hR 4).2, (hS 4).2, hr, hs, ← integral_sub hRI hSI]
    exact integral_congr_ae (Eventually.of_forall hFourth)

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']

/-- The exact finite polynomial donor differences: both original quartic
kernels and both original Gibbs spatial normalizers remain in place. -/
theorem native_fourth_donor_contrasts {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (pairStiffness .rook α κ) 0 0 T)
    (S : GibbsQuarticPath P' (pairStiffness .shrikhande α κ) 0 0 T)
    (hiR : R.InitialNoiseIndependent) (hiS : S.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) (u : ℝ) :
    let Q := gaussianReal 0 (Real.toNNReal (16 * T/α))
    (∀ᵐ y ∂Q, fourthObservedDonor .rook α κ T u y -
        fourthObservedDonor .shrikhande α κ T u y = u ^ 4 * fourthRawContrast α κ T y) ∧
      fourthSpatialDonor .rook α κ T u - fourthSpatialDonor .shrikhande α κ T u =
        u ^ 4 * fourthContrastMean α κ T := by
  have hN := native_scalar_numerator_contrast (stiffness_posDef .rook hα hκ)
    (stiffness_posDef .shrikhande hα hκ) hα hκ hT R S hiR hiS hH
  obtain ⟨hL, hF⟩ := den_coeff_contrast hα hκ hT (fun y ↦ (hN y).1) (fun y ↦ (hN y).2)
  have hr := fourthObservedDonor_eq_sum .rook hα hκ hT u
  have hs := fourthObservedDonor_eq_sum .shrikhande hα hκ hT u
  rw [observedReference_eq_gaussian .rook hα hκ hT] at hr
  rw [observedReference_eq_gaussian .shrikhande hα hκ hT] at hs
  constructor
  · filter_upwards [hr, hs] with y hyr hys
    rw [hyr, hys, finite_four_diff _ _ _ (hN y).1, (hN y).2]
  · rw [fourthSpatialDonor_eq_sum .rook hα hκ hT,
      fourthSpatialDonor_eq_sum .shrikhande hα hκ hT, finite_four_diff _ _ _ hL, hF]

/-- Exact centered rational contrast on an actual right chart. The finite
donors are divided by their graph-dependent harmonic averages. -/
theorem native_centered_donor_quotient {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (pairStiffness .rook α κ) 0 0 T)
    (S : GibbsQuarticPath P' (pairStiffness .shrikhande α κ) 0 0 T)
    (hiR : R.InitialNoiseIndependent) (hiS : S.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : ℝ, 0 ≤ u → u ≤ δ →
      let Q := gaussianReal 0 (Real.toNNReal (16 * T/α))
      let dR := fourthSpatialDonor .rook α κ T u
      let dS := fourthSpatialDonor .shrikhande α κ T u
      let H0 := fourthContrastMean α κ T
      ∀ᵐ y ∂Q,
        let rR := fourthObservedDonor .rook α κ T u y / dR
        let rS := fourthObservedDonor .shrikhande α κ T u y / dS
        rR-rS-u ^ 4 * (fourthRawContrast α κ T y-H0) =
          (u ^ 4/dR) * ((1-dR) * (fourthRawContrast α κ T y-H0) + (1-rS) * H0) := by
  obtain ⟨δR, hδR, hR⟩ := static_gibbs_donor_chart .rook hα hκ hT
  obtain ⟨δS, hδS, hS⟩ := static_gibbs_donor_chart .shrikhande hα hκ hT
  refine ⟨min δR δS, lt_min hδR hδS, ?_⟩
  intro u hu hδ
  obtain ⟨hJ, hd⟩ := native_fourth_donor_contrasts hα hκ hT R S hiR hiS hH u
  have hpR : 0 < fourthSpatialDonor .rook α κ T u :=
    (by norm_num : (0 : ℝ) < 1/2).trans_le (hR u hu (hδ.trans (min_le_left _ _))).2
  have hpS : 0 < fourthSpatialDonor .shrikhande α κ T u :=
    (by norm_num : (0 : ℝ) < 1/2).trans_le (hS u hu (hδ.trans (min_le_right _ _))).2
  dsimp only
  filter_upwards [hJ] with y hy
  let jR := fourthObservedDonor .rook α κ T u y
  let jS := fourthObservedDonor .shrikhande α κ T u y
  let dR := fourthSpatialDonor .rook α κ T u
  let dS := fourthSpatialDonor .shrikhande α κ T u
  let q := fourthRawContrast α κ T y
  let q0 := fourthContrastMean α κ T
  change jR-jS = u ^ 4 * q at hy
  change dR-dS = u ^ 4 * q0 at hd
  change jR/dR-jS/dS-u ^ 4 * (q-q0) =
    (u ^ 4/dR) * ((1-dR) * (q-q0) + (1-jS/dS) * q0)
  have hj : jR = jS + u ^ 4 * q := by linarith only [hy]
  have hd' : dR = dS + u ^ 4 * q0 := by linarith only [hd]
  field_simp [show dR ≠ 0 from hpR.ne', show dS ≠ 0 from hpS.ne']
  rw [hj, hd']
  ring

end C173.StaticEq30
