/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfilePathAxisTest
public import LeanPool.C173.C173NativeProfileStaticTestRank
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Independence of the actual two regular path-root tangent vectors -/
@[expose] public section
noncomputable section

open Filter MeasureTheory Set Finset
open scoped ENNReal NNReal

namespace C173.Call47
open Pathwise RootDensity StaticEq30
open Call45 (stiffnessShiftSize)
open Call38 (PairGraph Site pairStiffness)

private theorem centeredScaled_test {X : Type*} [MeasurableSpace X]
    {Q : Measure X} {A F : X → ℝ} (hF : Integrable F Q)
    (hFA : Integrable (fun x ↦ F x * A x) Q) (c : ℝ) :
    (∫ x, F x * (-(A x/c)) ∂Q) + (∫ x, F x ∂Q) * (∫ x, A x/c ∂Q) =
      (∫ x, F x * ((∫ z, A z ∂Q)-A x) ∂Q)/c := by
  have hN : (∫ x, F x * (-(A x/c)) ∂Q) = -(∫ x, F x * A x ∂Q)/c := by
    calc
      _ = ∫ x, -(F x * A x)/c ∂Q := integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
      _ = _ := by rw [integral_div, integral_neg]
  rw [hN, integral_div]
  simp only [mul_sub]
  rw [integral_sub (hF.mul_const _) hFA, integral_mul_const]
  ring

private theorem rootProbe_linearity_zero {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    (f g₂ g₄ : Lp ℝ 2 ν) (a b : ℝ) (hzero : a • g₂ + b • g₄ = 0)
    (B : Y → ℝ) (hB : Measurable B) (hBound : ∀ y, ‖B y‖ ≤ 1) :
    a * (2 * (∫ y, B y * (f y * g₂ y) ∂ν)) + b * (2 * (∫ y, B y * (f y * g₄ y) ∂ν)) = 0 := by
  have hP : MemLp B ∞ ν :=
    memLp_top_of_bound hB.aestronglyMeasurable 1 (Eventually.of_forall hBound)
  let φ := hP.toLp B
  let L := (nativeBoundedDensityProbe φ).comp (nativeRootMulL1 ν f)
  have hL (g : Lp ℝ 2 ν) : L g = ∫ y, B y * (f y * g y) ∂ν := by
    unfold L
    rw [ContinuousLinearMap.comp_apply, nativeBoundedDensityProbe_apply]
    apply integral_congr_ae
    filter_upwards [hP.coeFn_toLp, nativeRootMulL1_ae f g] with y hy hz
    rw [hy, hz]
  have h := congrArg L hzero
  change L (a • g₂ + b • g₄) = L 0 at h
  rw [map_add, map_smul, map_smul, map_zero, smul_eq_mul, smul_eq_mul, hL, hL] at h
  linarith

/-- The actual path L² root tangents in the trap and quartic directions
are independent. The premises identify exactly the B6/physical root
representatives, their two right derivatives, and the physical target
laws on a common positive interval. This concludes path rank, not an
inverse chart or a minimizer. -/
theorem nativePairPathTangent_rank {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (G : PairGraph) {α κ T δ : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) (hδ : 0 < δ)
    {H : ℝ≥0} (hH : 0 < H)
    (hNear : ∀ t ∈ Icc (0 : ℝ) δ,
      stiffnessShiftSize (harmonicGraphMatrix (pairSimpleGraph G) α κ)
        (harmonicGraphMatrix (pairSimpleGraph G) (α + t) κ) < α / 4)
    (path : GibbsQuarticPath P (harmonicGraphMatrix (pairSimpleGraph G) α κ) 0 0 T)
    (target₂ : ∀ t : Icc (0 : ℝ) δ, GibbsQuarticPath P'
      (harmonicGraphMatrix (pairSimpleGraph G) (α + t.val) κ) 0 0 T)
    (target₄ : ∀ t : Icc (0 : ℝ) δ, GibbsQuarticPath P'
      (harmonicGraphMatrix (pairSimpleGraph G) α κ) (fun _ ↦ t.val) 0 T) :
    let Γ := pairSimpleGraph G
    let K₀ := harmonicGraphMatrix Γ α κ
    let μ := P.map (path.stateSegment H)
    let obs : StatePath Site H → C(Horizon H, ℝ) := fun p ↦ unweightedReadout.comp p
    let ν := μ.map obs
    ∀ (f₂ f₄ : ℝ → Lp ℝ 2 ν) (g₂ g₄ : Lp ℝ 2 ν),
      (∀ t ∈ Icc (0 : ℝ) δ, f₂ t =ᵐ[ν]
        nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ K₀ T [] (α + t, κ, 0)) →
      (∀ t ∈ Icc (0 : ℝ) δ, f₄ t =ᵐ[ν]
        nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ K₀ T [] (α, κ, t)) →
      HasDerivWithinAt f₂ g₂ (Icc 0 δ) 0 →
      HasDerivWithinAt f₄ g₄ (Icc 0 δ) 0 →
      ∀ a b : ℝ, a • g₂ + b • g₄ = 0 → a = 0 ∧ b = 0 := by
  dsimp only
  let Γ := pairSimpleGraph G
  let s := Icc (0 : ℝ) δ
  let Q := initialReference G α κ T
  let O := observedReference G α κ T
  let μ := P.map (path.stateSegment H)
  let obs : StatePath Site H → C(Horizon H, ℝ) := fun p ↦ unweightedReadout.comp p
  let ν := μ.map obs
  let : IsProbabilityMeasure Q := initial_reference_isProbability G hα hκ hT
  let : IsFiniteMeasure μ := Measure.isFiniteMeasure_map P _
  intro f₂ f₄ g₂ g₄ hf₂ hf₄ hd₂ hd₄ a b hz
  have hs₀ : (0 : ℝ) ∈ s := left_mem_Icc.mpr hδ.le
  have hAt0 : f₂ 0 = f₄ 0 := by
    apply Lp.ext
    have h₂ := hf₂ 0 hs₀
    have h₄ := hf₄ 0 hs₀
    simp only [add_zero] at h₂
    exact h₂.trans h₄.symm
  have ht₂ (t : s) : GibbsQuarticPath P'
      (harmonicGraphMatrix Γ (α + t.val * (1 : ℝ)) κ) (fun _ ↦ t.val * (0 : ℝ)) 0 T := by
    have hz₂ : (fun _ : Site ↦ t.val * (0 : ℝ)) = 0 := funext (fun _ ↦ mul_zero _)
    rw [hz₂, mul_one]
    exact target₂ t
  have ht₄ (t : s) : GibbsQuarticPath P'
      (harmonicGraphMatrix Γ (α + t.val * (0 : ℝ)) κ) (fun _ ↦ t.val * (1 : ℝ)) 0 T := by
    simpa only [mul_one, mul_zero, add_zero] using target₄ t
  have hNear₂ (t : ℝ) (ht : t ∈ s) : stiffnessShiftSize (harmonicGraphMatrix Γ α κ)
      (harmonicGraphMatrix Γ (α + t * (1 : ℝ)) κ) < α/4 := by simpa only [mul_one] using hNear t ht
  have hNear₄ (t : ℝ) (_ : t ∈ s) : stiffnessShiftSize (harmonicGraphMatrix Γ α κ)
      (harmonicGraphMatrix Γ (α + t * (0 : ℝ)) κ) < α/4 := by
    simp only [mul_zero, add_zero, stiffnessShiftSize, sub_self, abs_zero, Finset.sum_const_zero]
    positivity
  have hF₂ : ∀ t ∈ s, f₂ t =ᵐ[ν]
      nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ (harmonicGraphMatrix Γ α κ) T []
        (α + t * (1 : ℝ), κ, t * (0 : ℝ)) := by simpa only [mul_one, mul_zero] using hf₂
  have hF₄ : ∀ t ∈ s, f₄ t =ᵐ[ν]
      nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ (harmonicGraphMatrix Γ α κ) T []
        (α + t * (0 : ℝ), κ, t * (1 : ℝ)) := by simpa only [mul_one, mul_zero, add_zero] using hf₄
  have h₂ := nativeGraphPathAxis_tested_eq_initial Γ hα hκ hT zero_le_one le_rfl hδ hH hNear₂ path
    ht₂ f₂ g₂ hF₂ hd₂
  have h₄ := nativeGraphPathAxis_tested_eq_initial Γ hα hκ hT le_rfl zero_le_one hδ hH hNear₄ path
    ht₄ f₄ g₄ hF₄ hd₄
  have hScale₂ : (2 * T : ℝ) ≠ 0 := by positivity
  have hScale₄ : (4 * T : ℝ) ≠ 0 := by positivity
  have hRank := nativeInitialConditionalScores_tests_separate G hα hκ hT (a/(2 * T)) (b/(4 * T))
  have hZero : a/(2 * T) = 0 ∧ b/(4 * T) = 0 := by
    apply hRank
    intro ψ hψ hψb
    let F (x : Site → ℝ) := ψ (initialBright x)
    let A₂ (x : Site → ℝ) := ∑ i : Site, (x i) ^ 2
    let A₄ (x : Site → ℝ) := ∑ i : Site, (x i) ^ 4
    have hm : Measurable F := hψ.comp (by unfold initialBright; fun_prop)
    have hF : Integrable F Q := (integrable_const 1).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ hψb (initialBright x))
    have hA₂ := nativeInitialPowerSum_integrable G hα hκ hT 2
    have hA₄ := nativeInitialPowerSum_integrable G hα hκ hT 4
    have hFA₂ := hA₂.bdd_mul hm.aestronglyMeasurable (Eventually.of_forall fun x ↦ hψb
      (initialBright x))
    have hFA₄ := hA₄.bdd_mul hm.aestronglyMeasurable (Eventually.of_forall fun x ↦ hψb
      (initialBright x))
    have hβ₂ (x : Site → ℝ) : nativeGraphInitialAxisPotential T 1 0 x = A₂ x/(2 * T) := by
      unfold nativeGraphInitialAxisPotential A₂ radiusSq
      ring
    have hβ₄ (x : Site → ℝ) : nativeGraphInitialAxisPotential T 0 1 x = A₄ x/(4 * T) := by
      unfold nativeGraphInitialAxisPotential A₄
      ring
    have hl₂ := h₂ ψ hψ hψb
    have hl₄ := h₄ ψ hψ hψb
    have hEqQ : gibbsMeasure 0 0 (harmonicGraphMatrix Γ α κ) T = Q := by
      unfold Q initialReference
      rw [pairStiffness_eq_harmonicGraphMatrix]
    have hF' (x : Site → ℝ) : ψ (unweightedReadout x) = F x := rfl
    simp only [hEqQ, hF', hβ₂] at hl₂
    simp only [hEqQ, hF', hβ₄] at hl₄
    rw [centeredScaled_test hF hFA₂,
      nativeInitialConditionalScore_tested G hα hκ hT 2 ψ hψ hψb] at hl₂
    rw [centeredScaled_test hF hFA₄,
      nativeInitialConditionalScore_tested G hα hκ hT 4 ψ hψ hψb] at hl₄
    have hh := rootProbe_linearity_zero (f₂ 0) g₂ g₄ a b hz
      (fun y ↦ ψ (nativeZeroObservation H y)) (hψ.comp (measurable_nativeZeroObservation H))
      (fun y ↦ hψb (nativeZeroObservation H y))
    rw [← hAt0] at hl₄
    rw [hl₂, hl₄] at hh
    simpa only [div_mul_eq_mul_div, mul_div_assoc] using hh
  exact ⟨(div_eq_zero_iff.mp hZero.1).resolve_right hScale₂,
    (div_eq_zero_iff.mp hZero.2).resolve_right hScale₄⟩

end C173.Call47
