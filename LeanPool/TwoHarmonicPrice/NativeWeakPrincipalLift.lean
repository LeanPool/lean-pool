/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeWeakWindowSolution
public import LeanPool.TwoHarmonicPrice.NativeWeakPhysicalPath

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.Abel

/-! # A common measurable initial lift for supplied periodic weak solutions -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace C201.AppendixB.Path

/-- The coordinatewise representative in the half-open fundamental box. -/
def nativePrincipalTorusLift {d : ℕ} (period : Fin d → ℝ) (pp : ∀ i, 0 < period i) :
    LiftedPathTorus period → Fin d → ℝ :=
  let _ (i : Fin d) : Fact (0 < period i) := ⟨pp i⟩
  fun q i ↦ (AddCircle.measurableEquivIco (period i) (0 : ℝ) (q i) : ℝ)

theorem measurable_nativePrincipalTorusLift {d : ℕ} (period : Fin d → ℝ)
    (pp : ∀ i, 0 < period i) : Measurable (nativePrincipalTorusLift period pp) := by
  let _ (i : Fin d) : Fact (0 < period i) := ⟨pp i⟩
  apply Measurable.of_eval
  intro i
  have heval : Measurable (fun q : LiftedPathTorus period ↦ q i) :=
    (continuous_apply i).measurable
  exact
    (measurable_subtype_coe.comp
          (AddCircle.measurableEquivIco (period i) (0 : ℝ)).measurable).comp
      heval

@[simp]
theorem nativePrincipalTorusLift_quotient {d : ℕ} (period : Fin d → ℝ)
    (pp : ∀ i, 0 < period i) (q : LiftedPathTorus period) :
    liftedPathTorusQuotient period (nativePrincipalTorusLift period pp q) = q := by
  let _ (i : Fin d) : Fact (0 < period i) := ⟨pp i⟩
  funext i
  change ((AddCircle.equivIco (period i) (0 : ℝ) (q i) : ℝ) : AddCircle (period i)) = q i
  exact AddCircle.coe_equivIco

/-- The constant translation sending an initial lift to its principal representative. -/
def nativePrincipalLiftShift {d : ℕ} (period : Fin d → ℝ) (pp : ∀ i, 0 < period i)
    (y : Fin d → ℝ) : Fin d → ℝ :=
  nativePrincipalTorusLift period pp (liftedPathTorusQuotient period y) - y

@[simp]
theorem nativePrincipalLiftShift_quotient {d : ℕ} (period : Fin d → ℝ)
    (pp : ∀ i, 0 < period i) (y : Fin d → ℝ) :
    liftedPathTorusQuotient period (nativePrincipalLiftShift period pp y) = 0 := by
  rw [nativePrincipalLiftShift, map_sub, nativePrincipalTorusLift_quotient, sub_self]

theorem nativePrincipalLiftShift_mem_period {d : ℕ} (period : Fin d → ℝ)
    (pp : ∀ i, 0 < period i) (y : Fin d → ℝ) :
    ∃ z : Fin d → ℤ, nativePrincipalLiftShift period pp y = nativeRectPeriod period z := by
  have h (i : Fin d) : ∃ z : ℤ, z • period i = nativePrincipalLiftShift period pp y i :=
    (AddCircle.coe_eq_zero_iff (period i)).1
      (congrFun (nativePrincipalLiftShift_quotient period pp y) i)
  choose z hz using h
  refine ⟨z, funext fun i ↦ ?_⟩
  simpa only [nativeRectPeriod, zsmul_eq_mul, mul_comm] using (hz i).symm

@[simp]
theorem nativePrincipalLiftShift_position {d : ℕ} (period : Fin d → ℝ)
    (pp : ∀ i, 0 < period i) (x y : Fin d → ℝ) :
    liftedPathTorusQuotient period (x + nativePrincipalLiftShift period pp y) =
      liftedPathTorusQuotient period x :=
  by rw [map_add, nativePrincipalLiftShift_quotient, add_zero]

/-- Evaluating a native weak solution at the left date recovers its supplied
initial lift, since both native integrals on that prefix have zero value. -/
theorem nativeWindowWeakSolution_at_left {Ω d m : Type*} [MeasurableSpace Ω] [Fintype d]
    [Fintype m] (P : Measure Ω) {a b : ℝ} (ab : a ≤ b) (F : Icc a b → MeasurableSpace Ω)
    (W : Icc a b → Ω → m → ℝ) (β : (d → ℝ) → d → ℝ) (σ : (d → ℝ) → d → m → ℝ) (Y : Ω → d → ℝ)
    (X : Icc a b → Ω → d → ℝ) (hX : NativeWindowWeakSolution P ab F W β σ Y X) :
    X ⟨a, left_mem_Icc.2 ab⟩ =ᵐ[P] Y := by
  let l : Icc a b := ⟨a, left_mem_Icc.2 ab⟩
  have hrow (i : d) : ∀ᵐ ω ∂P, X l ω i = Y ω i := by
    obtain ⟨u, hu, _⟩ := hX.equation l i
    have hU (n : ℕ) (ω : Ω) : nativePrefixUniformSum ab X (fun x ↦ σ x i) W l (n + 1) ω = 0 := by
      unfold nativePrefixUniformSum nativeUniformWindowSum
      apply Finset.sum_eq_zero
      intro k _
      apply Finset.sum_eq_zero
      intro j _
      have hdate (q : ℕ) : (nativeUniformWindowTime l.2.1 (n + 1) q : ℝ) = a :=
        le_antisymm (nativeUniformWindowTime l.2.1 (n + 1) q).2.2
          (nativeUniformWindowTime l.2.1 (n + 1) q).2.1
      have htie :
        nativeUniformWindowTime l.2.1 (n + 1) (k + 1) =
          nativeUniformWindowTime l.2.1 (n + 1) k :=
        Subtype.ext ((hdate (k + 1)).trans (hdate k).symm)
      rw [htie, sub_self, mul_zero]
    have hlim : Tendsto (fun _ : ℕ ↦ ∫ ω, (u ω) ^ 2 ∂P) atTop (𝓝 (0 : ℝ)) := by
      simpa only [hU, zero_sub, neg_sq] using hu.1
    have hzero : (∫ ω, (u ω) ^ 2 ∂P) = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
    have hint : Integrable (fun ω ↦ (u ω) ^ 2) P :=
      (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable u)).1 (Lp.memLp u)
    have hnoise : ∀ᵐ ω ∂P, (u ω) ^ 2 = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg (u ω)) hint).1 hzero
    filter_upwards [hu.2, hnoise] with ω hω h0
    have hdrift : nativePrefixDriftIntegral ab X (fun x ↦ β x i) l ω = 0 :=
      intervalIntegral.integral_same
    rw [hdrift, sq_eq_zero_iff.mp h0, mul_zero, add_zero] at hω
    exact sub_eq_zero.mp hω
  filter_upwards [ae_all_iff.2 hrow] with ω hw
  exact funext hw

/-- A sample-dependent fixed period translation preserves the weak equation
on the original filtration and with the original driver. The translated
initial lift is the measurable representative of the same torus point. -/
theorem nativeWindowWeakSolution_principalLift {Ω m : Type*} {d : ℕ} [MeasurableSpace Ω]
    [Fintype m] (P : Measure Ω) {a b : ℝ} (ab : a ≤ b) (F : Icc a b → MeasurableSpace Ω)
    (W : Icc a b → Ω → m → ℝ) (wd : NativeWindowDriverWitness P F W)
    (β : (Fin d → ℝ) → Fin d → ℝ) (σ : (Fin d → ℝ) → Fin d → m → ℝ) (Y : Ω → Fin d → ℝ)
    (X : Icc a b → Ω → Fin d → ℝ)
    (Ym : @Measurable Ω (Fin d → ℝ) (F ⟨a, left_mem_Icc.2 ab⟩) _ Y)
    (hX : NativeWindowWeakSolution P ab F W β σ Y X) (period : Fin d → ℝ)
    (pp : ∀ i, 0 < period i) (βp : ∀ x z, β (x + nativeRectPeriod period z) = β x)
    (sp : ∀ x z, σ (x + nativeRectPeriod period z) = σ x) :
    NativeWindowWeakSolution P ab F W β σ
      (nativePrincipalTorusLift period pp ∘ liftedPathTorusQuotient period ∘ Y)
      (fun t ω ↦ X t ω + nativePrincipalLiftShift period pp (Y ω)) := by
  let l : Icc a b := ⟨a, left_mem_Icc.2 ab⟩
  let Y' := nativePrincipalTorusLift period pp ∘ liftedPathTorusQuotient period ∘ Y
  let c (ω : Ω) := nativePrincipalLiftShift period pp (Y ω)
  let X' (t : Icc a b) (ω : Ω) := X t ω + c ω
  have hY' : @Measurable Ω (Fin d → ℝ) (F l) _ Y' :=
    (measurable_nativePrincipalTorusLift period pp).comp
      ((continuous_liftedPathTorusQuotient period).measurable.comp Ym)
  have hc : @Measurable Ω (Fin d → ℝ) (F l) _ c := hY'.sub Ym
  have hβ (t : Icc a b) (ω : Ω) : β (X' t ω) = β (X t ω) := by
    obtain ⟨z, hz⟩ := nativePrincipalLiftShift_mem_period period pp (Y ω)
    change β (X t ω + nativePrincipalLiftShift period pp (Y ω)) = _
    rw [hz, βp]
  have hσ (t : Icc a b) (ω : Ω) : σ (X' t ω) = σ (X t ω) := by
    obtain ⟨z, hz⟩ := nativePrincipalLiftShift_mem_period period pp (Y ω)
    change σ (X t ω + nativePrincipalLiftShift period pp (Y ω)) = _
    rw [hz, sp]
  change NativeWindowWeakSolution P ab F W β σ Y' X'
  refine ⟨?_, ?_, ?_⟩
  · intro t
    have hlt : l ≤ t := t.2.1
    exact (hX.adapted t).add (hc.mono (wd.pastMono hlt) le_rfl)
  · filter_upwards [hX.continuous] with ω hω
    exact hω.add continuous_const
  · intro r i
    have hsum (n : ℕ) (ω : Ω) :
      nativePrefixUniformSum ab X' (fun x ↦ σ x i) W r n ω =
        nativePrefixUniformSum ab X (fun x ↦ σ x i) W r n ω := by
      unfold nativePrefixUniformSum nativeUniformWindowSum nativeWindowRestriction
      simp only [Function.comp_apply, hσ]
    have hdrift (ω : Ω) :
      nativePrefixDriftIntegral ab X' (fun x ↦ β x i) r ω =
        nativePrefixDriftIntegral ab X (fun x ↦ β x i) r ω := by
      unfold nativePrefixDriftIntegral
      simp only [hβ]
    have hinc (ω : Ω) : X' r ω i - Y' ω i = X r ω i - Y ω i := by
      change X r ω i + (Y' ω i - Y ω i) - Y' ω i = _
      abel
    simpa only [hsum, hdrift, hinc] using hX.equation r i

/-- The translated and original paths have the same torus start and the
same entire based real increment path on the common continuity event. -/
theorem nativeWeakPhysicalWindowPath_principalLift_ae_eq {Ω : Type*} {d : ℕ}
    [MeasurableSpace Ω] (P : Measure Ω) {a b : ℝ} (ab : a ≤ b) (period : Fin d → ℝ)
    (pp : ∀ i, 0 < period i) (Y : Ω → Fin d → ℝ) (X : Icc a b → Ω → Fin d → ℝ)
    (hX : ∀ᵐ ω ∂P, Continuous (X · ω)) :
    nativeWeakPhysicalWindowPath period ab
        (fun t ω ↦ X t ω + nativePrincipalLiftShift period pp (Y ω)) =ᵐ[P]
      nativeWeakPhysicalWindowPath period ab X := by
  let X' (t : Icc a b) (ω : Ω) := X t ω + nativePrincipalLiftShift period pp (Y ω)
  change
    nativeWeakPhysicalWindowPath period ab X' =ᵐ[P] nativeWeakPhysicalWindowPath period ab X
  filter_upwards [hX] with ω hω
  have hω' : Continuous (X' · ω) := hω.add continuous_const
  apply Prod.ext
  · rw [(nativeWeakPhysicalWindowPath_readback period ab X' ω hω' 0).1,
      (nativeWeakPhysicalWindowPath_readback period ab X ω hω 0).1]
    exact nativePrincipalLiftShift_position period pp _ _
  · apply Subtype.ext
    apply ContinuousMap.ext
    intro r
    rw [(nativeWeakPhysicalWindowPath_readback period ab X' ω hω' r).2,
      (nativeWeakPhysicalWindowPath_readback period ab X ω hω r).2]
    dsimp only [X']
    abel

end C201.AppendixB.Path
