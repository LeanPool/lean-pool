/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfilePhysicalAxis
public import LeanPool.C173.C173StaticEq30GibbsNormalization
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Native initial tangent donors have nonzero quadratic and quartic leading Hermite degrees -/
@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Finset
open scoped ENNReal BigOperators

namespace C173.Call47
open StaticEq30 RootDensity
open Call38 (PairGraph Site pairStiffness)

variable {ι : Type*} [Fintype ι]

/-- Aggregate residual moment of the same physical dark initial law. -/
def nativeResidualMoment (R : Measure (ι → ℝ)) (d : ℕ) : ℝ :=
  ∫ z, ∑ i, (z i) ^ d ∂R

private theorem integrable_sumPow (R : Measure (ι → ℝ)) (d : ℕ)
    (hR : ∀ i : ι, Integrable (fun z : ι → ℝ ↦ (z i) ^ d) R) :
    Integrable (fun z : ι → ℝ ↦ ∑ i, (z i) ^ d) R :=
  integrable_finsetSum univ (fun i _ ↦ hR i)

private theorem shifted_power_integral (R : Measure (ι → ℝ))
    (d : ℕ) (m : ℝ) (hR : ∀ i : ι, ∀ k : ℕ, Integrable (fun z : ι → ℝ ↦ (z i) ^ k) R) :
    (∫ z, ∑ i, (z i + m) ^ d ∂R) =
      ∑ k ∈ range (d + 1), ((d.choose k : ℝ) * m ^ (d-k)) * nativeResidualMoment R k := by
  classical
  have hpoint (z : ι → ℝ) : (∑ i, (z i + m) ^ d) =
      ∑ k ∈ range (d + 1), ((d.choose k : ℝ) * m ^ (d-k)) * (∑ i, (z i) ^ k) := by
    simp_rw [add_pow, Finset.sum_comm (s := (univ : Finset ι)), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro i hi
    ring
  simp_rw [hpoint]
  rw [integral_finsetSum]
  · simp only [nativeResidualMoment, integral_const_mul]
  · intro k hk
    exact (integrable_sumPow R k (fun i ↦ hR i k)).const_mul _

private theorem initialDark_pow_integrable (G : PairGraph) {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) :
    ∀ i : Site, ∀ k : ℕ, Integrable (fun z : Site → ℝ ↦ (z i) ^ k)
      ((initialReference G α κ T).map initialDark) := by
  let Q := initialReference G α κ T
  let : IsProbabilityMeasure Q := initial_reference_isProbability G hα hκ hT
  let : IsProbabilityMeasure (gibbsMeasure 0 0 (pairStiffness G α κ) T) :=
    initial_reference_isProbability G hα hκ hT
  have hm : Measurable (initialDark : (Site → ℝ) → (Site → ℝ)) := by
    unfold initialDark initialBright
    fun_prop
  have hK : (pairStiffness G α κ).PosDef := by
    rw [pairStiffness_eq_harmonicGraphMatrix]
    exact harmonicGraphMatrix_posDef (pairSimpleGraph G) hα hκ
  intro i k
  cases k with
  | zero => simp only [pow_zero]; exact integrable_const _
  | succ n =>
    let k := n + 1
    have hk : k ≠ 0 := Nat.succ_ne_zero n
    have hcoord (j : Site) : MemLp (fun x : Site → ℝ ↦ x j) k Q := by
      simpa only [Q, initialReference, pow_one] using
        harmonic_gibbs_coordinate_pow_memLp (pairStiffness G α κ) hK hT j 1 k hk
    have hD : MemLp (fun x : Site → ℝ ↦ initialDark x i) k Q := by
      unfold initialDark initialBright
      exact (hcoord i).sub ((memLp_finsetSum univ (fun j _ ↦ hcoord j)).const_mul _)
    have hip : Integrable (fun x : Site → ℝ ↦ (initialDark x i) ^ k) Q := by
      refine (hD.integrable_norm_pow hk).mono' (hD.aestronglyMeasurable.pow k) ?_
      exact Eventually.of_forall fun x ↦ by rw [norm_pow]
    exact (integrable_map_measure ((measurable_pi_apply i).pow_const k).aestronglyMeasurable
      hm.aemeasurable).2 hip

/-- The actual conditional initial energy of a degree-d site insertion is
the physical translated dark polynomial in the bright value. No covariance
or derivative is inferred from a polynomial replacement experiment. -/
theorem nativeInitialConditionalPower_polynomial (G : PairGraph) {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) (d : ℕ) (y : ℝ) :
    let R := (initialReference G α κ T).map initialDark
    (∫ x, ∑ i : Site, (x i) ^ d ∂scalarKernel G α κ T y) =
      ∑ k ∈ range (d + 1), ((d.choose k : ℝ) * (y/16) ^ (d-k)) * nativeResidualMoment R k := by
  let Q := initialReference G α κ T
  let R := Q.map initialDark
  let : IsProbabilityMeasure Q := initial_reference_isProbability G hα hκ hT
  have hm : Measurable (initialDark : (Site → ℝ) → (Site → ℝ)) := by
    unfold initialDark initialBright
    fun_prop
  let : IsProbabilityMeasure R := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2
    inferInstance
  have hmerge : Measurable (initialMerge (ι := Site) y) := by unfold initialMerge; fun_prop
  have hpow : Measurable (fun x : Site → ℝ ↦ ∑ i : Site, (x i) ^ d) := by fun_prop
  change (∫ x, ∑ i : Site, (x i) ^ d ∂initialShiftedKernel R y) = _
  rw [initialShiftedKernel_apply, integral_map hmerge.aemeasurable hpow.aestronglyMeasurable]
  have hShift (z : Site → ℝ) (i : Site) : initialMerge y z i = z i + y/16 := by
    simp only [initialMerge]
    norm_num [Site, div_eq_mul_inv, mul_comm]
  simp_rw [hShift]
  exact shifted_power_integral R d (y/16) (initialDark_pow_integrable G hα hκ hT)

/-- The physical translated quadratic donor has leading Y² coefficient
16/16². Lower dark moments affect only the lower degrees. -/
theorem nativeInitialConditionalQuadratic_leading (G : PairGraph) {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) :
    ∃ c₀ c₁ : ℝ, ∀ y, (∫ x, ∑ i : Site, (x i) ^ 2 ∂scalarKernel G α κ T y) =
      16 * (y/16) ^ 2 + c₁ * (y/16) + c₀ := by
  let R := (initialReference G α κ T).map initialDark
  let : IsProbabilityMeasure (initialReference G α κ T) := initial_reference_isProbability G
    hα hκ hT
  have hm : Measurable (initialDark : (Site → ℝ) → (Site → ℝ)) := by
    unfold initialDark initialBright
    fun_prop
  let : IsProbabilityMeasure R := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2
    inferInstance
  have hR₀ : nativeResidualMoment R 0 = 16 := by simp [nativeResidualMoment, Site]
  refine ⟨nativeResidualMoment R 2, 2 * nativeResidualMoment R 1, fun y ↦ ?_⟩
  rw [nativeInitialConditionalPower_polynomial G hα hκ hT]
  change (∑ k ∈ range (2 + 1), ((Nat.choose 2 k : ℝ) * (y/16) ^ (2-k)) *
    nativeResidualMoment R k) = _
  norm_num [Finset.sum_range_succ, hR₀]
  ring

/-- The physical translated quartic donor has nonzero leading Y⁴ coefficient
16/16⁴, unaffected by any lower Hermite or normalizer contraction. -/
theorem nativeInitialConditionalQuartic_leading (G : PairGraph) {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) :
    ∃ c₀ c₁ c₂ c₃ : ℝ, ∀ y, (∫ x, ∑ i : Site, (x i) ^ 4 ∂scalarKernel G α κ T y) =
      16 * (y/16) ^ 4 + c₃ * (y/16) ^ 3 + c₂ * (y/16) ^ 2 + c₁ * (y/16) + c₀ := by
  let R := (initialReference G α κ T).map initialDark
  let : IsProbabilityMeasure (initialReference G α κ T) := initial_reference_isProbability G
    hα hκ hT
  have hm : Measurable (initialDark : (Site → ℝ) → (Site → ℝ)) := by
    unfold initialDark initialBright
    fun_prop
  let : IsProbabilityMeasure R := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2
    inferInstance
  have hR₀ : nativeResidualMoment R 0 = 16 := by simp [nativeResidualMoment, Site]
  refine ⟨nativeResidualMoment R 4, 4 * nativeResidualMoment R 3, 6 * nativeResidualMoment R 2,
    4 * nativeResidualMoment R 1, fun y ↦ ?_⟩
  rw [nativeInitialConditionalPower_polynomial G hα hκ hT]
  change (∑ k ∈ range (4 + 1), ((Nat.choose 4 k : ℝ) * (y/16) ^ (4-k)) *
    nativeResidualMoment R k) = _
  have hChoose : Nat.choose 4 2 = 6 := by decide
  norm_num [Finset.sum_range_succ, hR₀, hChoose]
  ring

end C173.Call47
