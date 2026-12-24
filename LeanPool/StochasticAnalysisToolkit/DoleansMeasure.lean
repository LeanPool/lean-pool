/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.IntegrableVariation
public import LeanPool.StochasticAnalysisToolkit.JumpTimes
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Process.Indistinguishable
public import TauCeti.MeasureTheory.Measure.Measurability
public import TauCeti.Probability.Process.Filtration.Optional
import Mathlib.Order.SuccPred.IntervalSucc
import TauCeti.Probability.Kernel.Finite

/-!
# Doléans measures (Jacod 1979, 1.30–1.33)

The Stieltjes integral $`X\cdot A_t=\int_{[0,t]}X_s\,dA_s`$ (1.30), the Doléans measure
$`M^P_A(X)=E\int_{[0,\infty[}X_s\,dA_s`$ of an increasing process (1.32), and the necessary
conditions (i), (ii) and the uniqueness of Theorem 1.33 of J. Jacod, *Calcul stochastique et
problèmes de martingales*, Lecture Notes in Mathematics 714, Springer, 1979,
doi:10.1007/BFb0064907, for real-valued processes indexed by `ℝ≥0`.

Theorem 1.33: a positive measure `m` on $`\Omega\times\mathbb R_+`$ is $`M^P_A`$ for some
$`A\in\mathcal A^+`$ (resp. $`\mathcal P\cap\mathcal A^+`$) iff (i) `m` is finite, (ii) `m` charges
no evanescent set, and (iii) $`m(X)=m({}^oX)`$ (resp. $`m({}^pX)`$) for every nonnegative measurable
`X`; then `A` is unique. Jacod reduces it to Dellacherie (1972), IV T 41, which assumes `A_0 = 0`.

## Conventions

* As for `MeasureTheory.IsFiniteVariationProcess`, the hypotheses bear on one process with every
  path regular (`MeasureTheory.IsIncreasingProcess` for $`\mathcal V^+`$,
  `MeasureTheory.IsIntegrableIncreasingProcess` for $`\mathcal A^+`$), not on classes up to
  indistinguishability. Sets of `ℝ≥0 × Ω` are written time first, as Mathlib's predictable and
  Tau Ceti's optional σ-fields.
* Jacod's convention $`A_{0-}=0`$: the pathwise measure $`dA(\omega)`$ has the atom $`A_0(\omega)`$
  at `0`, so that it gives the mass $`A_t(\omega)`$ to `[0, t]`. Mathlib's Stieltjes measures on
  `ℝ≥0` never charge `0` (`StieltjesFunction.measure_botSet`); the atom is a Dirac mass.
* Jacod's $`M^P_A`$ is a measure on $`\mathcal F^P\otimes\mathcal B(\mathbb R_+)`$, whose
  `Ω`-factor is the completed σ-field $`\mathcal F^P`$; here it is a measure on the product of
  the Borel σ-field of `ℝ≥0` and the σ-field `m` of `Ω`, the same σ-field when `m` is complete
  for `P`. The Stieltjes integral (1.30) appears pathwise, as the integral
  against `pathStieltjesMeasure A ω`, and has no separate name.

## Main definitions

* `MeasureTheory.pathStieltjesMeasure A ω`: the Stieltjes measure $`dA(\omega)`$ on `ℝ≥0`.
* `MeasureTheory.IsIncreasingProcess.stieltjesKernel`: for $`A\in\mathcal V^+`$, the same
  measures as a kernel from `Ω` to `ℝ≥0`, s-finite
  (`MeasureTheory.IsIncreasingProcess.isSFiniteKernel_stieltjesKernel`).
* `MeasureTheory.doleansMeasure A P`: the Doléans measure $`M^P_A`$ (1.32), the `P`-mixture of the
  measures $`dA(\omega)\otimes\delta_\omega`$.

## Main results

* `MeasureTheory.IsIncreasingProcess.lintegral_doleansMeasure`: (1.32),
  $`M^P_A(X)=E\int_{[0,\infty[}X_s\,dA_s`$ for nonnegative measurable `X`;
  `MeasureTheory.IsIncreasingProcess.doleansMeasure_eq_map_compProd`: $`M^P_A`$ is the
  composition-product of `P` with the kernel, time put first.
* `MeasureTheory.IsIncreasingProcess.doleansMeasure_Iic_prod`:
  $`M^P_A([0,t]\times F)=E(A_t\mathbf 1_F)`$, and the analogues `doleansMeasure_Ioc_prod`,
  `doleansMeasure_singleton_zero_prod` and `doleansMeasure_univ` ($`E(A_\infty)`$).
* 1.33(i): `MeasureTheory.IsIntegrableIncreasingProcess.isFiniteMeasure_doleansMeasure`.
* 1.33(ii): `MeasureTheory.IsIncreasingProcess.doleansMeasure_eq_zero_of_ae_forall_notMem`, for
  every element of $`\mathcal V^+`$ and every evanescent set, measurable or not.
* Uniqueness, Jacod's argument (c):
  `MeasureTheory.IsIncreasingProcess.indist_of_doleansMeasure_Iic_prod_eq` (agreement on the
  rectangles $`[0,t]\times F`$, $`F\in\mathcal F_t`$, suffices) and
  `MeasureTheory.IsIncreasingProcess.doleansMeasure_eq_iff_indist`: for a finite `P` and
  $`A,B\in\mathcal V^+`$, $`M^P_A=M^P_B`$ iff `A` and `B` are indistinguishable.
* The jumps: `MeasureTheory.IsIncreasingProcess.measurable_optional_jumpProcess` (the jump
  process of an element of $`\mathcal V^+`$ is optional) and
  `MeasureTheory.IsIncreasingProcess.pathStieltjesMeasure_singleton` ($`dA(\omega)(\{t\})`$ is the
  jump $`\Delta A_t(\omega)`$).

## What remains

`LeanPool.StochasticAnalysisToolkit.DoleansProjection` proves the optional half of condition
(iii), $`M^P_A(X)=M^P_A({}^oX)`$ for any given optional projection, and Proposition 1.46;
`LeanPool.StochasticAnalysisToolkit.ProjectionExistence` proves, from the existence of optional
projections, the uniqueness of `A` given $`M^P_A`$ on the optional σ-field alone
(`MeasureTheory.IsIntegrableIncreasingProcess.indist_of_doleansMeasure_optional_eq`). Still
missing: the sufficiency of (i)–(iii) (Dellacherie IV T 41), the predictable half of (iii) for a
given projection, and the signed measure (1.34) of an element of $`\mathcal A_{\mathrm{loc}}`$.

## References

* J. Jacod, *Calcul stochastique et problèmes de martingales*, LNM 714 (1979),
  doi:10.1007/BFb0064907, (1.30)–(1.34).
* C. Dellacherie, *Capacités et processus stochastiques*, Springer (1972), IV T 41.
* C. Dellacherie and P.-A. Meyer, *Probabilités et potentiel*, 2nd edition, Hermann (1976).
* C. Doléans-Dade, *Existence du processus croissant naturel associé à un potentiel de la classe
  (D)*, Z. Wahrscheinlichkeitstheorie verw. Geb. 9 (1969), 309–314.
-/

@[expose] public section

open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace MeasureTheory

variable {Ω : Type*} {m : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 m} {P : Measure Ω}
  {A B : ℝ≥0 → Ω → ℝ}

/-! ### The pathwise Stieltjes measure -/

open scoped Classical in
/-- The Stieltjes measure $`dA(\omega)`$ on `ℝ≥0` of the path of `A` at `ω`, with Jacod's
convention $`A_{0-}=0`$: the Dirac mass $`A_0(\omega)`$ at `0`, plus, when the path is
nondecreasing, Mathlib's Stieltjes measure of its right-continuous regularisation
(`Monotone.stieltjesFunction`), which does not charge `0`. For a nondecreasing, nonnegative,
right-continuous path it gives the mass $`A_t(\omega)`$ to `[0, t]`
(`MeasureTheory.IsIncreasingProcess.pathStieltjesMeasure_Iic`). -/
noncomputable def pathStieltjesMeasure (A : ℝ≥0 → Ω → ℝ) (ω : Ω) : Measure ℝ≥0 :=
  ENNReal.ofReal (A 0 ω) • Measure.dirac 0 +
    if h : Monotone (A · ω) then h.stieltjesFunction.measure else 0

/-- The pathwise Stieltjes measure depends only on the path. -/
theorem pathStieltjesMeasure_congr {ω ω' : Ω} (h : ∀ t, A t ω = B t ω') :
    pathStieltjesMeasure A ω = pathStieltjesMeasure B ω' := by
  have hp : (A · ω) = (B · ω') := funext h
  classical
  let F : (ℝ≥0 → ℝ) → Measure ℝ≥0 := fun f ↦ ENNReal.ofReal (f 0) • Measure.dirac 0 +
    if h : Monotone f then h.stieltjesFunction.measure else 0
  change F (A · ω) = F (B · ω')
  rw [hp]

/-- The natural numbers are unbounded in `ℝ≥0`. -/
private theorem not_bddAbove_range_natCast : ¬BddAbove (range (Nat.cast : ℕ → ℝ≥0)) :=
  not_bddAbove_of_tendsto_atTop tendsto_natCast_atTop_atTop

namespace IsIncreasingProcess

variable (hA : IsIncreasingProcess ℱ A)
include hA

/-- For a nondecreasing right-continuous path, the Stieltjes function of the path is the path. -/
private theorem stieltjesFunction_apply (ω : Ω) (t : ℝ≥0) :
    (hA.monotone ω).stieltjesFunction t = A t ω := by
  rw [Monotone.stieltjesFunction_eq]
  exact (hA.monotone ω).continuousWithinAt_Ioi_iff_rightLim_eq.1
    ((hA.isCadlag ω).isRightContinuous t)

private theorem pathStieltjesMeasure_eq (ω : Ω) :
    pathStieltjesMeasure A ω = ENNReal.ofReal (A 0 ω) • Measure.dirac 0 +
      (hA.monotone ω).stieltjesFunction.measure := by
  rw [pathStieltjesMeasure, dite_eq_left (hA.monotone ω)]

/-- The pathwise Stieltjes measure of `[0, t]` is $`A_t(\omega)`$. -/
theorem pathStieltjesMeasure_Iic (ω : Ω) (t : ℝ≥0) :
    pathStieltjesMeasure A ω (Iic t) = ENNReal.ofReal (A t ω) := by
  have hF := (hA.monotone ω).stieltjesFunction.measure_Iic
    (l := (hA.monotone ω).stieltjesFunction 0)
    (by rw [atBot_eq_pure_of_isBot isBot_bot]; exact tendsto_pure_nhds _ _) t
  rw [hA.pathStieltjesMeasure_eq, add_apply, smul_apply,
    Measure.dirac_apply_of_mem (mem_Iic.2 zero_le), smul_eq_mul, mul_one, hF,
    hA.stieltjesFunction_apply, hA.stieltjesFunction_apply,
    ← ENNReal.ofReal_add (hA.nonneg 0 ω) (sub_nonneg.2 (hA.monotone ω zero_le)),
    add_sub_cancel]

/-- The pathwise Stieltjes measure of `(s, t]` is $`A_t(\omega)-A_s(\omega)`$. -/
theorem pathStieltjesMeasure_Ioc (ω : Ω) (s t : ℝ≥0) :
    pathStieltjesMeasure A ω (Ioc s t) = ENNReal.ofReal (A t ω - A s ω) := by
  rw [hA.pathStieltjesMeasure_eq, add_apply, smul_apply,
    Measure.dirac_apply' _ measurableSet_Ioc,
    indicator_of_notMem (fun h : (0 : ℝ≥0) ∈ Ioc s t ↦ not_lt.2 zero_le h.1), smul_zero,
    zero_add, StieltjesFunction.measure_Ioc, hA.stieltjesFunction_apply,
    hA.stieltjesFunction_apply]

/-- The pathwise Stieltjes measure has an atom $`A_0(\omega)`$ at `0`. -/
theorem pathStieltjesMeasure_singleton_zero (ω : Ω) :
    pathStieltjesMeasure A ω {0} = ENNReal.ofReal (A 0 ω) := by
  rw [← hA.pathStieltjesMeasure_Iic ω 0]
  congr 1
  ext t
  simp

/-- The jumps of an element of $`\mathcal V^+`$ are nonnegative. -/
theorem jumpProcess_nonneg (t : ℝ≥0) (ω : Ω) : 0 ≤ jumpProcess A t ω := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [jumpProcess_zero]
    exact hA.nonneg 0 ω
  · rw [jumpProcess_of_ne_zero A ht]
    exact sub_nonneg.2 ((hA.monotone ω).leftLim_le le_rfl)

/-- The pathwise Stieltjes measure of `{t}` is the jump $`\Delta A_t(\omega)`$, with
$`A_{0-}=0`$ (`MeasureTheory.jumpProcess`). -/
theorem pathStieltjesMeasure_singleton (ω : Ω) (t : ℝ≥0) :
    pathStieltjesMeasure A ω {t} = ENNReal.ofReal (jumpProcess A t ω) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [hA.pathStieltjesMeasure_singleton_zero, jumpProcess_zero]
  have hF : ⇑(hA.monotone ω).stieltjesFunction = (A · ω) :=
    funext (hA.stieltjesFunction_apply ω)
  rw [hA.pathStieltjesMeasure_eq, add_apply, smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton t),
    indicator_of_notMem (fun h : (0 : ℝ≥0) ∈ ({t} : Set ℝ≥0) ↦ ht (mem_singleton_iff.1 h).symm),
    smul_zero, zero_add, StieltjesFunction.measure_singleton, hF, jumpProcess_of_ne_zero A ht]

/-- The total mass of the pathwise Stieltjes measure is $`A_\infty(\omega)=\sup_tA_t(\omega)`$. -/
theorem pathStieltjesMeasure_univ (ω : Ω) :
    pathStieltjesMeasure A ω univ = ⨆ t, ENNReal.ofReal (A t ω) := by
  have hU : (univ : Set ℝ≥0) = ⋃ t : ℝ≥0, Iic t := iUnion_Iic.symm
  rw [hU, Monotone.measure_iUnion (fun s t hst ↦ Iic_subset_Iic.2 hst)]
  simp_rw [hA.pathStieltjesMeasure_Iic]

/-- The pathwise Stieltjes measures form a measurable family. -/
theorem measurable_pathStieltjesMeasure : Measurable (pathStieltjesMeasure A) := by
  refine Measurable.measure_of_isPiSystem_of_iUnion (B := fun n : ℕ ↦ Iic (n : ℝ≥0))
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iic ℝ≥0)) isPiSystem_Iic
    (fun n ↦ ⟨n, rfl⟩) (iUnion_Iic_of_not_bddAbove_range not_bddAbove_range_natCast)
    (fun ω n ↦ by simp [hA.pathStieltjesMeasure_Iic]) ?_
  rintro _ ⟨t, rfl⟩
  simp_rw [hA.pathStieltjesMeasure_Iic]
  exact ENNReal.measurable_ofReal.comp ((hA.stronglyAdapted t).mono (ℱ.le t)).measurable

/-- The pathwise Stieltjes measures of an element of $`\mathcal V^+`$, as a kernel from `Ω` to
`ℝ≥0`. -/
noncomputable def stieltjesKernel : Kernel Ω ℝ≥0 where
  toFun := pathStieltjesMeasure A
  measurable' := hA.measurable_pathStieltjesMeasure

@[simp]
theorem stieltjesKernel_apply (ω : Ω) : hA.stieltjesKernel ω = pathStieltjesMeasure A ω :=
  rfl

/-- The kernel of pathwise Stieltjes measures is s-finite: it is the sum of its restrictions to
the intervals `[n, n + 1)`, which have finite mass at every `ω`. -/
instance isSFiniteKernel_stieltjesKernel : IsSFiniteKernel hA.stieltjesKernel := by
  set D : ℕ → Set ℝ≥0 := fun n ↦ Ico (n : ℝ≥0) (n + 1)
  have hD : ∀ n, MeasurableSet (D n) := fun n ↦ measurableSet_Ico
  have hfin (n : ℕ) (ω : Ω) : IsFiniteMeasure ((hA.stieltjesKernel.restrict (hD n)) ω) := by
    rw [Kernel.restrict_apply]
    refine isFiniteMeasure_restrict.2 (ne_top_of_le_ne_top ?_
      (measure_mono (t := Iic ((n : ℝ≥0) + 1)) fun x hx ↦ hx.2.le))
    simp [hA.pathStieltjesMeasure_Iic]
  have := fun n ↦ (hA.stieltjesKernel.restrict (hD n)).isSFiniteKernel_of_isFiniteMeasure
  have hU : ⋃ n, D n = univ := by
    simpa [D] using iUnion_Ico_map_succ_eq_Ici (fun n ↦ Nat.cast_le.2 bot_le)
      not_bddAbove_range_natCast
  have hdisj : Pairwise (Function.onFun Disjoint D) := by
    simpa [D] using Nat.mono_cast.pairwise_disjoint_on_Ico_succ (β := ℝ≥0)
  have hsum : Kernel.sum (fun n ↦ hA.stieltjesKernel.restrict (hD n)) = hA.stieltjesKernel := by
    ext ω : 1
    simp_rw [Kernel.sum_apply, Kernel.restrict_apply]
    rw [← Measure.restrict_iUnion hdisj hD, hU, Measure.restrict_univ]
  rw [← hsum]
  infer_instance

end IsIncreasingProcess

/-! ### The Doléans measure -/

/-- **The Doléans measure** $`M^P_A`$ of Jacod (1.32): the measure on `ℝ≥0 × Ω`, with its
product σ-algebra, that is the `P`-mixture of the pathwise Stieltjes measures
$`dA(\omega)\otimes\delta_\omega`$. For $`A\in\mathcal V^+`$ it integrates a nonnegative measurable
`X` to $`E\int_{[0,\infty[}X_s\,dA_s`$
(`MeasureTheory.IsIncreasingProcess.lintegral_doleansMeasure`).
For other processes the pathwise measures need not form a measurable family and the value is
not meaningful. -/
noncomputable def doleansMeasure (A : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Measure (ℝ≥0 × Ω) :=
  P.bind fun ω ↦ (pathStieltjesMeasure A ω).map (·, ω)

namespace IsIncreasingProcess

variable (hA : IsIncreasingProcess ℱ A)
include hA

/-- The family of measures `dA(ω) ⊗ δ_ω` is measurable. -/
private theorem measurable_map_prodMk :
    Measurable fun ω ↦ (pathStieltjesMeasure A ω).map (·, ω) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
  have h := Kernel.measurable_kernel_prodMk_left (κ := hA.stieltjesKernel) (measurable_swap hS)
  convert h using 1
  ext ω
  rw [Measure.map_apply measurable_prodMk_right hS, stieltjesKernel_apply]
  rfl

/-- The Doléans measure of a measurable set `S` is the expectation of the pathwise Stieltjes
measure of its sections. -/
theorem doleansMeasure_apply {S : Set (ℝ≥0 × Ω)} (hS : MeasurableSet S) :
    doleansMeasure A P S = ∫⁻ ω, pathStieltjesMeasure A ω ((·, ω) ⁻¹' S) ∂P := by
  rw [doleansMeasure, Measure.bind_apply hS hA.measurable_map_prodMk.aemeasurable]
  simp_rw [Measure.map_apply measurable_prodMk_right hS]

/-- **Jacod (1.32)**: $`M^P_A(X)=E\int_{[0,\infty[}X_s\,dA_s`$ for every nonnegative measurable
`X`. -/
theorem lintegral_doleansMeasure {X : ℝ≥0 × Ω → ℝ≥0∞} (hX : Measurable X) :
    ∫⁻ p, X p ∂doleansMeasure A P = ∫⁻ ω, ∫⁻ t, X (t, ω) ∂pathStieltjesMeasure A ω ∂P := by
  rw [doleansMeasure, Measure.lintegral_bind hA.measurable_map_prodMk.aemeasurable
    hX.aemeasurable]
  simp_rw [lintegral_map hX measurable_prodMk_right]

/-- The Doléans measure is the image under `Prod.swap` of the composition-product of `P` with
the kernel of pathwise Stieltjes measures. -/
theorem doleansMeasure_eq_map_compProd [SFinite P] :
    doleansMeasure A P = (P ⊗ₘ hA.stieltjesKernel).map Prod.swap := by
  ext S hS
  rw [hA.doleansMeasure_apply hS, Measure.map_apply measurable_swap hS,
    Measure.compProd_apply (measurable_swap hS)]
  rfl

/-- The Doléans measure of a measurable rectangle `I ×ˢ F` is $`E(dA(I)\mathbf 1_F)`$. -/
private theorem doleansMeasure_prod {I : Set ℝ≥0} (hI : MeasurableSet I) {F : Set Ω}
    (hF : MeasurableSet F) :
    doleansMeasure A P (I ×ˢ F) = ∫⁻ ω in F, pathStieltjesMeasure A ω I ∂P := by
  rw [hA.doleansMeasure_apply (hI.prod hF), ← lintegral_indicator hF]
  refine lintegral_congr fun ω ↦ ?_
  by_cases hω : ω ∈ F
  · rw [mk_preimage_prod_left hω, indicator_of_mem hω]
  · rw [mk_preimage_prod_left_eq_empty hω, indicator_of_notMem hω, measure_empty]

/-- **Jacod 1.33(c)**: $`M^P_A([0,t]\times F)=E(A_t\mathbf 1_F)`$. -/
theorem doleansMeasure_Iic_prod (t : ℝ≥0) {F : Set Ω} (hF : MeasurableSet F) :
    doleansMeasure A P (Iic t ×ˢ F) = ∫⁻ ω in F, ENNReal.ofReal (A t ω) ∂P := by
  simp_rw [hA.doleansMeasure_prod measurableSet_Iic hF, hA.pathStieltjesMeasure_Iic]

/-- $`M^P_A((s,t]\times F)=E((A_t-A_s)\mathbf 1_F)`$. -/
theorem doleansMeasure_Ioc_prod (s t : ℝ≥0) {F : Set Ω} (hF : MeasurableSet F) :
    doleansMeasure A P (Ioc s t ×ˢ F) = ∫⁻ ω in F, ENNReal.ofReal (A t ω - A s ω) ∂P := by
  simp_rw [hA.doleansMeasure_prod measurableSet_Ioc hF, hA.pathStieltjesMeasure_Ioc]

/-- $`M^P_A(\{0\}\times F)=E(A_0\mathbf 1_F)`$: with $`A_{0-}=0`$, the atom at time `0` is
$`A_0`$. -/
theorem doleansMeasure_singleton_zero_prod {F : Set Ω} (hF : MeasurableSet F) :
    doleansMeasure A P ({0} ×ˢ F) = ∫⁻ ω in F, ENNReal.ofReal (A 0 ω) ∂P := by
  simp_rw [hA.doleansMeasure_prod (measurableSet_singleton 0) hF,
    hA.pathStieltjesMeasure_singleton_zero]

/-- The total mass of the Doléans measure is $`E(A_\infty)`$. -/
theorem doleansMeasure_univ :
    doleansMeasure A P univ = ∫⁻ ω, ⨆ t, ENNReal.ofReal (A t ω) ∂P := by
  rw [hA.doleansMeasure_apply MeasurableSet.univ]
  simp_rw [preimage_univ, hA.pathStieltjesMeasure_univ]

/-- **Jacod 1.33(ii)**: the Doléans measure charges no `P`-evanescent set. The set need not be
measurable. -/
theorem doleansMeasure_eq_zero_of_ae_forall_notMem {S : Set (ℝ≥0 × Ω)}
    (hS : ∀ᵐ ω ∂P, ∀ t, (t, ω) ∉ S) : doleansMeasure A P S = 0 := by
  set N := toMeasurable P {ω | ∃ t, (t, ω) ∈ S}
  have hN0 : P N = 0 := by
    rw [measure_toMeasurable]
    exact measure_eq_zero_iff_ae_notMem.2 (hS.mono fun ω h ⟨t, ht⟩ ↦ h t ht)
  refine measure_mono_null (t := univ ×ˢ N)
    (fun p hp ↦ ⟨mem_univ _, subset_toMeasurable _ _ ⟨p.1, hp⟩⟩) ?_
  rw [hA.doleansMeasure_prod MeasurableSet.univ (measurableSet_toMeasurable _ _)]
  exact setLIntegral_measure_zero _ _ hN0

end IsIncreasingProcess

/-- **Jacod 1.33(i)**: the Doléans measure of an element of $`\mathcal A^+`$ is finite. -/
theorem IsIntegrableIncreasingProcess.isFiniteMeasure_doleansMeasure
    (hA : IsIntegrableIncreasingProcess ℱ A P) : IsFiniteMeasure (doleansMeasure A P) :=
  ⟨by rw [hA.doleansMeasure_univ]; exact hA.lintegral_iSup_lt_top⟩

/-! ### Uniqueness -/

/-- Two right-continuous real functions on `ℝ≥0` that agree on a dense set are equal. -/
private theorem eq_of_isRightContinuous_of_eqOn {f g : ℝ≥0 → ℝ} {D : Set ℝ≥0} (hD : Dense D)
    (hf : IsRightContinuous f) (hg : IsRightContinuous g) (hfg : EqOn f g D) : f = g := by
  funext t
  have : (𝓝[>] t ⊓ 𝓟 D).NeBot := (nhdsGT_basis t).inf_principal_neBot_iff.2 fun u htu ↦ by
    obtain ⟨z, hzD, hz⟩ := hD.exists_between htu
    exact ⟨z, hz, hzD⟩
  exact tendsto_nhds_unique ((hf t).tendsto.mono_left inf_le_left)
    (((hg t).tendsto.mono_left inf_le_left).congr'
      (eventually_inf_principal.2 (Eventually.of_forall fun _ hx ↦ (hfg hx).symm)))

/-- Indistinguishable processes have the same Doléans measure. -/
theorem doleansMeasure_congr (h : A ≡ᵐ[P] B) : doleansMeasure A P = doleansMeasure B P := by
  rw [doleansMeasure, doleansMeasure, Measure.bind, Measure.bind]
  congr 1
  refine Measure.map_congr ?_
  filter_upwards [h] with ω hω
  rw [pathStieltjesMeasure_congr hω]

namespace IsIncreasingProcess

/-- **Uniqueness in Jacod's Theorem 1.33**, Jacod's argument (c): two elements of
$`\mathcal V^+`$ whose Doléans measures agree on the rectangles $`[0,t]\times F`$,
$`F\in\mathcal F_t`$, are indistinguishable, for a finite measure. Integrability is not needed. -/
theorem indist_of_doleansMeasure_Iic_prod_eq [IsFiniteMeasure P] (hA : IsIncreasingProcess ℱ A)
    (hB : IsIncreasingProcess ℱ B)
    (h : ∀ t F, MeasurableSet[ℱ t] F →
      doleansMeasure A P (Iic t ×ˢ F) = doleansMeasure B P (Iic t ×ˢ F)) :
    A ≡ᵐ[P] B := by
  have ht (t : ℝ≥0) : A t =ᵐ[P] B t := by
    have hmA : Measurable[ℱ t] fun ω ↦ ENNReal.ofReal (A t ω) :=
      ENNReal.measurable_ofReal.comp (hA.stronglyAdapted t).measurable
    have hmB : Measurable[ℱ t] fun ω ↦ ENNReal.ofReal (B t ω) :=
      ENNReal.measurable_ofReal.comp (hB.stronglyAdapted t).measurable
    have hae : (fun ω ↦ ENNReal.ofReal (A t ω)) =ᵐ[P.trim (ℱ.le t)]
        fun ω ↦ ENNReal.ofReal (B t ω) :=
      ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hmA hmB fun F hF _ ↦ by
        rw [setLIntegral_trim _ hmA hF, setLIntegral_trim _ hmB hF,
          ← hA.doleansMeasure_Iic_prod t (ℱ.le t F hF),
          ← hB.doleansMeasure_Iic_prod t (ℱ.le t F hF), h t F hF]
    filter_upwards [ae_eq_of_ae_eq_trim hae] with ω hω
    exact (ENNReal.ofReal_eq_ofReal_iff (hA.nonneg t ω) (hB.nonneg t ω)).1 hω
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have hD : ∀ᵐ ω ∂P, ∀ t ∈ D, A t ω = B t ω := (ae_ball_iff hDc).2 fun t _ ↦ ht t
  filter_upwards [hD] with ω hω t
  exact congr_fun (eq_of_isRightContinuous_of_eqOn hDd (hA.isCadlag ω).isRightContinuous
    (hB.isCadlag ω).isRightContinuous hω) t

/-- **Jacod's Theorem 1.33, uniqueness**: for a finite measure, two elements of
$`\mathcal V^+`$ have the same Doléans measure iff they are indistinguishable. -/
theorem doleansMeasure_eq_iff_indist [IsFiniteMeasure P] (hA : IsIncreasingProcess ℱ A)
    (hB : IsIncreasingProcess ℱ B) : doleansMeasure A P = doleansMeasure B P ↔ A ≡ᵐ[P] B :=
  ⟨fun h ↦ hA.indist_of_doleansMeasure_Iic_prod_eq hB fun t F _ ↦ by rw [h],
    doleansMeasure_congr⟩

/-! ### The jump process of an increasing process is optional -/

/-- The jump process $`\Delta A`$ of an element of $`\mathcal V^+`$ is optional. The left-limit
process (with $`A_{0-}=0`$) is the pointwise limit of the delayed processes `A (t - 1/(n+1))`,
which are adapted with nondecreasing right-continuous paths. -/
theorem measurable_optional_jumpProcess (hA : IsIncreasingProcess ℱ A) :
    Measurable[ℱ.optional] (Function.uncurry (jumpProcess A)) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.optional
  have hAo : Measurable (Function.uncurry A) :=
    ℱ.measurable_optional hA.stronglyAdapted.adapted hA.isCadlag
  set c : ℕ → ℝ≥0 := fun n ↦ 1 / ((n : ℝ≥0) + 1)
  have hd (n : ℕ) : Measurable (Function.uncurry fun t ω ↦ A (t - c n) ω) := by
    refine ℱ.measurable_optional (fun t ↦ (hA.stronglyAdapted (t - c n)).measurable.mono
      (ℱ.mono tsub_le_self) le_rfl) fun ω ↦ ?_
    have hmono : Monotone fun t ↦ A (t - c n) ω :=
      fun s t hst ↦ hA.monotone ω (tsub_le_tsub_right hst _)
    refine ⟨fun t ↦ ?_, fun t ↦ ⟨_, hmono.tendsto_nhdsLT t⟩⟩
    exact (continuousWithinAt_Ioi_iff_Ici.1 ((hA.isCadlag ω).isRightContinuous _)).comp
      (continuous_sub_right (c n)).continuousWithinAt fun s (hs : t < s) ↦
        tsub_le_tsub_right hs.le (c n)
  have hz : MeasurableSet {p : ℝ≥0 × Ω | p.1 = 0} := by
    convert (ℱ.measurableSet_optional_Ioi_prod 0 MeasurableSet.univ).compl using 1
    ext p
    simp [pos_iff_ne_zero]
  set Y : ℕ → ℝ≥0 × Ω → ℝ := fun n p ↦ if p.1 = 0 then 0 else A (p.1 - c n) p.2
  have hY (n : ℕ) : Measurable (Y n) := Measurable.ite hz measurable_const (hd n)
  have hlim (p : ℝ≥0 × Ω) : Tendsto (fun n ↦ Y n p) atTop
      (𝓝 (if p.1 = 0 then 0 else Function.leftLim (fun s ↦ A s p.2) p.1)) := by
    obtain ⟨t, ω⟩ := p
    rcases eq_or_ne t 0 with rfl | ht
    · simp only [Y, ↓reduceIte]
      exact tendsto_const_nhds
    · simp only [Y, ht, ↓reduceIte]
      refine ((hA.isCadlag ω).tendsto_nhdsLT_leftLim t).comp (tendsto_nhdsWithin_iff.2
        ⟨?_, Eventually.of_forall fun n ↦ tsub_lt_self (pos_iff_ne_zero.2 ht) (by positivity)⟩)
      simpa only [tsub_zero] using (tendsto_const_nhds (x := t)).sub
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
  have hL := measurable_of_tendsto_metrizable hY (tendsto_pi_nhds.2 hlim)
  exact hAo.sub hL

end IsIncreasingProcess

end MeasureTheory
