/-
Copyright (c) 2026 C. Vuong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: C. Vuong
-/
module

public import Mathlib.Probability.Process.Predictable
public import Mathlib.Topology.EMetricSpace.VariationOnFromTo
public import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Processes of finite variation and their variation process

The classes $`\mathcal V^+`$ and $`\mathcal V`$ (0.31–0.33) and Lemma 1.35 of J. Jacod,
*Calcul stochastique et problèmes de martingales*, Lecture Notes in Mathematics 714, Springer,
1979, doi:10.1007/BFb0064907, for real-valued processes indexed by `ℝ≥0`.

Lemma 1.35: every $`A\in\mathcal V`$ decomposes uniquely as $`A=B-C`$ with $`B,C\in\mathcal V^+`$
and $`B+C=\int_0^\cdot\lvert dA_s\rvert`$; if $`A`$ is predictable, so are $`B`$ and $`C`$.

## Conventions

* Jacod's classes consist of processes up to $`P`$-indistinguishability, with the regularity of
  $`P`$-almost every path. Here the predicates bear on one process, every path is regular, and no
  measure is involved.
* Jacod's increasing processes (0.31) take values in $`[0,\infty]`$, are right-continuous and
  **need not vanish at time `0`**; $`\mathcal V^+`$ (0.32) asks them to be adapted and finite.
  Here they are real-valued and nonnegative with càdlàg paths; for nondecreasing real paths,
  right-continuity already gives càdlàg (Mathlib's `Monotone.tendsto_nhdsLT` gives the left
  limits). $`\mathcal V`$ (0.33) is $`\mathcal V^+-\mathcal V^+`$, the adapted right-continuous
  processes of finite variation on every compact; here with càdlàg paths, and again $`A_0`$ is
  arbitrary.
* With Jacod's convention $`A_{0-}=0`$, the variation process is
  $`\int_0^t\lvert dA_s\rvert=\lvert A_0\rvert+\mathrm{Var}_{[0,t]}(A)`$, so its value at `0`
  is $`\lvert A_0\rvert`$ (0.33).
* `MeasureTheory.variationProcess A t ω` is $`\lvert A_0(\omega)\rvert`$ plus the variation of
  the path on `[0, t]` converted to a real number by `ENNReal.toReal`, which sends `∞` to `0`
  (`MeasureTheory.variationProcess_eq`). Where that variation is infinite, the value is
  $`\lvert A_0(\omega)\rvert`$; it is Jacod's $`\int_0^t\lvert dA_s\rvert`$ only for paths of
  finite variation on `[0, t]`.

## Main definitions

* `MeasureTheory.IsIncreasingProcess ℱ A`: $`A\in\mathcal V^+`$.
* `MeasureTheory.IsFiniteVariationProcess ℱ A`: $`A\in\mathcal V`$.
* `MeasureTheory.variationProcess A`: the process
  $`\lvert A_0\rvert+\mathrm{Var}_{[0,t]}(A)`$, with an infinite variation counted as `0`; it is
  $`\int_0^\cdot\lvert dA_s\rvert`$ for paths of locally bounded variation.

## Main results

* `IsRightContinuous.eVariationOn_Icc_zero_eq_iSup`: the variation on `[0, t]` of a
  right-continuous function is a supremum of sums over the dyadic points of `[0, t]` and `t`.
* `MeasureTheory.StronglyAdapted.variationProcess`,
  `MeasureTheory.IsStronglyPredictable.variationProcess`: the variation process of an adapted
  (resp. predictable) process with right-continuous paths is adapted (resp. predictable), with
  no finiteness assumption on the variation, so with an infinite variation counted as `0`. The
  predictable case contains Tau Ceti's continuous case
  `MeasureTheory.StronglyAdapted.isStronglyPredictable_variationOnFromTo`.
* `MeasureTheory.isFiniteVariationProcess_iff_exists_isIncreasingProcess_sub`:
  $`\mathcal V=\mathcal V^+-\mathcal V^+`$ (0.33).
* `MeasureTheory.IsFiniteVariationProcess.existsUnique_isIncreasingProcess_sub`: Lemma 1.35,
  existence and uniqueness; the decomposition is
  $`B=(\int_0^\cdot\lvert dA_s\rvert+A)/2`$, $`C=(\int_0^\cdot\lvert dA_s\rvert-A)/2`$.
* `MeasureTheory.IsFiniteVariationProcess.isStronglyPredictable_of_sub_eq`: Lemma 1.35, the
  predictable case.

## Implementation notes

Jacod proves the predictable case through $`D=D_-+\Delta D`$ with $`\Delta D=\lvert\Delta A\rvert`$.
Here $`D_t`$ is a supremum of dyadic sums of the stopped processes
$`(t,\omega)\mapsto A_{t\wedge c}(\omega)`$, $`c`$ deterministic, which are predictable when
$`A`$ is (`MeasureTheory.Filtration.measurable_predictable_min_const`). The same sums give
adaptedness.
-/

@[expose] public section

open Filter Set
open scoped NNReal ENNReal Topology

/-! ### The variation of a right-continuous function as a supremum of dyadic sums -/

namespace IsRightContinuous

variable {E : Type*} [PseudoEMetricSpace E] {f : ℝ≥0 → E}

/-- The variation on `[0, t]` of a right-continuous function is the supremum over `N` of its
variation sums over the points `min t (k / 2 ^ N)`, `k ≤ N * 2 ^ N`: the dyadic points of level `N`
in `[0, t]`, and `t` itself once `t ≤ N`. -/
theorem eVariationOn_Icc_zero_eq_iSup (hf : IsRightContinuous f) (t : ℝ≥0) :
    eVariationOn f (Icc 0 t) = ⨆ N : ℕ, ∑ k ∈ Finset.range (N * 2 ^ N),
      edist (f (min t (((k + 1 : ℕ) : ℝ≥0) / 2 ^ N))) (f (min t ((k : ℝ≥0) / 2 ^ N))) := by
  have h2 : ∀ N : ℕ, (0 : ℝ≥0) < 2 ^ N := fun N => pow_pos two_pos N
  -- The dyadic points of level `N` in `[0, t]`.
  set d : ℕ → ℕ → ℝ≥0 := fun N k => min t ((k : ℝ≥0) / 2 ^ N)
  have hd : ∀ N, Monotone (d N) := fun N k l hkl => min_le_min_left _ (by gcongr)
  refine le_antisymm ?_ (iSup_le fun N => eVariationOn.sum_le (hd N) fun k =>
    ⟨zero_le, min_le_left _ _⟩)
  -- Move each point `x` to the right, to the next dyadic point `w N x` of level `N` (or to `t`).
  -- By right-continuity, `f` is the pointwise limit on `[0, t]` of the `f ∘ w N`, whose
  -- variation is at most the `N`-th dyadic sum once `t ≤ N`; the variation is lower
  -- semicontinuous under pointwise convergence.
  set w : ℕ → ℝ≥0 → ℝ≥0 := fun N x => d N ⌈x * 2 ^ N⌉₊
  have hw : ∀ x ∈ Icc 0 t, Tendsto (fun N => f (w N x)) atTop (𝓝 (f x)) := by
    intro x hx
    have hge : ∀ N, x ≤ w N x := fun N => le_min hx.2 ((le_div_iff₀ (h2 N)).2 (Nat.le_ceil _))
    have hle : ∀ N, w N x ≤ x + 2⁻¹ ^ N := fun N => (min_le_right _ _).trans <| by
      rw [div_le_iff₀ (h2 N), add_mul, inv_pow, inv_mul_cancel₀ (h2 N).ne']
      exact (Nat.ceil_lt_add_one zero_le).le
    have h0 := (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 2⁻¹) (by norm_num)).const_add x
    rw [add_zero] at h0
    exact (continuousWithinAt_Ioi_iff_Ici.1 (hf x)).tendsto.comp <| tendsto_nhdsWithin_iff.2
      ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 hge hle, .of_forall hge⟩
  refine (TauCeti.eVariationOn_le_liminf_of_eventually_le (F := fun N => f ∘ w N) ?_ hw).trans_eq
    (liminf_const _)
  filter_upwards [eventually_ge_atTop ⌈t⌉₊] with N hN
  have hwd : MapsTo (w N) (Icc 0 t) (d N '' Iic (N * 2 ^ N)) := by
    refine fun x hx => ⟨⌈x * 2 ^ N⌉₊, ?_, rfl⟩
    rw [mem_Iic, Nat.ceil_le]
    push_cast
    gcongr
    exact hx.2.trans ((Nat.le_ceil t).trans (by exact_mod_cast hN))
  calc eVariationOn (f ∘ w N) (Icc 0 t)
      ≤ eVariationOn f (d N '' Iic (N * 2 ^ N)) :=
        eVariationOn.comp_le_of_monotoneOn f (w N)
          (fun x _ y _ hxy => hd N (Nat.ceil_mono (by gcongr))) hwd
    _ ≤ _ := by
        rw [eVariationOn.image_range_of_monotone f (hd N)]
        exact le_iSup_of_le N (Finset.sum_congr rfl fun k _ => edist_comm _ _).le

end IsRightContinuous

/-! ### Càdlàg paths -/

namespace LocallyBoundedVariationOn

variable {α E : Type*} [LinearOrder α] [TopologicalSpace α] [OrderTopology α]
  [PseudoMetricSpace E] {f : α → E}

/-- The cumulative variation of a càdlàg function of locally bounded variation is càdlàg. -/
theorem isCadlag_variationOnFromTo (hf : LocallyBoundedVariationOn f univ) (hc : IsCadlag f)
    (a : α) : IsCadlag (variationOnFromTo f univ a) where
  isRightContinuous b := by
    have h := variationOnFromTo.tendsto_right (l := f b) (mem_univ a) (mem_univ b) hf
      (by simpa only [univ_inter] using (hc.isRightContinuous b).tendsto)
    simpa only [ContinuousWithinAt, univ_inter, dist_self, add_zero] using h
  tendsto_nhdsLT b := by
    obtain ⟨l, hl⟩ := hc.tendsto_nhdsLT b
    have h := variationOnFromTo.tendsto_left (l := l) (mem_univ a) (mem_univ b) hf
      (by simpa only [univ_inter] using hl)
    exact ⟨_, by simpa only [univ_inter] using h⟩

end LocallyBoundedVariationOn

namespace MeasureTheory

variable {Ω E : Type*} {m : MeasurableSpace Ω}

/-! ### Measurability of the variation -/

section Measurability

variable [PseudoEMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [SecondCountableTopology E]

/-- The variation on `[0, t]` of a process with right-continuous paths is measurable for any
σ-algebra for which the values at times `s ≤ t` are measurable. No finiteness is assumed. -/
theorem measurable_eVariationOn_Icc_zero {mΩ : MeasurableSpace Ω} {X : ℝ≥0 → Ω → E}
    {t : ℝ≥0} (hX : ∀ s ≤ t, Measurable[mΩ] (X s)) (hc : ∀ ω, IsRightContinuous (X · ω)) :
    Measurable[mΩ] fun ω => eVariationOn (X · ω) (Icc 0 t) := by
  simp_rw [fun ω => (hc ω).eVariationOn_Icc_zero_eq_iSup t]
  exact Measurable.iSup fun N => Finset.measurable_sum _ fun k _ =>
    (hX _ (min_le_left _ _)).edist (hX _ (min_le_left _ _))

/-- Stopping at a deterministic time preserves predictability: the map
`(t, ω) ↦ (min t c, ω)` is measurable from the predictable σ-algebra to itself. -/
theorem Filtration.measurable_predictable_min_const {ι : Type*} [LinearOrder ι] [OrderBot ι]
    (ℱ : Filtration ι m) (c : ι) :
    Measurable[ℱ.predictable, ℱ.predictable] fun p : ι × Ω => (min p.1 c, p.2) := by
  refine @measurable_generateFrom _ _ ℱ.predictable _ _ ?_
  rintro - (⟨A, hA, rfl⟩ | ⟨i, A, hA, rfl⟩)
  · rcases eq_bot_or_bot_lt c with rfl | hc
    · -- Stopped at `⊥`, the preimage is `univ ×ˢ A = {⊥} ×ˢ A ∪ Ioi ⊥ ×ˢ A`.
      convert (measurableSet_predictable_singleton_bot_prod hA).union
        (measurableSet_predictable_Ioi_prod hA) using 1
      rw [← union_prod, ← insert_eq, insert_Ioi, Ici_bot]
      ext
      simp
    · convert measurableSet_predictable_singleton_bot_prod hA using 1
      ext
      simp [min_eq_bot, hc.ne']
  · by_cases hic : i < c
    · convert measurableSet_predictable_Ioi_prod hA using 1
      ext
      simp [lt_min_iff, hic]
    · convert @MeasurableSet.empty _ ℱ.predictable
      ext
      simp [lt_min_iff, hic]

/-- If a process with right-continuous paths is measurable for the predictable σ-algebra, so is
its variation `(t, ω) ↦ eVariationOn (X · ω) (Icc 0 t)`. No finiteness is assumed. -/
theorem measurable_predictable_eVariationOn_Icc_zero {ℱ : Filtration ℝ≥0 m}
    {X : ℝ≥0 → Ω → E} (hX : Measurable[ℱ.predictable] (Function.uncurry X))
    (hc : ∀ ω, IsRightContinuous (X · ω)) :
    Measurable[ℱ.predictable] fun p : ℝ≥0 × Ω => eVariationOn (X · p.2) (Icc 0 p.1) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  simp_rw [fun t ω => (hc ω).eVariationOn_Icc_zero_eq_iSup t]
  exact Measurable.iSup fun N => Finset.measurable_sum _ fun k _ =>
    (hX.comp (ℱ.measurable_predictable_min_const _)).edist
      (hX.comp (ℱ.measurable_predictable_min_const _))

end Measurability

/-! ### The variation process -/

section VariationProcess

variable {ℱ : Filtration ℝ≥0 m} {A : ℝ≥0 → Ω → ℝ} {ω : Ω}

/-- The variation process $`\int_0^t\lvert dA_s\rvert`$ of Jacod (0.33), with the convention
$`A_{0-}=0`$: the jump $`\lvert A_0\rvert`$ at time `0` plus the variation of the path on
`[0, t]`. That variation is taken as a real number by Mathlib's `variationOnFromTo`, that is by
`ENNReal.toReal`, so it counts as `0` where it is infinite and the value there is
$`\lvert A_0\rvert`$. The definition is Jacod's for paths of locally bounded variation. -/
noncomputable def variationProcess (A : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  |A 0 ω| + variationOnFromTo (A · ω) univ 0 t

/-- The variation process in terms of `eVariationOn`. -/
theorem variationProcess_eq (A : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    variationProcess A t ω = |A 0 ω| + (eVariationOn (A · ω) (Icc 0 t)).toReal := by
  rw [variationProcess, variationOnFromTo.eq_of_le _ _ zero_le, univ_inter]

@[simp]
theorem variationProcess_zero (A : ℝ≥0 → Ω → ℝ) (ω : Ω) : variationProcess A 0 ω = |A 0 ω| := by
  simp [variationProcess, variationOnFromTo.self]

/-- The increments of a path are bounded by those of its variation. -/
theorem abs_sub_le_variationProcess_sub (hA : LocallyBoundedVariationOn (A · ω) univ)
    {s t : ℝ≥0} (hst : s ≤ t) :
    |A t ω - A s ω| ≤ variationProcess A t ω - variationProcess A s ω := by
  have := variationOnFromTo.abs_sub_le_sub_of_le hA (mem_univ 0) (mem_univ s) (mem_univ t) hst
  simp only [variationProcess]
  linarith

/-- A path is bounded in absolute value by its variation process. -/
theorem abs_le_variationProcess (hA : LocallyBoundedVariationOn (A · ω) univ) (t : ℝ≥0) :
    |A t ω| ≤ variationProcess A t ω := by
  have h := abs_sub_le_variationProcess_sub hA (zero_le : 0 ≤ t)
  rw [variationProcess_zero] at h
  have := abs_sub_abs_le_abs_sub (A t ω) (A 0 ω)
  linarith

/-- The paths of the variation process are nondecreasing. -/
theorem monotone_variationProcess (hA : LocallyBoundedVariationOn (A · ω) univ) :
    Monotone (variationProcess A · ω) := fun s t hst => by
  have := abs_sub_le_variationProcess_sub hA hst
  have := abs_nonneg (A t ω - A s ω)
  dsimp only
  linarith

/-- The variation process of a càdlàg path of locally bounded variation is càdlàg. -/
theorem isCadlag_variationProcess (hA : LocallyBoundedVariationOn (A · ω) univ)
    (hc : IsCadlag (A · ω)) : IsCadlag (variationProcess A · ω) :=
  IsCadlag.const.fun_add (hA.isCadlag_variationOnFromTo hc 0)

/-- The variation process of an adapted process with right-continuous paths is adapted. No
finiteness of the variation is assumed: where the variation of a path on `[0, t]` is infinite,
`variationProcess A t ω` is $`\lvert A_0(\omega)\rvert`$. -/
theorem StronglyAdapted.variationProcess (hA : StronglyAdapted ℱ A)
    (hc : ∀ ω, IsRightContinuous (A · ω)) : StronglyAdapted ℱ (variationProcess A) := by
  intro t
  have h0 : Measurable[ℱ t] (A 0) := (hA 0).measurable.mono (ℱ.mono zero_le) le_rfl
  have hv := measurable_eVariationOn_Icc_zero (mΩ := ℱ t) (t := t)
    (fun s hs => (hA s).measurable.mono (ℱ.mono hs) le_rfl) hc
  rw [show MeasureTheory.variationProcess A t = fun ω =>
      |A 0 ω| + (eVariationOn (A · ω) (Icc 0 t)).toReal from funext (variationProcess_eq A t)]
  exact ((continuous_abs.measurable.comp h0).add hv.ennreal_toReal).stronglyMeasurable

/-- The variation process $`\lvert A_0\rvert+\mathrm{Var}_{[0,t]}(A)`$ of a predictable process
with right-continuous paths is predictable. No finiteness of the variation is assumed: where the
variation of a path on `[0, t]` is infinite, `variationProcess A t ω` is
$`\lvert A_0(\omega)\rvert`$ (`ENNReal.toReal ∞ = 0`). -/
theorem IsStronglyPredictable.variationProcess (hA : IsStronglyPredictable ℱ A)
    (hc : ∀ ω, IsRightContinuous (A · ω)) : IsStronglyPredictable ℱ (variationProcess A) := by
  have hm : Measurable[ℱ.predictable] (Function.uncurry A) := StronglyMeasurable.measurable hA
  have h0 : Measurable[ℱ.predictable] fun p : ℝ≥0 × Ω => A 0 p.2 := by
    have := hm.comp (ℱ.measurable_predictable_min_const 0)
    simpa [Function.comp_def, Function.uncurry] using this
  have hv := measurable_predictable_eVariationOn_Icc_zero hm hc
  unfold IsStronglyPredictable
  rw [show Function.uncurry (MeasureTheory.variationProcess A) = fun p : ℝ≥0 × Ω =>
      |A 0 p.2| + (eVariationOn (A · p.2) (Icc 0 p.1)).toReal from
    funext fun p => variationProcess_eq A p.1 p.2]
  exact ((continuous_abs.measurable.comp h0).add hv.ennreal_toReal).stronglyMeasurable

/-- Uniqueness in Lemma 1.35 of Jacod (1979), which is algebra: `A = B - C` and
`B + C = variationProcess A` force `B = (variationProcess A + A) / 2` and
`C = (variationProcess A - A) / 2`. -/
theorem eq_of_sub_eq_of_add_eq_variationProcess {B C : ℝ≥0 → Ω → ℝ} (h₁ : A = B - C)
    (h₂ : B + C = variationProcess A) :
    B = (fun t ω => (variationProcess A t ω + A t ω) / 2) ∧
      C = (fun t ω => (variationProcess A t ω - A t ω) / 2) := by
  have e₁ := fun t ω => congrFun (congrFun h₁ t) ω
  have e₂ := fun t ω => congrFun (congrFun h₂ t) ω
  simp only [Pi.sub_apply, Pi.add_apply] at e₁ e₂
  constructor <;> ext t ω <;> linarith [e₁ t ω, e₂ t ω]

/-- If `A` is predictable with right-continuous paths, so is `(variationProcess A + A) / 2`. -/
theorem IsStronglyPredictable.variationProcess_add_div_two (hA : IsStronglyPredictable ℱ A)
    (hc : ∀ ω, IsRightContinuous (A · ω)) :
    IsStronglyPredictable ℱ fun t ω => (MeasureTheory.variationProcess A t ω + A t ω) / 2 :=
  (((StronglyMeasurable.measurable (hA.variationProcess hc)).add
    (StronglyMeasurable.measurable hA)).div_const 2).stronglyMeasurable

/-- If `A` is predictable with right-continuous paths, so is `(variationProcess A - A) / 2`. -/
theorem IsStronglyPredictable.variationProcess_sub_div_two (hA : IsStronglyPredictable ℱ A)
    (hc : ∀ ω, IsRightContinuous (A · ω)) :
    IsStronglyPredictable ℱ fun t ω => (MeasureTheory.variationProcess A t ω - A t ω) / 2 :=
  (((StronglyMeasurable.measurable (hA.variationProcess hc)).sub
    (StronglyMeasurable.measurable hA)).div_const 2).stronglyMeasurable

end VariationProcess

/-! ### The classes $`\mathcal V^+`$ and $`\mathcal V`$ and Lemma 1.35 -/

section Classes

/-- Jacod's class $`\mathcal V^+`$ (0.31–0.32), for one process with every path regular: `A` is
adapted, with càdlàg, nondecreasing, nonnegative real paths. `A 0` need not vanish. -/
structure IsIncreasingProcess (ℱ : Filtration ℝ≥0 m) (A : ℝ≥0 → Ω → ℝ) : Prop where
  stronglyAdapted : StronglyAdapted ℱ A
  isCadlag : ∀ ω, IsCadlag (A · ω)
  monotone : ∀ ω, Monotone (A · ω)
  nonneg : ∀ t ω, 0 ≤ A t ω

/-- Jacod's class $`\mathcal V`$ (0.33), for one process with every path regular: `A` is adapted,
with càdlàg real paths of finite variation on every compact interval. `A 0` need not vanish. -/
structure IsFiniteVariationProcess (ℱ : Filtration ℝ≥0 m) (A : ℝ≥0 → Ω → ℝ) : Prop where
  stronglyAdapted : StronglyAdapted ℱ A
  isCadlag : ∀ ω, IsCadlag (A · ω)
  locallyBoundedVariationOn : ∀ ω, LocallyBoundedVariationOn (A · ω) univ

variable {ℱ : Filtration ℝ≥0 m} {A B C : ℝ≥0 → Ω → ℝ}

/-- The difference of two elements of $`\mathcal V^+`$ is in $`\mathcal V`$. -/
theorem IsIncreasingProcess.isFiniteVariationProcess_sub (hB : IsIncreasingProcess ℱ B)
    (hC : IsIncreasingProcess ℱ C) : IsFiniteVariationProcess ℱ (B - C) where
  stronglyAdapted := hB.stronglyAdapted.sub hC.stronglyAdapted
  isCadlag ω := (hB.isCadlag ω).fun_sub (hC.isCadlag ω)
  locallyBoundedVariationOn ω :=
    ((hB.monotone ω).monotoneOn univ).locallyBoundedVariationOn.sub
      ((hC.monotone ω).monotoneOn univ).locallyBoundedVariationOn

/-- $`\mathcal V^+\subset\mathcal V`$. -/
theorem IsIncreasingProcess.isFiniteVariationProcess (hA : IsIncreasingProcess ℱ A) :
    IsFiniteVariationProcess ℱ A where
  stronglyAdapted := hA.stronglyAdapted
  isCadlag := hA.isCadlag
  locallyBoundedVariationOn ω := ((hA.monotone ω).monotoneOn univ).locallyBoundedVariationOn

namespace IsFiniteVariationProcess

variable (hA : IsFiniteVariationProcess ℱ A)
include hA

/-- The variation process of an element of $`\mathcal V`$ is in $`\mathcal V^+`$. -/
theorem isIncreasingProcess_variationProcess : IsIncreasingProcess ℱ (variationProcess A) where
  stronglyAdapted := hA.stronglyAdapted.variationProcess fun ω => (hA.isCadlag ω).isRightContinuous
  isCadlag ω := isCadlag_variationProcess (hA.locallyBoundedVariationOn ω) (hA.isCadlag ω)
  monotone ω := monotone_variationProcess (hA.locallyBoundedVariationOn ω)
  nonneg t ω := (abs_nonneg _).trans (abs_le_variationProcess (hA.locallyBoundedVariationOn ω) t)

/-- The first part `B = (variationProcess A + A) / 2` of Lemma 1.35 is in $`\mathcal V^+`$. -/
theorem isIncreasingProcess_variationProcess_add_div_two :
    IsIncreasingProcess ℱ fun t ω => (variationProcess A t ω + A t ω) / 2 where
  stronglyAdapted t :=
    (((hA.isIncreasingProcess_variationProcess.stronglyAdapted t).add
      (hA.stronglyAdapted t)).measurable.div_const 2).stronglyMeasurable
  isCadlag ω :=
    ((hA.isIncreasingProcess_variationProcess.isCadlag ω).fun_add
      (hA.isCadlag ω)).fun_continuous_comp (continuous_id.div_const 2)
  monotone ω s t hst := by
    have := abs_sub_le_variationProcess_sub (hA.locallyBoundedVariationOn ω) hst
    have := neg_abs_le (A t ω - A s ω)
    dsimp only
    linarith
  nonneg t ω := by
    have := abs_le_variationProcess (hA.locallyBoundedVariationOn ω) t
    have := neg_abs_le (A t ω)
    linarith

/-- The second part `C = (variationProcess A - A) / 2` of Lemma 1.35 is in $`\mathcal V^+`$. -/
theorem isIncreasingProcess_variationProcess_sub_div_two :
    IsIncreasingProcess ℱ fun t ω => (variationProcess A t ω - A t ω) / 2 where
  stronglyAdapted t :=
    (((hA.isIncreasingProcess_variationProcess.stronglyAdapted t).sub
      (hA.stronglyAdapted t)).measurable.div_const 2).stronglyMeasurable
  isCadlag ω :=
    ((hA.isIncreasingProcess_variationProcess.isCadlag ω).fun_sub
      (hA.isCadlag ω)).fun_continuous_comp (continuous_id.div_const 2)
  monotone ω s t hst := by
    have := abs_sub_le_variationProcess_sub (hA.locallyBoundedVariationOn ω) hst
    have := le_abs_self (A t ω - A s ω)
    dsimp only
    linarith
  nonneg t ω := by
    have := abs_le_variationProcess (hA.locallyBoundedVariationOn ω) t
    have := le_abs_self (A t ω)
    linarith

/-- **Lemma 1.35 of Jacod (1979)**, existence and uniqueness: an element `A` of $`\mathcal V`$ is
`B - C` for exactly one pair `(B, C)` of elements of $`\mathcal V^+`$ with
`B + C = variationProcess A`, namely `B = (variationProcess A + A) / 2` and
`C = (variationProcess A - A) / 2`. -/
theorem existsUnique_isIncreasingProcess_sub :
    ∃! BC : (ℝ≥0 → Ω → ℝ) × (ℝ≥0 → Ω → ℝ),
      IsIncreasingProcess ℱ BC.1 ∧ IsIncreasingProcess ℱ BC.2 ∧ A = BC.1 - BC.2 ∧
        BC.1 + BC.2 = variationProcess A := by
  refine ⟨(fun t ω => (variationProcess A t ω + A t ω) / 2,
    fun t ω => (variationProcess A t ω - A t ω) / 2),
    ⟨hA.isIncreasingProcess_variationProcess_add_div_two,
      hA.isIncreasingProcess_variationProcess_sub_div_two, ?_, ?_⟩, ?_⟩
  · ext t ω
    simp only [Pi.sub_apply]
    ring
  · ext t ω
    simp only [Pi.add_apply]
    ring
  · rintro ⟨B, C⟩ ⟨-, -, h₁, h₂⟩
    obtain ⟨rfl, rfl⟩ := eq_of_sub_eq_of_add_eq_variationProcess h₁ h₂
    rfl

/-- **Lemma 1.35 of Jacod (1979)**, the predictable case: if `A ∈ 𝒱` is predictable, then the
parts `B`, `C` of its decomposition `A = B - C`, `B + C = variationProcess A`, are
predictable. -/
theorem isStronglyPredictable_of_sub_eq (hP : IsStronglyPredictable ℱ A) (h₁ : A = B - C)
    (h₂ : B + C = variationProcess A) :
    IsStronglyPredictable ℱ B ∧ IsStronglyPredictable ℱ C := by
  obtain ⟨rfl, rfl⟩ := eq_of_sub_eq_of_add_eq_variationProcess h₁ h₂
  have hc : ∀ ω, IsRightContinuous (A · ω) := fun ω => (hA.isCadlag ω).isRightContinuous
  exact ⟨hP.variationProcess_add_div_two hc, hP.variationProcess_sub_div_two hc⟩

end IsFiniteVariationProcess

/-- Jacod's definition $`\mathcal V=\mathcal V^+-\mathcal V^+`$ (0.33) agrees with
`IsFiniteVariationProcess`. -/
theorem isFiniteVariationProcess_iff_exists_isIncreasingProcess_sub :
    IsFiniteVariationProcess ℱ A ↔
      ∃ B C, IsIncreasingProcess ℱ B ∧ IsIncreasingProcess ℱ C ∧ A = B - C := by
  refine ⟨fun hA => ?_, ?_⟩
  · obtain ⟨⟨B, C⟩, ⟨hB, hC, h, -⟩, -⟩ := hA.existsUnique_isIncreasingProcess_sub
    exact ⟨B, C, hB, hC, h⟩
  · rintro ⟨B, C, hB, hC, rfl⟩
    exact hB.isFiniteVariationProcess_sub hC

end Classes

end MeasureTheory
