/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.DoleansProjection
public import LeanPool.StochasticAnalysisToolkit.PredictableProjectionMartingale
import LeanPool.KLS.BrownianMotion.StochasticIntegral.Quasimartingale.CadlagModification

/-!
# Existence of the optional and predictable projections (Jacod 1979, Theorem 1.23)

J. Jacod, *Calcul stochastique et problèmes de martingales*, Lecture Notes in Mathematics 714,
Springer (1979), doi:10.1007/BFb0064907, Theorem 1.23 (p. 14), stated there without proof after
C. Dellacherie, *Capacités et processus stochastiques* (1972), and C. Dellacherie and
P.-A. Meyer, *Probabilités et potentiel*: for a measurable process `X`, nonnegative or bounded,
there is an optional (resp. predictable) process `Y`, unique up to indistinguishability, with
$`Y_T=E(X_T\mid\mathcal F_T)`$ (resp. $`Y_T=E(X_T\mid\mathcal F_{T-})`$) on
$`\lbrace T<\infty\rbrace`$ for every stopping time (resp. predictable time) `T`.

This file proves the existence for bounded `X`, and with it the uniqueness of an element of
$`\mathcal A^+`$ given its Doléans measure on the optional σ-field (Theorem 1.33, p. 15). The
projections are defined in `LeanPool.StochasticAnalysisToolkit.Projection`; their uniqueness goes
through the section theorems (Jacod's 1.16), which are not formalised.

This is the only module of the project that imports Lean Pool's KLS project, for the càdlàg
version of a martingale (`ProbabilityTheory.cadlagModifReal`, from
`LeanPool.KLS.BrownianMotion.StochasticIntegral.Quasimartingale.CadlagModification`).

## Setting

* Time is `ℝ≥0`, random times take values in `WithTop ℝ≥0`, and `P` is a finite measure. The
  usual conditions are Mathlib's `𝓕.IsRightContinuous` and `𝓕.IsComplete P`; they are used
  through the càdlàg version of a martingale only.
* `X` is real, bounded and measurable for the product σ-algebra of `ℝ≥0 × Ω`. The nonnegative
  unbounded case of Jacod's statement is not treated.
* The projections are `MeasureTheory.IsOptionalProjection` and
  `MeasureTheory.IsPredictableProjection`: values at `T` are `0` on `{T = ∞}`, and the predictable
  projection is tested at the times announced at every `ω` (Tau Ceti's `TauCeti.IsPredictableTime`).
* No section theorem is used.

## Main results

* `MeasureTheory.exists_isOptionalProjection`: **existence of the optional projection** of a
  bounded measurable process, under the usual conditions.
* `MeasureTheory.exists_isOptionalProjection_mul_of_isCadlag` and
  `MeasureTheory.exists_isOptionalProjection_indicator_Ico_mul`: the elementary processes
  `f(t) Z`, for instance $`\mathbf 1_{[u,v)}(t)\,Z`$, have a càdlàg optional projection.
* `MeasureTheory.exists_isPredictableProjection`: **existence of the predictable projection** of
  a bounded measurable process, under the usual conditions.
* `MeasureTheory.IsIntegrableIncreasingProcess.indist_of_doleansMeasure_optional_eq`:
  **uniqueness in Theorem 1.33 from the optional σ-field**: under the usual conditions, two
  elements of $`\mathcal A^+`$ whose Doléans measures agree on the optional σ-field are
  indistinguishable.

## Proof

For `X t ω = f t * Z ω`, with `f` a bounded Borel function of time and `Z` integrable, let `M` be
the càdlàg version (Lean Pool's `ProbabilityTheory.cadlagModifReal`) of the martingale
$`E(Z\mid\mathcal F_t)`$. The optional projection of `X` is `f(t) M_t`: `M` is in the class
$`\mathcal M`$, optional sampling (Jacod's 1.18,
`MeasureTheory.IsUniformlyIntegrableMartingale.stoppedValueTerminal_ae_eq_condExp`) gives
$`M_T=E(Z\mid\mathcal F_T)`$ on $`\lbrace T<\infty\rbrace`$, and `f(T)` is
$`\mathcal F_T`$-measurable. The predictable projection is `f(t) M_{t-}`, with $`M_{0-}=M_0`$:
at an announced time, $`M_{T-}=E(M_\infty\mid\mathcal F_{T-})`$ on `{0 < T}`
(`MeasureTheory.IsUniformlyIntegrableMartingale.ae_stoppedValueTerminal_leftLim_eq_condExp`, the
core of Jacod's 1.21), $`\mathcal F_{T-}`$ agrees with $`\mathcal F_0`$ on `{T = 0}`, and the
left-limit process is predictable (`MeasureTheory.Adapted.isStronglyPredictable_leftLim`).

The extension to bounded measurable processes is a functional monotone class argument, proved
here from what Mathlib offers: Dynkin's π-λ theorem `MeasurableSpace.induction_on_inter` on the
π-system of measurable rectangles (`generateFrom_prod`, `isPiSystem_prod`) for indicators, then
`MeasureTheory.SimpleFunc.induction` and the bounded approximation
`MeasureTheory.StronglyMeasurable.approxBounded`. Projections pass to uniformly bounded
pointwise limits, the projection of the limit being the `limsup` of the projections, by
conditional bounded convergence: `E(f_n | G) → E(f | G)` almost surely, proved here from
`MeasureTheory.tendsto_of_integral_tendsto_of_antitone` (Mathlib has the `L¹` version
`MeasureTheory.tendsto_condExpL1_of_dominated_convergence` only).

For the uniqueness of `A`, the optional projection `Y` of the indicator of $`[0,t]\times F`$,
$`F\in\mathcal F_t`$, has the same Doléans integrals as that indicator (1.33(iii),
`MeasureTheory.IsOptionalProjection.integral_doleansMeasure_eq_of_abs_le`), and `Y` is optional;
so the Doléans measures agree on these rectangles, which suffices
(`MeasureTheory.IsIncreasingProcess.indist_of_doleansMeasure_Iic_prod_eq`).

## References

* J. Jacod, *Calcul stochastique et problèmes de martingales*, LNM 714, Springer (1979),
  doi:10.1007/BFb0064907, Theorem 1.23 (p. 14), with 1.18 and 1.21, and Theorem 1.33 (p. 15).
* C. Dellacherie, *Capacités et processus stochastiques*, Springer (1972), where Jacod refers for
  the results of his Chapter I stated without proof.
* C. Dellacherie and P.-A. Meyer, *Probabilités et potentiel*, Hermann.
-/

@[expose] public section

open Filter Set Function
open scoped NNReal ENNReal Topology

namespace MeasureTheory

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

section Helpers

/-- The value at a random time, zero where it is infinite, as an indicator. -/
private theorem stoppedValueTerminal_zero_eq_indicator (X : ℝ≥0 → Ω → ℝ)
    (T : Ω → WithTop ℝ≥0) :
    stoppedValueTerminal X 0 T = {ω | T ω ≠ ⊤}.indicator (stoppedValue X T) := by
  funext ω
  by_cases h : T ω = ⊤
  · simp [stoppedValueTerminal_of_eq_top h, h]
  · simp [stoppedValueTerminal_of_ne_top h, h]

private theorem measurable_stoppedValueTerminal_zero {X : ℝ≥0 → Ω → ℝ}
    (hX : Measurable (uncurry X)) {T : Ω → WithTop ℝ≥0} (hT : Measurable T) :
    Measurable (stoppedValueTerminal X 0 T) := by
  rw [stoppedValueTerminal_zero_eq_indicator]
  exact (hX.comp (hT.untopA.prodMk measurable_id)).indicator
    (hT (measurableSet_singleton ⊤).compl)

private theorem abs_stoppedValueTerminal_zero_le {X : ℝ≥0 → Ω → ℝ} {C : ℝ}
    (hC : ∀ t ω, |X t ω| ≤ C) (T : Ω → WithTop ℝ≥0) (ω : Ω) :
    |stoppedValueTerminal X 0 T ω| ≤ |C| := by
  cases h : T ω with
  | top => simp [stoppedValueTerminal_of_eq_top h]
  | coe t =>
    rw [stoppedValueTerminal_of_eq_coe h]
    exact (hC t ω).trans (le_abs_self C)

private theorem integrable_of_abs_le [IsFiniteMeasure P] {f : Ω → ℝ} {C : ℝ}
    (hf : Measurable f) (hC : ∀ ω, |f ω| ≤ C) : Integrable f P :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)

private theorem integrable_stoppedValueTerminal_zero [IsFiniteMeasure P] {X : ℝ≥0 → Ω → ℝ}
    (hX : Measurable (uncurry X)) {C : ℝ} (hC : ∀ t ω, |X t ω| ≤ C) {T : Ω → WithTop ℝ≥0}
    (hT : Measurable T) : Integrable (stoppedValueTerminal X 0 T) P :=
  integrable_of_abs_le (measurable_stoppedValueTerminal_zero hX hT)
    (abs_stoppedValueTerminal_zero_le hC T)

/-- **Conditional bounded convergence**: if `f n → g` pointwise with a uniform bound, then
`E(f n | G) → E(g | G)` almost surely. -/
private theorem ae_tendsto_condExp_of_abs_le [IsFiniteMeasure P] {G : MeasurableSpace Ω}
    (hG : G ≤ m) {f : ℕ → Ω → ℝ} {g : Ω → ℝ} {C : ℝ} (hf : ∀ n, Measurable[m] (f n))
    (hb : ∀ n ω, |f n ω| ≤ C) (hlim : ∀ ω, Tendsto (f · ω) atTop (𝓝 (g ω))) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ P[f n | G] ω) atTop (𝓝 (P[g | G] ω)) := by
  let _ : MeasurableSpace Ω := m
  have hg : Measurable[m] g := measurable_of_tendsto_metrizable hf (tendsto_pi_nhds.2 hlim)
  have hgb (ω : Ω) : |g ω| ≤ C :=
    le_of_tendsto' ((continuous_abs.tendsto _).comp (hlim ω)) fun n ↦ hb n ω
  have hd (k : ℕ) (ω : Ω) : |f k ω - g ω| ≤ C + C :=
    (abs_sub _ _).trans (add_le_add (hb k ω) (hgb ω))
  set h : ℕ → Ω → ℝ := fun n ω ↦ ⨆ k, |f (n + k) ω - g ω|
  have hbdd (n : ℕ) (ω : Ω) : BddAbove (range fun k ↦ |f (n + k) ω - g ω|) :=
    ⟨C + C, by rintro _ ⟨k, rfl⟩; exact hd _ ω⟩
  have hle (n k : ℕ) (ω : Ω) : |f (n + k) ω - g ω| ≤ h n ω := le_ciSup (hbdd n ω) k
  have hh0 (n : ℕ) (ω : Ω) : 0 ≤ h n ω := (abs_nonneg _).trans (hle n 0 ω)
  have hhC (n : ℕ) (ω : Ω) : |h n ω| ≤ C + C := by
    rw [abs_of_nonneg (hh0 n ω)]
    exact ciSup_le fun k ↦ hd _ ω
  have hhm (n : ℕ) : Measurable[m] (h n) :=
    Measurable.iSup fun k ↦ continuous_abs.measurable.comp ((hf _).sub hg)
  have hanti (n : ℕ) (ω : Ω) : h (n + 1) ω ≤ h n ω :=
    ciSup_le fun k ↦ by simpa only [add_assoc, add_comm 1 k] using hle n (k + 1) ω
  have hhlim (ω : Ω) : Tendsto (fun n ↦ h n ω) atTop (𝓝 0) := by
    refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hlim ω) (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hh0 n ω)]
    exact (ciSup_le fun k ↦ (hN (n + k) (by omega)).le).trans_lt (half_lt_self hε)
  have hhi (n : ℕ) : Integrable (h n) P := integrable_of_abs_le (hhm n) (hhC n)
  have hfi (n : ℕ) : Integrable (f n) P := integrable_of_abs_le (hf n) (hb n)
  have hgi : Integrable g P := integrable_of_abs_le hg hgb
  -- `E(h n | G) → 0` almost surely: it decreases and its integral tends to `0`.
  have hc : ∀ᵐ ω ∂P, Tendsto (fun n ↦ P[h n | G] ω) atTop (𝓝 0) := by
    have hint : Tendsto (fun n ↦ ∫ ω, P[h n | G] ω ∂P) atTop (𝓝 (∫ ω, (0 : Ω → ℝ) ω ∂P)) := by
      simp_rw [integral_condExp hG]
      simpa using tendsto_integral_of_dominated_convergence (fun _ ↦ C + C)
        (fun n ↦ (hhm n).aestronglyMeasurable) (integrable_const _)
        (fun n ↦ ae_of_all _ fun ω ↦ hhC n ω) (ae_of_all _ hhlim)
    have hmono : ∀ᵐ ω ∂P, Antitone fun n ↦ P[h n | G] ω := by
      filter_upwards [ae_all_iff.2 fun n ↦ condExp_mono (m := G) (hhi (n + 1)) (hhi n)
        (ae_of_all _ (hanti n))] with ω hω
      exact antitone_nat_of_succ_le hω
    have hpos : ∀ᵐ ω ∂P, ∀ n, (0 : Ω → ℝ) ω ≤ P[h n | G] ω :=
      ae_all_iff.2 fun n ↦ condExp_nonneg (m := G) (ae_of_all _ (hh0 n))
    simpa using tendsto_of_integral_tendsto_of_antitone (fun n ↦ integrable_condExp)
      (integrable_zero _ _ _) hint hmono hpos
  -- `|E(f n | G) - E(g | G)| ≤ E(h n | G)`.
  have hdom : ∀ᵐ ω ∂P, ∀ n, |P[f n | G] ω - P[g | G] ω| ≤ P[h n | G] ω := by
    refine ae_all_iff.2 fun n ↦ ?_
    filter_upwards [condExp_sub (hfi n) hgi G, abs_condExp_ae_le_condExp_abs (μ := P) (m := G)
      (f n - g), condExp_mono (m := G) ((hfi n).sub hgi).abs (hhi n)
        (ae_of_all _ fun ω ↦ by simpa using hle n 0 ω)] with ω hsub habs hmono
    rw [Pi.abs_apply, hsub] at habs
    exact habs.trans hmono
  filter_upwards [hc, hdom] with ω hc hdom
  exact tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (Real.dist_eq _ _).trans_le (hdom n)) hc)

private theorem abs_indicator_one_le {α : Type*} (A : Set α) (x : α) :
    |A.indicator (1 : α → ℝ) x| ≤ 1 := by
  by_cases h : x ∈ A <;> simp [h]

end Helpers

section MonotoneClass

variable (m) in
/-- A bounded process, measurable for the product σ-algebra of `ℝ≥0 × Ω`. -/
private def IsBdd (X : ℝ≥0 → Ω → ℝ) : Prop :=
  Measurable (uncurry X) ∧ ∃ C, ∀ t ω, |X t ω| ≤ C

private theorem isBdd_one : IsBdd m (1 : ℝ≥0 → Ω → ℝ) :=
  ⟨measurable_const, 1, fun _ _ ↦ by simp⟩

private theorem isBdd_indicator {A : Set (ℝ≥0 × Ω)} (hA : MeasurableSet A) :
    IsBdd m fun t ω ↦ A.indicator 1 (t, ω) :=
  ⟨measurable_const.indicator hA, 1, fun t ω ↦ abs_indicator_one_le A (t, ω)⟩

private theorem IsBdd.add {X X' : ℝ≥0 → Ω → ℝ} (h : IsBdd m X) (h' : IsBdd m X') :
    IsBdd m (X + X') := by
  obtain ⟨C, hC⟩ := h.2
  obtain ⟨C', hC'⟩ := h'.2
  exact ⟨h.1.add h'.1, C + C', fun t ω ↦ (abs_add_le _ _).trans (add_le_add (hC t ω) (hC' t ω))⟩

private theorem IsBdd.const_smul {X : ℝ≥0 → Ω → ℝ} (h : IsBdd m X) (c : ℝ) : IsBdd m (c • X) := by
  obtain ⟨C, hC⟩ := h.2
  refine ⟨h.1.const_smul c, |c| * C, fun t ω ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hC t ω) (abs_nonneg c)

/-- **A functional monotone class theorem** for processes: a property of real processes that
holds for the indicators of the rectangles `A × B`, for the constant `1`, and is stable under
sums of bounded measurable processes, scalar multiples and uniformly bounded pointwise limits,
holds for every bounded measurable process. -/
private theorem IsBdd.induction {Q : (ℝ≥0 → Ω → ℝ) → Prop}
    (hrect : ∀ (A : Set ℝ≥0) (B : Set Ω), MeasurableSet A → MeasurableSet B →
      Q fun t ω ↦ (A ×ˢ B).indicator 1 (t, ω))
    (hone : Q 1) (hadd : ∀ ⦃X X'⦄, IsBdd m X → IsBdd m X' → Q X → Q X' → Q (X + X'))
    (hsmul : ∀ (c : ℝ) ⦃X⦄, Q X → Q (c • X))
    (hlim : ∀ ⦃X : ℕ → ℝ≥0 → Ω → ℝ⦄ ⦃X' : ℝ≥0 → Ω → ℝ⦄ ⦃C : ℝ⦄, (∀ n, IsBdd m (X n)) →
      (∀ n t ω, |X n t ω| ≤ C) → (∀ t ω, Tendsto (X · t ω) atTop (𝓝 (X' t ω))) →
      (∀ n, Q (X n)) → Q X')
    {X : ℝ≥0 → Ω → ℝ} (hX : IsBdd m X) : Q X := by
  -- Indicators of measurable sets, by Dynkin's π-λ theorem.
  have hind (A : Set (ℝ≥0 × Ω)) (hA : MeasurableSet A) : Q fun t ω ↦ A.indicator 1 (t, ω) := by
    induction A, hA using MeasurableSpace.induction_on_inter generateFrom_prod.symm
      isPiSystem_prod with
    | empty => simpa [Pi.zero_def] using hsmul 0 hone
    | basic t ht =>
      obtain ⟨A, hA, B, hB, rfl⟩ := ht
      exact hrect A B hA hB
    | compl t htm ih =>
      convert hadd isBdd_one ((isBdd_indicator htm).const_smul (-1)) hone (hsmul (-1) ih) using 1
      funext s ω
      by_cases h : (s, ω) ∈ t <;> simp [h]
    | iUnion f hfd hfm ih =>
      have hUm (n : ℕ) : MeasurableSet (accumulate f n) :=
        .iUnion fun i ↦ .iUnion fun _ ↦ hfm i
      have hU (n : ℕ) : Q fun t ω ↦ (accumulate f n).indicator 1 (t, ω) := by
        induction n with
        | zero => simpa only [accumulate_zero_nat] using ih 0
        | succ n ihn =>
          convert hadd (isBdd_indicator (hUm n)) (isBdd_indicator (hfm (n + 1))) ihn (ih (n + 1))
            using 1
          funext s ω
          rw [accumulate_succ, indicator_union_of_disjoint (disjoint_accumulate hfd n.lt_add_one)]
          rfl
      refine hlim (fun n ↦ isBdd_indicator (hUm n)) (fun n t ω ↦ abs_indicator_one_le _ _)
        (fun t ω ↦ ?_) hU
      rw [← iUnion_accumulate]
      exact (monotone_accumulate.tendsto_indicator _ 1 (t, ω)).mono_right (pure_le_nhds _)
  -- Simple functions.
  have hb (u : SimpleFunc (ℝ≥0 × Ω) ℝ) : IsBdd m fun t ω ↦ u (t, ω) :=
    ⟨u.measurable, u.exists_forall_norm_le.imp fun _ hC t ω ↦ hC (t, ω)⟩
  have hsimple (s : SimpleFunc (ℝ≥0 × Ω) ℝ) : Q fun t ω ↦ s (t, ω) := by
    induction s using SimpleFunc.induction with
    | @const c A hs =>
      convert hsmul c (hind A hs) using 1
      funext t ω
      by_cases h : (t, ω) ∈ A <;> simp [h]
    | @add f g _ hf hg => exact hadd (hb f) (hb g) hf hg
  -- Bounded measurable processes, as bounded pointwise limits of simple functions.
  obtain ⟨C, hC⟩ := hX.2
  have hsm := hX.1.stronglyMeasurable
  refine hlim (X := fun n t ω ↦ hsm.approxBounded |C| n (t, ω)) (C := |C|)
    (fun n ↦ hb _) (fun n t ω ↦ ?_) (fun t ω ↦ ?_) fun n ↦ hsimple _
  · exact hsm.norm_approxBounded_le (abs_nonneg C) n (t, ω)
  · exact hsm.tendsto_approxBounded_of_norm_le ((hC t ω).trans (le_abs_self C))

end MonotoneClass

section Generic

/-- `Y` is a projection of `X` for a σ-algebra `M` on `ℝ≥0 × Ω` and a family `S` of pairs
`(T, G)` of a random time `T` and a σ-algebra `G` on `Ω`: `Y` is `M`-measurable and
`Y_T = E(X_T | G)` almost surely, where `X_T` and `Y_T` vanish on `{T = ∞}`. -/
private structure IsProj (M : MeasurableSpace (ℝ≥0 × Ω))
    (S : Set ((Ω → WithTop ℝ≥0) × MeasurableSpace Ω)) (P : Measure Ω)
    (X Y : ℝ≥0 → Ω → ℝ) : Prop where
  measurable : Measurable[M] (uncurry Y)
  ae_eq : ∀ p ∈ S, stoppedValueTerminal Y 0 p.1 =ᵐ[P] P[stoppedValueTerminal X 0 p.1 | p.2]

variable {M : MeasurableSpace (ℝ≥0 × Ω)} {S : Set ((Ω → WithTop ℝ≥0) × MeasurableSpace Ω)}
  {X X' Y Y' : ℝ≥0 → Ω → ℝ}

private theorem stoppedValueTerminal_zero_map₂ (F : ℝ → ℝ → ℝ) (hF : F 0 0 = 0)
    (X X' : ℝ≥0 → Ω → ℝ) (T : Ω → WithTop ℝ≥0) :
    stoppedValueTerminal (fun t ω ↦ F (X t ω) (X' t ω)) 0 T =
      fun ω ↦ F (stoppedValueTerminal X 0 T ω) (stoppedValueTerminal X' 0 T ω) := by
  funext ω
  cases h : T ω with
  | top => simp [stoppedValueTerminal_of_eq_top h, hF]
  | coe t => simp [stoppedValueTerminal_of_eq_coe h]

private theorem IsProj.one (hS : ∀ p ∈ S, p.2 ≤ m ∧ Measurable[p.2] p.1) [IsFiniteMeasure P] :
    IsProj M S P 1 1 where
  measurable := measurable_const
  ae_eq p hp := by
    have hA : MeasurableSet[p.2] {ω | p.1 ω ≠ ⊤} := (hS p hp).2 (measurableSet_singleton ⊤).compl
    rw [stoppedValueTerminal_zero_eq_indicator]
    exact (EventuallyEq.of_eq (condExp_of_stronglyMeasurable (f := {ω | p.1 ω ≠ ⊤}.indicator 1)
      (hS p hp).1 (stronglyMeasurable_const.indicator hA)
      ((integrable_const 1).indicator ((hS p hp).1 _ hA)))).symm

private theorem IsProj.add (hS : ∀ p ∈ S, p.2 ≤ m ∧ Measurable[p.2] p.1) [IsFiniteMeasure P]
    (hX : IsBdd m X) (hX' : IsBdd m X') (h : IsProj M S P X Y) (h' : IsProj M S P X' Y') :
    IsProj M S P (X + X') (Y + Y') where
  measurable := h.measurable.add h'.measurable
  ae_eq p hp := by
    have hT : Measurable p.1 := (hS p hp).2.mono (hS p hp).1 le_rfl
    obtain ⟨C, hC⟩ := hX.2
    obtain ⟨C', hC'⟩ := hX'.2
    have e (Z Z' : ℝ≥0 → Ω → ℝ) := stoppedValueTerminal_zero_map₂ (· + ·) (add_zero 0) Z Z' p.1
    rw [show X + X' = fun t ω ↦ X t ω + X' t ω from rfl,
      show Y + Y' = fun t ω ↦ Y t ω + Y' t ω from rfl, e, e]
    filter_upwards [h.ae_eq p hp, h'.ae_eq p hp,
      condExp_add (integrable_stoppedValueTerminal_zero hX.1 hC hT)
        (integrable_stoppedValueTerminal_zero hX'.1 hC' hT) p.2] with ω h1 h2 h3
    rw [h1, h2]
    exact h3.symm

private theorem IsProj.const_smul (c : ℝ) (h : IsProj M S P X Y) :
    IsProj M S P (c • X) (c • Y) where
  measurable := h.measurable.const_smul c
  ae_eq p hp := by
    have e (Z : ℝ≥0 → Ω → ℝ) :=
      stoppedValueTerminal_zero_map₂ (fun x _ ↦ c * x) (mul_zero c) Z Z p.1
    rw [show c • X = fun t ω ↦ c * X t ω from rfl, show c • Y = fun t ω ↦ c * Y t ω from rfl,
      e, e]
    filter_upwards [h.ae_eq p hp, condExp_smul c (stoppedValueTerminal X 0 p.1) p.2]
      with ω h1 h2
    rw [h1]
    exact h2.symm

private theorem IsProj.of_tendsto (hS : ∀ p ∈ S, p.2 ≤ m ∧ Measurable[p.2] p.1) [IsFiniteMeasure P]
    {X : ℕ → ℝ≥0 → Ω → ℝ} {X' : ℝ≥0 → Ω → ℝ} {C : ℝ} {Y : ℕ → ℝ≥0 → Ω → ℝ}
    (hX : ∀ n, IsBdd m (X n)) (hC : ∀ n t ω, |X n t ω| ≤ C)
    (hlim : ∀ t ω, Tendsto (X · t ω) atTop (𝓝 (X' t ω))) (h : ∀ n, IsProj M S P (X n) (Y n)) :
    IsProj M S P X' fun t ω ↦ limsup (fun n ↦ Y n t ω) atTop where
  measurable := Measurable.limsup fun n ↦ (h n).measurable
  ae_eq p hp := by
    have hT : Measurable p.1 := (hS p hp).2.mono (hS p hp).1 le_rfl
    have hval (ω : Ω) : stoppedValueTerminal (fun t ω ↦ limsup (fun n ↦ Y n t ω) atTop) 0 p.1 ω =
        limsup (fun n ↦ stoppedValueTerminal (Y n) 0 p.1 ω) atTop := by
      cases h : p.1 ω with
      | top => simp [stoppedValueTerminal_of_eq_top h]
      | coe t => simp [stoppedValueTerminal_of_eq_coe h]
    have hconv := ae_tendsto_condExp_of_abs_le (P := P) (hS p hp).1
      (f := fun n ↦ stoppedValueTerminal (X n) 0 p.1) (g := stoppedValueTerminal X' 0 p.1)
      (fun n ↦ measurable_stoppedValueTerminal_zero (hX n).1 hT)
      (fun n ω ↦ abs_stoppedValueTerminal_zero_le (hC n) p.1 ω) fun ω ↦ by
        cases h : p.1 ω with
        | top => simp [stoppedValueTerminal_of_eq_top h]
        | coe t => simpa [stoppedValueTerminal_of_eq_coe h] using hlim t ω
    filter_upwards [hconv, ae_all_iff.2 fun n ↦ (h n).ae_eq p hp] with ω hω hn
    rw [hval, show (fun n ↦ stoppedValueTerminal (Y n) 0 p.1 ω) =
      fun n ↦ P[stoppedValueTerminal (X n) 0 p.1 | p.2] ω from funext hn]
    exact hω.limsup_eq

/-- **Existence of projections by monotone class**: if the indicators of the rectangles
`A × B` have projections, every bounded measurable process has one. -/
private theorem IsProj.exists_of_isBdd (hS : ∀ p ∈ S, p.2 ≤ m ∧ Measurable[p.2] p.1)
    [IsFiniteMeasure P]
    (hrect : ∀ (A : Set ℝ≥0) (B : Set Ω), MeasurableSet A → MeasurableSet B →
      ∃ Y, IsProj M S P (fun t ω ↦ (A ×ˢ B).indicator 1 (t, ω)) Y)
    (hX : IsBdd m X) : ∃ Y, IsProj M S P X Y :=
  IsBdd.induction (Q := fun X ↦ ∃ Y, IsProj M S P X Y) hrect ⟨1, IsProj.one hS⟩
    (fun _ _ hX hX' ⟨Y, h⟩ ⟨Y', h'⟩ ↦ ⟨Y + Y', h.add hS hX hX' h'⟩)
    (fun c _ ⟨Y, h⟩ ↦ ⟨c • Y, h.const_smul c⟩)
    (fun _ _ _ hX hC hlim h ↦ ⟨_, IsProj.of_tendsto hS hX hC hlim fun n ↦ (h n).choose_spec⟩) hX

/-- **Elementary projections**: if `N_T = E(Z 1_{T<∞} | G)` almost surely at every pair `(T, G)`
of `S` and `f` is a bounded measurable function of time, then `f(t) N_t` is a projection of
`f(t) Z`. -/
private theorem isProj_mul (hS : ∀ p ∈ S, p.2 ≤ m ∧ Measurable[p.2] p.1)
    {f : ℝ≥0 → ℝ} {c : ℝ} (hf : Measurable f) (hfc : ∀ t, |f t| ≤ c) {Z : Ω → ℝ}
    (hZ : Integrable Z P) {N : ℝ≥0 → Ω → ℝ} (hfM : Measurable[M] fun p : ℝ≥0 × Ω ↦ f p.1)
    (hNM : Measurable[M] (uncurry N))
    (hN : ∀ p ∈ S, stoppedValueTerminal N 0 p.1 =ᵐ[P] P[{ω | p.1 ω ≠ ⊤}.indicator Z | p.2]) :
    IsProj M S P (fun t ω ↦ f t * Z ω) (fun t ω ↦ f t * N t ω) where
  measurable := hfM.mul hNM
  ae_eq p hp := by
    obtain ⟨hG, hT⟩ := hS p hp
    set g : Ω → ℝ := fun ω ↦ f (p.1 ω).untopA
    have hg : StronglyMeasurable[p.2] g := (hf.comp hT.untopA).stronglyMeasurable
    have e (V : ℝ≥0 → Ω → ℝ) : stoppedValueTerminal (fun t ω ↦ f t * V t ω) 0 p.1 =
        g * stoppedValueTerminal V 0 p.1 := by
      simp only [stoppedValueTerminal_zero_eq_indicator]
      exact funext fun ω ↦ indicator_mul_right _ _ _
    have eZ : stoppedValueTerminal (fun _ ω ↦ Z ω) 0 p.1 = {ω | p.1 ω ≠ ⊤}.indicator Z :=
      stoppedValueTerminal_zero_eq_indicator _ _
    have hint : Integrable ({ω | p.1 ω ≠ ⊤}.indicator Z) P :=
      hZ.indicator (hG _ (hT (measurableSet_singleton ⊤).compl))
    have hgint : Integrable (g * {ω | p.1 ω ≠ ⊤}.indicator Z) P :=
      hint.bdd_mul (hg.mono hG).aestronglyMeasurable (c := c) (ae_of_all _ fun ω ↦ hfc _)
    rw [e N, e fun _ ω ↦ Z ω, eZ]
    filter_upwards [hN p hp, condExp_mul_of_stronglyMeasurable_left hg hgint hint] with ω h1 h2
    rw [Pi.mul_apply, h1, h2, Pi.mul_apply]

end Generic

section CadlagCondExp

variable {𝓕 : Filtration ℝ≥0 m}

/-- The càdlàg version (Lean Pool's `ProbabilityTheory.cadlagModifReal`) of the martingale
`t ↦ E(Z | 𝓕 t)`. -/
private noncomputable def cadlagCondExp (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (Z : Ω → ℝ) :
    ℝ≥0 → Ω → ℝ :=
  ProbabilityTheory.cadlagModifReal fun t ↦ P[Z | 𝓕 t]

private theorem isCadlag_cadlagCondExp (Z : Ω → ℝ) (ω : Ω) :
    IsCadlag (cadlagCondExp 𝓕 P Z · ω) :=
  ProbabilityTheory.isCadlag_cadlagModifReal ω

variable [IsFiniteMeasure P] [𝓕.IsRightContinuous]

private theorem cadlagCondExp_ae_eq (Z : Ω → ℝ) (t : ℝ≥0) :
    cadlagCondExp 𝓕 P Z t =ᵐ[P] P[Z | 𝓕 t] :=
  (martingale_condExp Z 𝓕 P).cadlagModifReal_ae_eq t

variable [𝓕.IsComplete P]

private theorem stronglyAdapted_cadlagCondExp (Z : Ω → ℝ) :
    StronglyAdapted 𝓕 (cadlagCondExp 𝓕 P Z) :=
  ProbabilityTheory.stronglyAdapted_cadlagModifReal (martingale_condExp Z 𝓕 P).isRealQuasimartingale

private theorem isUniformlyIntegrableMartingale_cadlagCondExp {Z : Ω → ℝ} (hZ : Integrable Z P) :
    IsUniformlyIntegrableMartingale (cadlagCondExp 𝓕 P Z) 𝓕 P :=
  isUniformlyIntegrableMartingale_of_ae_eq_condExp hZ (stronglyAdapted_cadlagCondExp Z)
    (isCadlag_cadlagCondExp Z) (cadlagCondExp_ae_eq Z)

private theorem measurable_optional_cadlagCondExp (Z : Ω → ℝ) :
    Measurable[𝓕.optional] (uncurry (cadlagCondExp 𝓕 P Z)) :=
  𝓕.measurable_optional (fun t ↦ (stronglyAdapted_cadlagCondExp Z t).measurable)
    (isCadlag_cadlagCondExp Z)

/-- **Optional sampling of the càdlàg version of `E(Z | 𝓕 t)`**: at a stopping time `T`, its
value is `E(Z 1_{T<∞} | 𝓕_T)` almost surely. -/
private theorem stoppedValueTerminal_cadlagCondExp_ae_eq {Z : Ω → ℝ} (hZ : Integrable Z P)
    {T : Ω → WithTop ℝ≥0} (hT : IsStoppingTime 𝓕 T) :
    stoppedValueTerminal (cadlagCondExp 𝓕 P Z) 0 T =ᵐ[P]
      P[{ω | T ω ≠ ⊤}.indicator Z | hT.measurableSpace] := by
  have hM := isUniformlyIntegrableMartingale_cadlagCondExp (𝓕 := 𝓕) hZ
  have htower : P[𝓕.limitProcess (cadlagCondExp 𝓕 P Z) P | hT.measurableSpace] =ᵐ[P]
      P[Z | hT.measurableSpace] :=
    (condExp_congr_ae (hM.limitProcess_ae_eq_condExp_iSup hZ (cadlagCondExp_ae_eq Z))).trans
      (condExp_condExp_of_le hT.measurableSpace_le' (iSup_le 𝓕.le))
  have hA : MeasurableSet[hT.measurableSpace] {ω | T ω ≠ ⊤} :=
    hT.measurable (measurableSet_singleton ⊤).compl
  filter_upwards [hM.stoppedValueTerminal_ae_eq_condExp hT, htower,
    condExp_indicator (m := hT.measurableSpace) hZ hA] with ω h1 h2 h3
  rw [h3]
  by_cases h : T ω = ⊤
  · rw [stoppedValueTerminal_of_eq_top h, indicator_of_notMem (by simpa using h)]
    rfl
  · rw [indicator_of_mem h, ← h2, ← h1, stoppedValueTerminal_of_ne_top h,
      stoppedValueTerminal_of_ne_top h]

end CadlagCondExp

/-- The indicator of `[u, v)` is càdlàg. -/
private theorem isCadlag_indicator_Ico (u v : ℝ≥0) :
    IsCadlag ((Ico u v).indicator (1 : ℝ≥0 → ℝ)) := by
  -- It is the product `1_{u ≤ t} 1_{¬ v ≤ t}` of two càdlàg steps.
  convert (TauCeti.isCadlag_ite_le u (1 : ℝ) 0).mul (TauCeti.isCadlag_ite_le v (0 : ℝ) 1) using 1
  funext t
  by_cases hu : u ≤ t <;> by_cases hv : v ≤ t <;> simp [hu, hv, indicator]

section Optional

variable {𝓕 : Filtration ℝ≥0 m} {X Y Y' : ℝ≥0 → Ω → ℝ}

/-- The pairs `(T, 𝓕_T)` of a stopping time and its σ-algebra. -/
private def optionalPairs (𝓕 : Filtration ℝ≥0 m) : Set ((Ω → WithTop ℝ≥0) × MeasurableSpace Ω) :=
  {p | ∃ hT : IsStoppingTime 𝓕 p.1, p.2 = hT.measurableSpace}

private theorem optionalPairs_good : ∀ p ∈ optionalPairs 𝓕, p.2 ≤ m ∧ Measurable[p.2] p.1 := by
  intro p ⟨hT, he⟩
  rw [he]
  exact ⟨hT.measurableSpace_le, hT.measurable⟩

private theorem isOptionalProjection_of_isProj (h : IsProj 𝓕.optional (optionalPairs 𝓕) P X Y) :
    IsOptionalProjection 𝓕 P X Y where
  measurable := h.measurable
  ae_eq_condExp T hT := h.ae_eq (T, hT.measurableSpace) ⟨hT, rfl⟩

/-- Calendar time is predictable: the sets `(t, ∞) × Ω` are predictable. -/
private theorem measurable_predictable_prod_fst (𝓕 : Filtration ℝ≥0 m) :
    Measurable[𝓕.predictable] (Prod.fst : ℝ≥0 × Ω → ℝ≥0) :=
  measurable_of_Ioi fun t ↦ by
    simpa only [Set.prod_univ] using
      measurableSet_predictable_Ioi_prod (𝓕 := 𝓕) (i := t) MeasurableSet.univ

private theorem measurable_optional_fst : Measurable[𝓕.optional] (Prod.fst : ℝ≥0 × Ω → ℝ≥0) :=
  (measurable_predictable_prod_fst 𝓕).mono 𝓕.predictable_le_optional le_rfl

variable [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P]

/-- The optional projection of `f(t) Z` is `f(t) M_t`, where `M` is the càdlàg version of
`E(Z | 𝓕 t)`. -/
private theorem isProj_optional_mul {f : ℝ≥0 → ℝ} {c : ℝ} (hf : Measurable f)
    (hfc : ∀ t, |f t| ≤ c) {Z : Ω → ℝ} (hZ : Integrable Z P) :
    IsProj 𝓕.optional (optionalPairs 𝓕) P (fun t ω ↦ f t * Z ω)
      (fun t ω ↦ f t * cadlagCondExp 𝓕 P Z t ω) :=
  isProj_mul optionalPairs_good hf hfc hZ (hf.comp measurable_optional_fst)
    (measurable_optional_cadlagCondExp Z) fun p ⟨hT, he⟩ ↦ by
      rw [he]
      exact stoppedValueTerminal_cadlagCondExp_ae_eq hZ hT

/-- **Jacod (1979), Theorem 1.23, existence of the optional projection** (J. Jacod, *Calcul
stochastique et problèmes de martingales*, LNM 714, Springer 1979, doi:10.1007/BFb0064907,
p. 14): under the usual conditions (`𝓕` right-continuous and
complete for `P`) and for a finite measure, every bounded process `X` measurable for the product
σ-algebra has an optional projection: an optional process `Y` with `Y_T = E(X_T | 𝓕_T)` almost
surely on `{T < ∞}` for every stopping time `T`. No section theorem is used. -/
theorem exists_isOptionalProjection (hX : Measurable (uncurry X)) {C : ℝ}
    (hC : ∀ t ω, |X t ω| ≤ C) : ∃ Y, IsOptionalProjection 𝓕 P X Y := by
  have hrect (A : Set ℝ≥0) (B : Set Ω) (hA : MeasurableSet A) (hB : MeasurableSet B) :
      ∃ Y, IsProj 𝓕.optional (optionalPairs 𝓕) P (fun t ω ↦ (A ×ˢ B).indicator 1 (t, ω)) Y := by
    simp only [indicator_prod_one]
    exact ⟨_, isProj_optional_mul (measurable_const.indicator hA) (abs_indicator_one_le A)
      ((integrable_const 1).indicator hB)⟩
  obtain ⟨Y, hY⟩ := IsProj.exists_of_isBdd optionalPairs_good hrect ⟨hX, C, hC⟩
  exact ⟨Y, isOptionalProjection_of_isProj hY⟩

/-- **The optional projection of an elementary process is càdlàg**: for a bounded, measurable,
càdlàg function `f` of time and an integrable `Z`, the process `f(t) Z` has an optional
projection with càdlàg paths, `f(t) M_t` with `M` the càdlàg version (Lean Pool's
`ProbabilityTheory.cadlagModifReal`) of the martingale `E(Z | 𝓕 t)`. -/
theorem exists_isOptionalProjection_mul_of_isCadlag {f : ℝ≥0 → ℝ} {c : ℝ} (hf : Measurable f)
    (hfc : ∀ t, |f t| ≤ c) (hfr : IsCadlag f) {Z : Ω → ℝ} (hZ : Integrable Z P) :
    ∃ Y, IsOptionalProjection 𝓕 P (fun t ω ↦ f t * Z ω) Y ∧ ∀ ω, IsCadlag (Y · ω) :=
  ⟨_, isOptionalProjection_of_isProj (isProj_optional_mul hf hfc hZ),
    fun ω ↦ hfr.mul (isCadlag_cadlagCondExp Z ω)⟩

/-- **The elementary case of Jacod's Theorem 1.23**: for `u, v : ℝ≥0` and an integrable `Z`, the
process `1_{[u,v)}(t) Z` has an optional projection with càdlàg paths. -/
theorem exists_isOptionalProjection_indicator_Ico_mul (u v : ℝ≥0) {Z : Ω → ℝ}
    (hZ : Integrable Z P) :
    ∃ Y, IsOptionalProjection 𝓕 P (fun t ω ↦ (Ico u v).indicator 1 t * Z ω) Y ∧
      ∀ ω, IsCadlag (Y · ω) :=
  exists_isOptionalProjection_mul_of_isCadlag (measurable_const.indicator measurableSet_Ico)
    (abs_indicator_one_le _) (isCadlag_indicator_Ico u v) hZ

end Optional

section Predictable

variable {𝓕 : Filtration ℝ≥0 m} {X Y Y' : ℝ≥0 → Ω → ℝ}

/-- On `{T = 0}`, conditioning on `𝓕_{T-}` is conditioning on `𝓕 0`. -/
private theorem ae_condExp_strictPast_eq_of_eq_zero [IsFiniteMeasure P] {T : Ω → WithTop ℝ≥0}
    (hT : IsStoppingTime 𝓕 T) (Z : Ω → ℝ) :
    ∀ᵐ ω ∂P, T ω = 0 → P[Z | 𝓕.strictPast T] ω = P[Z | 𝓕 0] ω := by
  set A : Set Ω := {ω | T ω = 0}
  have hA : MeasurableSet[𝓕 0] A := hT.measurableSet_eq 0
  have hA' : MeasurableSet[𝓕.strictPast T] A := Filtration.le_strictPast 𝓕 T _ hA
  -- A set of `𝓕_{T-} ⊆ 𝓕_T` inside `A ⊆ {T ≤ 0}` is in `𝓕 0`.
  have hiff (B : Set Ω) : MeasurableSet[𝓕.strictPast T] (A ∩ B) ↔ MeasurableSet[𝓕 0] (A ∩ B) := by
    refine ⟨fun h ↦ ?_, fun h ↦ Filtration.le_strictPast 𝓕 T _ h⟩
    convert (hT.strictPast_le_measurableSpace _ h).2 0 using 1
    ext ω
    simp +contextual [A]
  exact (ae_restrict_iff' (hT.strictPast_le _ hA')).1
    (condExp_ae_eq_restrict_of_measurableSpace_eq_on (f := Z) (μ := P) hT.strictPast_le
      (𝓕.le 0) hA' hiff)

variable [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P]

/-- **Predictable sampling of the left limits of the càdlàg version of `E(Z | 𝓕 t)`**: at a
time `T` announced at every `ω`, `M_{T-} = E(Z 1_{T<∞} | 𝓕_{T-})` almost surely, with
`M_{0-} = M_0`. -/
private theorem stoppedValueTerminal_leftLim_cadlagCondExp_ae_eq {Z : Ω → ℝ}
    (hZ : Integrable Z P) {T : Ω → WithTop ℝ≥0} (hT : TauCeti.IsPredictableTime 𝓕 T) :
    stoppedValueTerminal (fun t ω ↦ leftLim (cadlagCondExp 𝓕 P Z · ω) t) 0 T =ᵐ[P]
      P[{ω | T ω ≠ ⊤}.indicator Z | 𝓕.strictPast T] := by
  have hTs := TauCeti.IsPredictableTime.isStoppingTime hT
  have hM := isUniformlyIntegrableMartingale_cadlagCondExp (𝓕 := 𝓕) hZ
  have htower : P[𝓕.limitProcess (cadlagCondExp 𝓕 P Z) P | 𝓕.strictPast T] =ᵐ[P]
      P[Z | 𝓕.strictPast T] :=
    (condExp_congr_ae (hM.limitProcess_ae_eq_condExp_iSup hZ (cadlagCondExp_ae_eq Z))).trans
      (condExp_condExp_of_le (hTs.strictPast_le_measurableSpace.trans hTs.measurableSpace_le')
        (iSup_le 𝓕.le))
  have hA : MeasurableSet[𝓕.strictPast T] {ω | T ω ≠ ⊤} :=
    Filtration.measurable_strictPast 𝓕 T (measurableSet_singleton ⊤).compl
  filter_upwards [hM.ae_stoppedValueTerminal_leftLim_eq_condExp hT, htower,
    condExp_indicator (m := 𝓕.strictPast T) hZ hA, ae_condExp_strictPast_eq_of_eq_zero hTs Z,
    cadlagCondExp_ae_eq (𝓕 := 𝓕) (P := P) Z 0] with ω h1 h2 h3 h4 h5
  rw [h3]
  cases h : T ω with
  | top =>
    rw [stoppedValueTerminal_of_eq_top h, indicator_of_notMem (by simp [h])]
    rfl
  | coe t =>
    rw [stoppedValueTerminal_of_eq_coe h, indicator_of_mem (h ▸ WithTop.coe_ne_top : T ω ≠ ⊤)]
    rcases eq_or_ne t 0 with rfl | ht
    · rw [leftLim_eq_of_isBot (a := (0 : ℝ≥0)) fun _ ↦ zero_le, h5, h4 (h.trans WithTop.coe_zero)]
    · rw [← h2, ← h1 (h ▸ WithTop.coe_pos.2 (pos_iff_ne_zero.2 ht)),
        stoppedValueTerminal_of_eq_coe h]

omit [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P] in
/-- The pairs `(T, 𝓕_{T-})` of a time announced at every `ω` and its strict past. -/
private def predictablePairs (𝓕 : Filtration ℝ≥0 m) :
    Set ((Ω → WithTop ℝ≥0) × MeasurableSpace Ω) :=
  {p | TauCeti.IsPredictableTime 𝓕 p.1 ∧ p.2 = 𝓕.strictPast p.1}

omit [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P] in
private theorem predictablePairs_good :
    ∀ p ∈ predictablePairs 𝓕, p.2 ≤ m ∧ Measurable[p.2] p.1 := by
  intro p ⟨hT, he⟩
  rw [he]
  exact ⟨(TauCeti.IsPredictableTime.isStoppingTime hT).strictPast_le,
    Filtration.measurable_strictPast 𝓕 p.1⟩

omit [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P] in
private theorem isPredictableProjection_of_isProj
    (h : IsProj 𝓕.predictable (predictablePairs 𝓕) P X Y) : IsPredictableProjection 𝓕 P X Y where
  measurable := h.measurable
  ae_eq_condExp T hT := h.ae_eq (T, 𝓕.strictPast T) ⟨hT, rfl⟩

/-- The predictable projection of `f(t) Z` is `f(t) M_{t-}`, where `M` is the càdlàg version of
`E(Z | 𝓕 t)` and `M_{0-} = M_0`. -/
private theorem isProj_predictable_mul {f : ℝ≥0 → ℝ} {c : ℝ} (hf : Measurable f)
    (hfc : ∀ t, |f t| ≤ c) {Z : Ω → ℝ} (hZ : Integrable Z P) :
    IsProj 𝓕.predictable (predictablePairs 𝓕) P (fun t ω ↦ f t * Z ω)
      (fun t ω ↦ f t * leftLim (cadlagCondExp 𝓕 P Z · ω) t) :=
  isProj_mul predictablePairs_good hf hfc hZ (hf.comp (measurable_predictable_prod_fst 𝓕))
    (Adapted.isStronglyPredictable_leftLim
      (fun t ↦ (stronglyAdapted_cadlagCondExp Z t).measurable)
      (isCadlag_cadlagCondExp Z)).measurable fun p ⟨hT, he⟩ ↦ by
      rw [he]
      exact stoppedValueTerminal_leftLim_cadlagCondExp_ae_eq hZ hT

/-- **Jacod (1979), Theorem 1.23, existence of the predictable projection** (J. Jacod, *Calcul
stochastique et problèmes de martingales*, LNM 714, Springer 1979, doi:10.1007/BFb0064907,
p. 14): under the usual conditions (`𝓕` right-continuous and
complete for `P`) and for a finite measure, every bounded process `X` measurable for the product
σ-algebra has a predictable projection: a predictable process `Y` with
`Y_T = E(X_T | 𝓕_{T-})` almost surely on `{T < ∞}` for every time `T` announced at every `ω`
(Tau Ceti's `TauCeti.IsPredictableTime`). No section theorem is used. -/
theorem exists_isPredictableProjection (hX : Measurable (uncurry X)) {C : ℝ}
    (hC : ∀ t ω, |X t ω| ≤ C) : ∃ Y, IsPredictableProjection 𝓕 P X Y := by
  have hrect (A : Set ℝ≥0) (B : Set Ω) (hA : MeasurableSet A) (hB : MeasurableSet B) :
      ∃ Y, IsProj 𝓕.predictable (predictablePairs 𝓕) P
        (fun t ω ↦ (A ×ˢ B).indicator 1 (t, ω)) Y := by
    simp only [indicator_prod_one]
    exact ⟨_, isProj_predictable_mul (measurable_const.indicator hA) (abs_indicator_one_le A)
      ((integrable_const 1).indicator hB)⟩
  obtain ⟨Y, hY⟩ := IsProj.exists_of_isBdd predictablePairs_good hrect ⟨hX, C, hC⟩
  exact ⟨Y, isPredictableProjection_of_isProj hY⟩

end Predictable

end MeasureTheory

/-! ### Uniqueness in Theorem 1.33 from the optional σ-field -/

namespace MeasureTheory

variable {Ω : Type*} {m : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 m} {P : Measure Ω}
  {A B : ℝ≥0 → Ω → ℝ}

/-- **Jacod (1979), Theorem 1.33, uniqueness on the optional σ-field**: under the usual
conditions and for a finite measure, two elements of $`\mathcal A^+`$ whose Doléans measures
agree on the optional σ-field are indistinguishable. By 1.33(iii)
(`MeasureTheory.IsOptionalProjection.integral_doleansMeasure_eq`) and the existence of optional
projections, the Doléans measures agree on the rectangles $`[0,t]\times F`$. No section theorem
is needed. -/
theorem IsIntegrableIncreasingProcess.indist_of_doleansMeasure_optional_eq [IsFiniteMeasure P]
    [ℱ.IsRightContinuous] [ℱ.IsComplete P] (hA : IsIntegrableIncreasingProcess ℱ A P)
    (hB : IsIntegrableIncreasingProcess ℱ B P)
    (hAB : ∀ S, MeasurableSet[ℱ.optional] S → doleansMeasure A P S = doleansMeasure B P S) :
    A ≡ᵐ[P] B := by
  have := hA.isFiniteMeasure_doleansMeasure
  have := hB.isFiniteMeasure_doleansMeasure
  have hle := ℱ.optional_le_prod
  have htrim : (doleansMeasure A P).trim hle = (doleansMeasure B P).trim hle :=
    @Measure.ext _ ℱ.optional _ _ fun S hS ↦ by
      rw [trim_measurableSet_eq hle hS, trim_measurableSet_eq hle hS, hAB S hS]
  refine hA.toIsIncreasingProcess.indist_of_doleansMeasure_Iic_prod_eq hB.toIsIncreasingProcess
    fun t F hF ↦ ?_
  have hS : MeasurableSet (Iic t ×ˢ F) := measurableSet_Iic.prod (ℱ.le t F hF)
  set X : ℝ≥0 → Ω → ℝ := fun s ω ↦ (Iic t ×ˢ F).indicator 1 (s, ω)
  have hXm : Measurable (uncurry X) := measurable_const.indicator hS
  have hXC (s : ℝ≥0) (ω : Ω) : |X s ω| ≤ 1 := by
    by_cases h : (s, ω) ∈ Iic t ×ˢ F <;> simp [X, h]
  obtain ⟨Y, hY⟩ := exists_isOptionalProjection (𝓕 := ℱ) (P := P) hXm hXC
  have hYm : StronglyMeasurable[ℱ.optional] (uncurry Y) := hY.measurable.stronglyMeasurable
  have key : (doleansMeasure A P).real (Iic t ×ˢ F) = (doleansMeasure B P).real (Iic t ×ˢ F) := by
    rw [← integral_indicator_one hS, ← integral_indicator_one hS]
    refine (hY.integral_doleansMeasure_eq_of_abs_le hA hXm hXC).symm.trans
      (Eq.trans ?_ (hY.integral_doleansMeasure_eq_of_abs_le hB hXm hXC))
    change ∫ p, uncurry Y p ∂_ = ∫ p, uncurry Y p ∂_
    rw [integral_trim hle hYm, integral_trim hle hYm, htrim]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 key

end MeasureTheory
