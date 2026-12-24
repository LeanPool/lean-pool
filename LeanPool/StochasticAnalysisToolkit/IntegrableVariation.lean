/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.FiniteVariation
public import Mathlib.Probability.Process.LocalProperty
import TauCeti.Probability.Process.Progressive
import TauCeti.Probability.Process.Stopping

/-!
# Processes of integrable variation (Jacod 1979, (0.34) and (0.39))

The classes $`\mathcal A^+`$ and $`\mathcal A`$ (0.34) and Jacod's localisation (0.39) of
J. Jacod, *Calcul stochastique et problèmes de martingales*, Lecture Notes in Mathematics 714,
Springer, 1979, doi:10.1007/BFb0064907, for real-valued processes indexed by `ℝ≥0`, and the
stability of $`\mathcal V`$ under stopping.

## Conventions

* As for `MeasureTheory.IsFiniteVariationProcess`, the predicates bear on one process with every
  path regular, not on classes up to `P`-indistinguishability.
* $`A_\infty=\lim_{t\uparrow\infty}A_t`$ is `⨆ t, ENNReal.ofReal (A t ω)`, a value in `[0, ∞]`.
  $`\mathcal A^+`$ (0.34) is $`\mathcal V^+`$ with $`E(A_\infty)<\infty`$. Jacod defines
  $`\mathcal A=\mathcal A^+-\mathcal A^+`$; here $`\mathcal A`$ is $`\mathcal V`$ with an integrable
  total variation $`\int_0^\infty\lvert dA_s\rvert`$, and the two definitions agree
  (`MeasureTheory.isIntegrableVariationProcess_iff_exists_sub`).
* Jacod's localised class (0.39) asks the stopped processes $`X^{T_n}`$ to lie in the class.
  Mathlib's `ProbabilityTheory.Locally` asks it of $`\mathbf 1_{\{T_n>0\}}X^{T_n}`$ instead, which
  does not see `X_0` on `{T_n = 0}`. Jacod's convention is the thin wrapper
  `ProbabilityTheory.LocallyStopped`; the two agree for processes null at time `0`
  (`ProbabilityTheory.locallyStopped_iff_locally`).

## Main definitions

* `MeasureTheory.IsIntegrableIncreasingProcess ℱ A P`: $`A\in\mathcal A^+`$.
* `MeasureTheory.IsIntegrableVariationProcess ℱ A P`: $`A\in\mathcal A`$.
* `ProbabilityTheory.LocallyStopped p 𝓕 X P`: Jacod's localised class (0.39).

## Main results

* `MeasureTheory.isIntegrableVariationProcess_iff_exists_sub`:
  $`\mathcal A=\mathcal A^+-\mathcal A^+`$ (0.34).
* `MeasureTheory.IsFiniteVariationProcess.stoppedProcess`: $`\mathcal V`$ is stable by stopping,
  and `MeasureTheory.variationProcess_stoppedProcess_le`: the variation of $`A^T`$ is at most the
  variation of `A` stopped at `T`.

Jacod's Lemma 1.37 (localisation of predictable processes of finite variation) uses the
predictable section theorem (1.16), which is not formalised; it is not included.

## References

* J. Jacod, *Calcul stochastique et problèmes de martingales*, LNM 714 (1979),
  doi:10.1007/BFb0064907, (0.34) and (0.39).
-/
@[expose] public section

open Filter Set MeasureTheory
open scoped NNReal ENNReal Topology

/-! ### Jacod's localisation -/

namespace ProbabilityTheory

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω}

/-- Jacod's localised class (0.39) of J. Jacod, *Calcul stochastique et problèmes de
martingales*, LNM 714, Springer 1979, doi:10.1007/BFb0064907: a process `X` satisfies `p`
locally if there is a localising sequence `τ` (stopping times increasing `P`-a.s. to `∞`) such
that every stopped process $`X^{\tau_n}`$ satisfies `p`.

Mathlib's `ProbabilityTheory.Locally` asks `p` of `1_{τ n > ⊥} X^{τ n}` instead; the two agree for
processes null at time `⊥` (`ProbabilityTheory.locallyStopped_iff_locally`). -/
def LocallyStopped [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
    (p : (ι → Ω → E) → Prop) (𝓕 : Filtration ι mΩ) (X : ι → Ω → E)
    (P : Measure Ω := by volume_tac) : Prop :=
  ∃ τ : ℕ → Ω → WithTop ι, IsLocalizingSequence 𝓕 τ P ∧ ∀ n, p (stoppedProcess X (τ n))

variable [LinearOrder ι] [OrderBot ι] {X : ι → Ω → E}

/-- For a process null at time `⊥`, the indicator of `{⊥ < τ}` does not change the stopped
process. -/
private theorem stoppedProcess_indicator_eq [Zero E] (hX : ∀ ω, X ⊥ ω = 0)
    (τ : Ω → WithTop ι) :
    stoppedProcess (fun i ↦ {ω | ⊥ < τ ω}.indicator (X i)) τ = stoppedProcess X τ := by
  ext i ω
  rw [stoppedProcess_indicator_comm]
  by_cases hτ : ⊥ < τ ω
  · exact indicator_of_mem hτ _
  · rw [indicator_of_notMem hτ, stoppedProcess_eq_of_ge (not_bot_lt_iff.1 hτ ▸ bot_le),
      not_bot_lt_iff.1 hτ]
    exact (hX ω).symm

/-- For a process null at time `⊥`, Jacod's localisation (0.39) agrees with Mathlib's
`ProbabilityTheory.Locally`. -/
theorem locallyStopped_iff_locally [TopologicalSpace ι] [OrderTopology ι] [Zero E]
    {p : (ι → Ω → E) → Prop} {𝓕 : Filtration ι mΩ} {P : Measure Ω} (hX : ∀ ω, X ⊥ ω = 0) :
    LocallyStopped p 𝓕 X P ↔ Locally p 𝓕 X P :=
  exists_congr fun _ ↦ and_congr_right fun _ ↦ by simp only [stoppedProcess_indicator_eq hX]

end ProbabilityTheory

namespace MeasureTheory

variable {Ω : Type*} {m : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 m} {P : Measure Ω}
  {A B C : ℝ≥0 → Ω → ℝ}

/-! ### The classes $`\mathcal A^+`$ and $`\mathcal A`$ -/

section Classes

/-- Jacod's class $`\mathcal A^+`$ (0.34), for one process with every path regular: `A` is in
$`\mathcal V^+`$ (`MeasureTheory.IsIncreasingProcess`) and $`E(A_\infty)<\infty`$, where
$`A_\infty=\sup_tA_t`$. -/
structure IsIntegrableIncreasingProcess (ℱ : Filtration ℝ≥0 m) (A : ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) : Prop extends IsIncreasingProcess ℱ A where
  /-- $`E(A_\infty)<\infty`$. -/
  lintegral_iSup_lt_top : ∫⁻ ω, ⨆ t, ENNReal.ofReal (A t ω) ∂P < ∞

/-- Jacod's class $`\mathcal A`$ (0.34), for one process with every path regular: `A` is in
$`\mathcal V`$ (`MeasureTheory.IsFiniteVariationProcess`) and its total variation
$`\int_0^\infty\lvert dA_s\rvert=\sup_t\int_0^t\lvert dA_s\rvert`$ is integrable. Jacod defines
$`\mathcal A=\mathcal A^+-\mathcal A^+`$, which is the same class
(`MeasureTheory.isIntegrableVariationProcess_iff_exists_sub`). -/
structure IsIntegrableVariationProcess (ℱ : Filtration ℝ≥0 m) (A : ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) : Prop extends IsFiniteVariationProcess ℱ A where
  /-- $`E\int_0^\infty\lvert dA_s\rvert<\infty`$. -/
  lintegral_iSup_variationProcess_lt_top :
    ∫⁻ ω, ⨆ t, ENNReal.ofReal (variationProcess A t ω) ∂P < ∞

/-- The supremum over `ℝ≥0` of a nondecreasing function is its supremum over `ℕ`. -/
private theorem iSup_ofReal_eq_iSup_nat {f : ℝ≥0 → ℝ} (hf : Monotone f) :
    ⨆ t, ENNReal.ofReal (f t) = ⨆ n : ℕ, ENNReal.ofReal (f n) :=
  le_antisymm
    (iSup_le fun t ↦ le_iSup_of_le ⌈t⌉₊ (ENNReal.ofReal_le_ofReal (hf (Nat.le_ceil t))))
    (iSup_le fun n ↦ le_iSup_of_le (n : ℝ≥0) le_rfl)

/-- The terminal value `⨆ t, A t` of an element of $`\mathcal V^+`$ is measurable. -/
private theorem IsIncreasingProcess.measurable_iSup (hA : IsIncreasingProcess ℱ A) :
    Measurable fun ω ↦ ⨆ t, ENNReal.ofReal (A t ω) := by
  simp_rw [fun ω ↦ iSup_ofReal_eq_iSup_nat (hA.monotone ω)]
  exact Measurable.iSup fun n ↦
    ENNReal.measurable_ofReal.comp ((hA.stronglyAdapted n).mono (ℱ.le n)).measurable

/-- The variation process of a difference of two elements of $`\mathcal V^+`$ is at most their
sum. -/
private theorem IsIncreasingProcess.variationProcess_sub_le (hB : IsIncreasingProcess ℱ B)
    (hC : IsIncreasingProcess ℱ C) (t : ℝ≥0) (ω : Ω) :
    variationProcess (B - C) t ω ≤ B t ω + C t ω := by
  have h1 := ((hB.monotone ω).monotoneOn univ).eVariationOn_eq (mem_univ 0) (mem_univ t)
  have h2 := ((hC.monotone ω).monotoneOn univ).eVariationOn_eq (mem_univ 0) (mem_univ t)
  rw [univ_inter] at h1 h2
  have hBt := hB.monotone ω (zero_le : 0 ≤ t)
  have hCt := hC.monotone ω (zero_le : 0 ≤ t)
  have hle : eVariationOn (fun s ↦ (B - C) s ω) (Icc 0 t) ≤
      ENNReal.ofReal (B t ω - B 0 ω + (C t ω - C 0 ω)) := by
    rw [ENNReal.ofReal_add (by linarith) (by linarith), ← h1, ← h2]
    exact eVariationOn.sub_le
  have hv := ENNReal.toReal_le_of_le_ofReal (by linarith) hle
  have habs : |B 0 ω - C 0 ω| ≤ B 0 ω + C 0 ω :=
    abs_sub_le_iff.2 ⟨by linarith [hC.nonneg 0 ω], by linarith [hB.nonneg 0 ω]⟩
  rw [variationProcess_eq]
  simp only [Pi.sub_apply] at hv ⊢
  linarith

/-- **Jacod (0.34)**: $`\mathcal A=\mathcal A^+-\mathcal A^+`$. An element of $`\mathcal V`$ has
integrable total variation iff it is the difference of two elements of $`\mathcal A^+`$. -/
theorem isIntegrableVariationProcess_iff_exists_sub :
    IsIntegrableVariationProcess ℱ A P ↔ ∃ B C, IsIntegrableIncreasingProcess ℱ B P ∧
      IsIntegrableIncreasingProcess ℱ C P ∧ A = B - C := by
  constructor
  · intro hA
    have hV := hA.toIsFiniteVariationProcess
    -- Both parts of Lemma 1.35 are at most the variation process, since `|A| ≤ V(A)`.
    have hlt {f : ℝ≥0 → Ω → ℝ} (hf : ∀ t ω, f t ω ≤ variationProcess A t ω) :
        ∫⁻ ω, ⨆ t, ENNReal.ofReal (f t ω) ∂P < ∞ :=
      lt_of_le_of_lt (lintegral_mono fun ω ↦ iSup_mono fun t ↦ ENNReal.ofReal_le_ofReal (hf t ω))
        hA.lintegral_iSup_variationProcess_lt_top
    have habs (t : ℝ≥0) (ω : Ω) :=
      abs_le.1 (abs_le_variationProcess (hV.locallyBoundedVariationOn ω) t)
    refine ⟨_, _, ⟨hV.isIncreasingProcess_variationProcess_add_div_two,
      hlt fun t ω ↦ by linarith [habs t ω]⟩, ⟨hV.isIncreasingProcess_variationProcess_sub_div_two,
      hlt fun t ω ↦ by linarith [habs t ω]⟩, ?_⟩
    ext t ω
    simp only [Pi.sub_apply]
    ring
  · rintro ⟨B, C, hB, hC, rfl⟩
    refine ⟨hB.isFiniteVariationProcess_sub hC.toIsIncreasingProcess, ?_⟩
    calc ∫⁻ ω, ⨆ t, ENNReal.ofReal (variationProcess (B - C) t ω) ∂P
        ≤ ∫⁻ ω, (⨆ t, ENNReal.ofReal (B t ω)) + ⨆ t, ENNReal.ofReal (C t ω) ∂P :=
          lintegral_mono fun ω ↦ iSup_le fun t ↦ (ENNReal.ofReal_le_ofReal
            (hB.variationProcess_sub_le hC.toIsIncreasingProcess t ω)).trans
              (ENNReal.ofReal_add_le.trans (add_le_add (le_iSup_of_le t le_rfl)
                (le_iSup_of_le t le_rfl)))
      _ = (∫⁻ ω, ⨆ t, ENNReal.ofReal (B t ω) ∂P) + ∫⁻ ω, ⨆ t, ENNReal.ofReal (C t ω) ∂P :=
          lintegral_add_left hB.measurable_iSup _
      _ < ∞ := ENNReal.add_lt_top.2 ⟨hB.lintegral_iSup_lt_top, hC.lintegral_iSup_lt_top⟩

/-- $`\mathcal A^+\subset\mathcal A`$. -/
theorem IsIntegrableIncreasingProcess.isIntegrableVariationProcess
    (hA : IsIntegrableIncreasingProcess ℱ A P) : IsIntegrableVariationProcess ℱ A P :=
  isIntegrableVariationProcess_iff_exists_sub.2 ⟨A, 0, hA,
    ⟨⟨fun _ ↦ stronglyMeasurable_const, fun _ ↦ IsCadlag.const, fun _ ↦ monotone_const,
      fun _ _ ↦ le_rfl⟩, by simp⟩, (sub_zero A).symm⟩

end Classes

/-! ### Stopping an element of $`\mathcal V`$ -/

section Stopping

/-- The time change `s ↦ min s c` of a path stopped at `c` is monotone. -/
private theorem monotone_untopA_min (c : WithTop ℝ≥0) :
    Monotone fun s : ℝ≥0 ↦ (min (s : WithTop ℝ≥0) c).untopA := by
  intro s s' hss'
  cases c with
  | top => simpa only [min_top_right, WithTop.untopA, WithTop.untopD_coe] using hss'
  | coe u =>
    simp only [← WithTop.coe_min, WithTop.untopA, WithTop.untopD_coe]
    exact min_le_min_right u hss'

/-- A càdlàg path stopped at any random time is càdlàg. Private: Tau Ceti `main` has
`IsCadlag.stoppedProcess` (`TauCeti/Probability/Process/Stopping.lean`), not yet in the pinned
revision; after the next Tau Ceti bump, use that one instead. -/
private theorem isCadlag_stoppedProcess {E : Type*} [TopologicalSpace E] {X : ℝ≥0 → Ω → E}
    {τ : Ω → WithTop ℝ≥0} {ω : Ω} (hX : IsCadlag (X · ω)) :
    IsCadlag (stoppedProcess X τ · ω) where
  isRightContinuous t := (hX.isRightContinuous t).stoppedProcess
  tendsto_nhdsLT t := by
    cases hτ : τ ω with
    | top =>
      simpa only [stoppedProcess, hτ, min_top_right, WithTop.untopA, WithTop.untopD_coe] using
        hX.tendsto_nhdsLT t
    | coe u =>
      by_cases htu : t ≤ u
      · obtain ⟨l, hl⟩ := hX.tendsto_nhdsLT t
        refine ⟨l, hl.congr' ?_⟩
        filter_upwards [self_mem_nhdsWithin] with s (hs : s < t)
        refine (stoppedProcess_eq_of_le ?_).symm
        rw [hτ]
        exact_mod_cast hs.le.trans htu
      · refine ⟨X u ω, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [Ioo_mem_nhdsLT (lt_of_not_ge htu)] with s hs
        rw [stoppedProcess_eq_of_ge (by rw [hτ]; exact_mod_cast hs.1.le), hτ]
        rfl

variable {ω : Ω}

/-- A path of locally bounded variation stopped at any random time has locally bounded
variation. -/
private theorem locallyBoundedVariationOn_stoppedProcess
    (hA : LocallyBoundedVariationOn (A · ω) univ) (τ : Ω → WithTop ℝ≥0) :
    LocallyBoundedVariationOn (stoppedProcess A τ · ω) univ := by
  intro a b _ _
  set φ : ℝ≥0 → ℝ≥0 := fun s ↦ (min (s : WithTop ℝ≥0) (τ ω)).untopA
  have hφ : Monotone φ := monotone_untopA_min (τ ω)
  refine ne_top_of_le_ne_top (hA (φ a) (φ b) (mem_univ _) (mem_univ _))
    (eVariationOn.comp_le_of_monotoneOn (A · ω) φ (hφ.monotoneOn _) ?_)
  rintro s ⟨-, hs⟩
  exact ⟨mem_univ _, hφ hs.1, hφ hs.2⟩

/-- Stopping does not increase the variation: the variation process of $`A^\tau`$ at time `t` is
at most that of `A` at time `t ∧ τ`. -/
theorem variationProcess_stoppedProcess_le (hA : LocallyBoundedVariationOn (A · ω) univ)
    (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) :
    variationProcess (stoppedProcess A τ) t ω ≤ stoppedProcess (variationProcess A) τ t ω := by
  set φ : ℝ≥0 → ℝ≥0 := fun s ↦ (min (s : WithTop ℝ≥0) (τ ω)).untopA
  have hφ : Monotone φ := monotone_untopA_min (τ ω)
  have hφ0 : stoppedProcess A τ 0 ω = A 0 ω := stoppedProcess_eq_of_le (by simp)
  have hfin := hA 0 (φ t) (mem_univ _) (mem_univ _)
  rw [univ_inter] at hfin
  have hle : eVariationOn (stoppedProcess A τ · ω) (Icc 0 t) ≤
      eVariationOn (A · ω) (Icc 0 (φ t)) :=
    eVariationOn.comp_le_of_monotoneOn (A · ω) φ (hφ.monotoneOn _)
      fun s hs ↦ ⟨zero_le, hφ hs.2⟩
  change _ ≤ variationProcess A (φ t) ω
  rw [variationProcess_eq, variationProcess_eq, hφ0]
  have := ENNReal.toReal_mono hfin hle
  linarith

/-- $`\mathcal V`$ is stable by stopping: for $`A\in\mathcal V`$ and a stopping time `τ`,
$`A^\tau\in\mathcal V`$. -/
theorem IsFiniteVariationProcess.stoppedProcess (hA : IsFiniteVariationProcess ℱ A)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    IsFiniteVariationProcess ℱ (MeasureTheory.stoppedProcess A τ) where
  stronglyAdapted :=
    (hA.stronglyAdapted.isStronglyProgressive_of_isRightContinuous fun ω ↦
      (hA.isCadlag ω).isRightContinuous).stronglyAdapted_stoppedProcess hτ
  isCadlag _ := isCadlag_stoppedProcess (hA.isCadlag _)
  locallyBoundedVariationOn _ :=
    locallyBoundedVariationOn_stoppedProcess (hA.locallyBoundedVariationOn _) τ

end Stopping

end MeasureTheory
