/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Definitions
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Lᵖ convergence by uniform integrability
-/

public section

namespace PLaplace

section

open MeasureTheory Filter Topology

/-- The pointwise tail bound behind the lower-exponent Vitali theorem: if `0 < A < L ^ s`, `0 < s`
and `s ≤ r`, then `L ^ s ≤ L ^ r * A ^ (-((r - s) / s))`. -/
theorem rpow_le_of_rpow_lt {s r A L : ℝ} (hs : 0 < s) (hsr : s ≤ r) (hA : 0 < A) (hL : 0 ≤ L)
    (hAL : A < L ^ s) : L ^ s ≤ L ^ r * A ^ (-((r - s) / s)) := by
  have hL0 : 0 < L := by
    rcases hL.lt_or_eq with h | h
    · exact h
    · rw [← h, Real.zero_rpow hs.ne'] at hAL
      linarith
  have ht : 0 ≤ (r - s) / s := div_nonneg (by linarith) hs.le
  rw [Real.rpow_neg hA.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hA _)]
  calc L ^ s * A ^ ((r - s) / s) ≤ L ^ s * (L ^ s) ^ ((r - s) / s) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hA.le hAL.le ht) (by positivity)
    _ = L ^ r := by
        rw [← Real.rpow_mul hL, ← Real.rpow_add hL0]
        congr 1
        field_simp
        ring

/-- Convergence in measure of coordinate fields passes to their Hilbert realizations. -/
theorem tendstoInMeasure_toEuclideanSpace {α : Type*} [MeasurableSpace α] {μ : Measure α} {m : ℕ}
    {f : ℕ → α → (Fin m → ℝ)} {g : α → (Fin m → ℝ)} (hc : TendstoInMeasure μ f atTop g) :
    TendstoInMeasure μ (fun j x => (WithLp.toLp 2 (f j x) : EuclideanSpace ℝ (Fin m))) atTop
      (fun x => (WithLp.toLp 2 (g x) : EuclideanSpace ℝ (Fin m))) := by
  obtain ⟨K, hK⟩ : ∃ K, LipschitzWith K (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) :=
    ⟨_, PiLp.lipschitzWith_toLp 2 fun _ : Fin m => ℝ⟩
  intro ε hε
  have hK0 : ((K : ENNReal) + 1) ≠ 0 := by simp
  have hKt : ((K : ENNReal) + 1) ≠ ⊤ := by simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hc (ε / ((K : ENNReal) + 1)) (ENNReal.div_pos hε.ne' hKt)) (fun _ => zero_le)
    (fun j => measure_mono fun x hx => ?_)
  simp only [Set.mem_ofPred_eq] at hx ⊢
  refine ENNReal.div_le_of_le_mul (hx.trans ?_)
  calc edist (WithLp.toLp 2 (f j x) : EuclideanSpace ℝ (Fin m)) (WithLp.toLp 2 (g x))
      ≤ K * edist (f j x) (g x) := hK.edist_le_mul _ _
    _ ≤ edist (f j x) (g x) * ((K : ENNReal) + 1) := by
        rw [mul_comm]
        gcongr
        exact le_self_add

/-- Uniformly vanishing `s`-power tails, `1 ≤ s`, give uniform integrability in `Lˢ` on a finite
measure space. -/
theorem uniformIntegrable_of_tails {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] {g : ℕ → α → E}
    (hg : ∀ j, AEStronglyMeasurable (g j) μ) (s : ℝ) (hs : 1 ≤ s)
    (ht : Tendsto (fun A : ℝ => ⨆ j, ∫⁻ x in {x | A < ‖g j x‖ ^ s},
      ENNReal.ofReal (‖g j x‖ ^ s) ∂μ) atTop (𝓝 0)) :
    UniformIntegrable g (ENNReal.ofReal s) μ := by
  have hs0 : 0 < s := by linarith
  have hp1 : 1 ≤ ENNReal.ofReal s := by simpa using ENNReal.ofReal_le_ofReal hs
  rw [uniformIntegrable_iff hp1 ENNReal.ofReal_ne_top]
  refine ⟨hg, fun ε hε => ?_⟩
  by_cases hεt : ε = ⊤
  · exact ⟨0, fun _ => hεt ▸ le_top⟩
  have hεs : 0 < ε ^ s := ENNReal.rpow_pos hε hεt
  obtain ⟨A₀, hA₀⟩ := eventually_atTop.1 (ENNReal.tendsto_nhds_zero.1 ht _ hεs)
  have hA : 0 ≤ max A₀ 0 := le_max_right _ _
  have hAle := hA₀ (max A₀ 0) (le_max_left _ _)
  set A := max A₀ 0
  set C : NNReal := ⟨(A + 1) ^ s⁻¹, by positivity⟩ with hC
  have hCs : (C : ℝ) ^ s = A + 1 := Real.rpow_inv_rpow (by positivity) hs0.ne'
  refine ⟨C, fun i => ?_⟩
  have hS : NullMeasurableSet {x | C ≤ ‖g i x‖₊} μ :=
    nullMeasurableSet_le aemeasurable_const (hg i).nnNorm.aemeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hs0).ne' ENNReal.ofReal_ne_top
    ((hg i).indicator₀ hS), ENNReal.toReal_ofReal hs0.le, one_div, ENNReal.rpow_inv_le_iff hs0]
  calc ∫⁻ x, ‖{x | C ≤ ‖g i x‖₊}.indicator (g i) x‖ₑ ^ s ∂μ
      ≤ ∫⁻ x, {x | A < ‖g i x‖ ^ s}.indicator (fun x => ENNReal.ofReal (‖g i x‖ ^ s)) x ∂μ := by
        refine lintegral_mono fun x => ?_
        by_cases hx : C ≤ ‖g i x‖₊
        · have hx' : (C : ℝ) ≤ ‖g i x‖ := by
            rw [← coe_nnNorm]
            exact_mod_cast hx
          have hmem : x ∈ {x | A < ‖g i x‖ ^ s} := by
            change A < ‖g i x‖ ^ s
            calc A < A + 1 := by linarith
              _ = (C : ℝ) ^ s := hCs.symm
              _ ≤ ‖g i x‖ ^ s := Real.rpow_le_rpow C.val_nonneg hx' hs0.le
          rw [Set.indicator_of_mem (show x ∈ {x | C ≤ ‖g i x‖₊} from hx),
            Set.indicator_of_mem hmem, ← ofReal_norm,
            ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hs0.le]
        · rw [Set.indicator_of_notMem (show x ∉ {x | C ≤ ‖g i x‖₊} from hx), eNorm_zero,
            ENNReal.zero_rpow_of_pos hs0]
          exact zero_le
    _ ≤ ∫⁻ x in {x | A < ‖g i x‖ ^ s}, ENNReal.ofReal (‖g i x‖ ^ s) ∂μ :=
        lintegral_indicator_le _ _
    _ ≤ ⨆ j, ∫⁻ x in {x | A < ‖g j x‖ ^ s}, ENNReal.ofReal (‖g j x‖ ^ s) ∂μ :=
        le_iSup (fun j => ∫⁻ x in {x | A < ‖g j x‖ ^ s}, ENNReal.ofReal (‖g j x‖ ^ s) ∂μ) i
    _ ≤ ε ^ s := hAle

end

end PLaplace

end
