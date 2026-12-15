/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Probability.Independence.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Probability.Independence.Integration

/-!
# Chernoff bound for counts independent within residue classes

This is the probability estimate used in the proof of Lemma `usable`
(`paper/growth.tex`, lines 723–727). A weighted pigeonhole argument reduces
the tail of the total count to one tail event per residue class.

Within a class, independence factors the exponential moment and each factor
is at most `exp ε`. The resulting exponent counts the indices in the class.
The theorem uses the same upper bound `J.card * ε` in every class before
summing the tail probabilities.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace FPPFluctuations.Usable

/-- Independently bounded exponential moments give a bound for the moment of the sum. -/
private theorem lintegral_exp_sum_le_of_iIndep {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) (N : ι → Ω → ℕ) (hN : ∀ j, Measurable (N j)) (hind : iIndepFun N μ)
    (t ε : ℝ)
    (hmom : ∀ j, ∫⁻ ω, ENNReal.ofReal (Real.exp (t * N j ω)) ∂μ ≤ ENNReal.ofReal (1 + ε)) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (t * ∑ j, (N j ω : ℝ))) ∂μ) ≤
      ENNReal.ofReal (Real.exp (Fintype.card ι * ε)) := by
  let f : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (Real.exp (t * n))
  have hf : Measurable f := measurable_of_countable f
  have hind' : iIndepFun (fun j => f ∘ N j) μ :=
    hind.comp (fun _ => f) (fun _ => hf)
  have hεexp : 1 + ε ≤ Real.exp ε := by
    rw [add_comm]
    exact Real.add_one_le_exp ε
  calc
    (∫⁻ ω, ENNReal.ofReal (Real.exp (t * ∑ j, (N j ω : ℝ))) ∂μ)
        = ∫⁻ ω, ∏ j, f (N j ω) ∂μ := by
          apply lintegral_congr
          intro ω
          rw [Finset.mul_sum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg
            (fun j _ => (Real.exp_pos (t * N j ω)).le)]
    _ = ∏ j, ∫⁻ ω, f (N j ω) ∂μ :=
      lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hind'
        (fun j => hf.comp (hN j))
    _ ≤ ∏ _j : ι, ENNReal.ofReal (Real.exp ε) :=
      Finset.prod_le_prod fun j _ =>
        (hmom j).trans (ENNReal.ofReal_le_ofReal hεexp)
    _ = ENNReal.ofReal (Real.exp (Fintype.card ι * ε)) := by
      rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos ε).le),
        ← Real.exp_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Markov's inequality at the exponential of a real threshold. The exponential
threshold is strictly positive even when the threshold for the sum is negative. -/
private theorem measure_le_sum_le_of_iIndep_class {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) (N : ι → Ω → ℕ) (hN : ∀ j, Measurable (N j)) (hind : iIndepFun N μ)
    {t ε : ℝ} (ht : 0 < t)
    (hmom : ∀ j, ∫⁻ ω, ENNReal.ofReal (Real.exp (t * N j ω)) ∂μ ≤ ENNReal.ofReal (1 + ε))
    (a : ℝ) :
    μ {ω | a ≤ ∑ j, (N j ω : ℝ)} ≤
      ENNReal.ofReal (Real.exp (-(t * a) + Fintype.card ι * ε)) := by
  let S : Ω → ℝ := fun ω => ∑ j, (N j ω : ℝ)
  let F : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (t * S ω))
  let q := ENNReal.ofReal (Real.exp (t * a))
  have hS : Measurable S :=
    Finset.measurable_sum _ fun j _ => (measurable_of_countable ((↑) : ℕ → ℝ)).comp (hN j)
  have hF : Measurable F := (measurable_const.mul hS).exp.ennreal_ofReal
  have hq : q ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  calc
    μ {ω | a ≤ S ω} ≤ μ {ω | q ≤ F ω} :=
      measure_mono fun ω hω => ENNReal.ofReal_le_ofReal
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω ht.le))
    _ ≤ (∫⁻ ω, F ω ∂μ) / q :=
      meas_ge_le_lintegral_div hF.aemeasurable hq ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.exp (Fintype.card ι * ε)) / q :=
      ENNReal.div_le_div_right (lintegral_exp_sum_le_of_iIndep μ N hN hind t ε hmom) _
    _ = ENNReal.ofReal (Real.exp (-(t * a) + Fintype.card ι * ε)) := by
      dsimp only [q]
      rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub, sub_eq_neg_add]

/-- **USABLE-c** (l.723–727), pure probability. Counts `N_j` independent within each residue
class mod `b₁`, with `E exp(t N_j) ≤ 1 + ε`, have `P(∑ N_j ≥ L) ≤ b₁ exp(−tL/b₁ + |J| ε)`
(pigeonhole over the classes, Chernoff in each, `1 + ε ≤ exp ε`). -/
theorem measure_le_sum_le_of_iIndep {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (J : Finset ℕ) (b₁ : ℕ) (hb₁ : 0 < b₁) (N : ℕ → Ω → ℕ)
    (hN : ∀ j, Measurable (N j))
    (hind : ∀ r : ℕ, iIndepFun (fun j : {j : ℕ // j ∈ J ∧ j % b₁ = r} => N j) μ)
    {t ε : ℝ} (ht : 0 < t) (hε : 0 ≤ ε)
    (hmom : ∀ j ∈ J, ∫⁻ ω, ENNReal.ofReal (Real.exp (t * N j ω)) ∂μ ≤ ENNReal.ofReal (1 + ε))
    (L : ℝ) :
    μ {ω | L ≤ ∑ j ∈ J, (N j ω : ℝ)} ≤
      ENNReal.ofReal (b₁ * Real.exp (-(t * L / b₁) + J.card * ε)) := by
  classical
  let a := L / (b₁ : ℝ)
  let C := fun r => J.filter (fun j => j % b₁ = r)
  let E : ℕ → Set Ω := fun r => {ω | a ≤ ∑ j ∈ C r, (N j ω : ℝ)}
  have hb : (0 : ℝ) < b₁ := Nat.cast_pos.mpr hb₁
  -- The residue range is nonempty even if some or all of its fibers are empty.
  have hcover : {ω | L ≤ ∑ j ∈ J, (N j ω : ℝ)} ⊆ ⋃ r ∈ Finset.range b₁, E r := by
    intro ω hω
    have htotal : (Finset.range b₁).card • a ≤ ∑ j ∈ J, (N j ω : ℝ) := by
      rw [Finset.card_range, nsmul_eq_mul, mul_comm, div_mul_cancel₀ _ hb.ne']
      exact hω
    obtain ⟨r, hr, hsum⟩ :=
      Finset.exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum
        (s := J) (f := fun j => j % b₁) (w := fun j => (N j ω : ℝ))
        (fun j _ => Finset.mem_range.mpr (Nat.mod_lt j hb₁))
        (Finset.nonempty_range_iff.mpr hb₁.ne') htotal
    exact Set.mem_iUnion₂.mpr ⟨r, hr, hsum⟩
  have hclass (r : ℕ) :
      μ (E r) ≤ ENNReal.ofReal (Real.exp (-(t * L / b₁) + J.card * ε)) := by
    -- The independence hypothesis is indexed by the subtype of this fiber.
    let fiber : Set ℕ := {j : ℕ | j ∈ J ∧ j % b₁ = r}
    have hmem (j : ℕ) : j ∈ C r ↔ j ∈ fiber := Finset.mem_filter
    let : Fintype fiber := Fintype.ofFinset (C r) hmem
    have hsum (ω : Ω) : (∑ j : fiber, (N j ω : ℝ)) = ∑ j ∈ C r, (N j ω : ℝ) :=
      (Finset.sum_subtype (C r) hmem (fun j => (N j ω : ℝ))).symm
    have hcard : Fintype.card fiber ≤ J.card :=
      (Fintype.card_ofFinset (C r) hmem).le.trans
        (Finset.card_le_card (Finset.filter_subset _ _))
    calc
      μ (E r) = μ {ω | a ≤ ∑ j : fiber, (N j ω : ℝ)} := by
        simp only [E, hsum]
      _ ≤ ENNReal.ofReal (Real.exp (-(t * a) + Fintype.card fiber * ε)) :=
        measure_le_sum_le_of_iIndep_class μ (fun j : fiber => N j) (fun j => hN j)
          (hind r) ht (fun j => hmom j j.property.1) a
      _ ≤ ENNReal.ofReal (Real.exp (-(t * L / b₁) + J.card * ε)) := by
        rw [show t * a = t * L / b₁ by simp only [a, mul_div_assoc]]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (add_le_add_right
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hε) _))
  calc
    μ {ω | L ≤ ∑ j ∈ J, (N j ω : ℝ)} ≤ μ (⋃ r ∈ Finset.range b₁, E r) :=
      measure_mono hcover
    _ ≤ ∑ r ∈ Finset.range b₁, μ (E r) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _r ∈ Finset.range b₁, ENNReal.ofReal (Real.exp (-(t * L / b₁) + J.card * ε)) :=
      Finset.sum_le_sum fun r _ => hclass r
    _ = ENNReal.ofReal (b₁ * Real.exp (-(t * L / b₁) + J.card * ε)) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => (Real.exp_pos _).le),
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end FPPFluctuations.Usable
