/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.ScBal.Window
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import LeanPool.FPPFluctuations.Lattice.ScBal.Moments
import LeanPool.FPPFluctuations.Lattice.ScTight.Minimum
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.Algebra.Order.Floor.Ring

/-! Identification of a deterministic strip limit by transverse independence. -/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Field" => C(Plane, ℝ)
private theorem sc_bal_continuous_eval (z : Plane) : Continuous (fun f : Field => f z) :=
  continuous_eval.comp (continuous_id.prodMk continuous_const)

local notation "diag" => (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + EuclideanSpace.single 1 1)

private theorem sc_bal_rounded_shift (w L : ℝ) (hw : 0 < w) (hL : 0 < L) :
    let m : ℤ := ⌈4 * L * w⌉
    2 * L < (m : ℝ) / w ∧ |4 * L - (m : ℝ) / w| ≤ 1 / w := by
  dsimp only
  have hlo : 4 * L ≤ (⌈4 * L * w⌉ : ℝ) / w :=
    (le_div_iff₀ hw).mpr (Int.le_ceil _)
  have hhi : (⌈4 * L * w⌉ : ℝ) / w < 4 * L + 1 / w := by
    apply (div_lt_iff₀ hw).mpr
    rw [add_mul, div_mul_cancel₀ _ hw.ne']
    exact Int.ceil_lt_add_one _
  refine ⟨(show 2 * L < 4 * L by linarith only [hL]).trans_le hlo, ?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr hlo)]
  linarith only [hhi]

private theorem sc_bal_shift_error
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (P : Measure (Config 1))
    (hP : IsIIDWeights P F) (b : ScStripFrame) (μ : PtNorm 1) (N : ℕ)
    (φ : Fin 2 → ℝ → ℝ) (U : Config 1 → Field) (hU : Measurable U)
    (hpen : ∀ᵐ ω ∂P, ∀ z, b.penalized μ 0 N φ ω z = (U ω z : EReal))
    (K : ℝ≥0) (hLip : ∀ᵐ ω ∂P, LipschitzWith K (U ω : Plane → ℝ))
    (z : Plane) (L ε : ℝ) (hL : 0 < L)
    (hsize : (K : ℝ) * ‖(diag : Plane)‖ / b.width μ ≤ ε)
    (hloc : P {ω | scBalWindowCost b μ N φ z L ω ≠ (U ω z : EReal)} ≤ ENNReal.ofReal ε) :
    let shift : Vertex 1 := vtx 0 ⌈4 * L * b.width μ⌉
    P {ω | ε < |Real.arctan (U ω (z + (4 * L) • diag)) -
      Real.arctan (scBalWindowCost b μ N φ z L (translate shift ω)).toReal|} ≤ ENNReal.ofReal ε :=
        by
  dsimp only
  let m : ℤ := ⌈4 * L * b.width μ⌉
  let τ := translate (vtx 0 m)
  let E := {ω | scBalWindowCost b μ N φ z L ω ≠ (U ω z : EReal)}
  have hmE : MeasurableSet E := (measurableSet_eq_fun
    (sc_bal_measurable_windowCost b μ N φ z L)
    (((sc_bal_continuous_eval z).measurable.comp hU).coe_real_ereal)).compl
  have hτ : MeasurePreserving τ P P := IsIIDWeights.measurePreserving_translate hP _
  have hτpen := hτ.quasiMeasurePreserving.ae hpen
  refine (measure_mono_ae (t := τ ⁻¹' E) ?_).trans ?_
  · filter_upwards [hpen, hτpen, hLip] with ω hω hτω hLω
    intro hbad
    by_contra hgood
    have hgood' : scBalWindowCost b μ N φ z L (τ ω) = (U (τ ω) z : EReal) :=
      not_not.mp hgood
    have he := sc_bal_penalized_translate b μ N φ z ω m
    rw [hτω, hω, EReal.coe_eq_coe_iff] at he
    change ε < |Real.arctan (U ω (z + (4 * L) • diag)) -
      Real.arctan (scBalWindowCost b μ N φ z L (τ ω)).toReal| at hbad
    rw [hgood', EReal.toReal_coe, he] at hbad
    have hLip' := sc_bal_arctan_lipschitz.comp hLω
    have hd := hLip'.dist_le_mul (z + (4 * L) • diag) (z + ((m : ℝ) / b.width μ) • diag)
    change dist (Real.arctan (U ω _)) (Real.arctan (U ω _)) ≤ _ at hd
    rw [Real.dist_eq, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul,
      Real.norm_eq_abs] at hd
    have hr := (sc_bal_rounded_shift (b.width μ) L (b.sc_tight_width_pos μ) hL).2
    exact hbad.not_ge (hd.trans (by
      push_cast
      rw [one_mul]
      calc
        _ ≤ (K : ℝ) * (1 / b.width μ * ‖(diag : Plane)‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr (norm_nonneg _)) K.coe_nonneg
        _ = (K : ℝ) * ‖(diag : Plane)‖ / b.width μ := by ring
        _ ≤ ε := hsize))
  · rwa [hτ.measure_preimage hmE.nullMeasurableSet]

private theorem sc_bal_eval_moment (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (U : ℕ → Config 1 → Field) (hU : ∀ j, Measurable (U j)) (Λ : ProbabilityMeasure Field)
    (hlim : Tendsto (fun j => ProbabilityMeasure.map (⟨P, inferInstance⟩ : ProbabilityMeasure
      (Config 1)) (U j))
      atTop (𝓝 Λ))
    (hinv : ∀ᵐ f ∂(Λ : Measure Field), ∀ (z : Plane) (s : ℝ), f (z + s • diag) = f z)
    (z : Plane)
    (hind : ∀ ε > (0 : ℝ), ∃ s : ℝ, ∀ᶠ j in atTop,
      ∃ A B : Config 1 → ℝ, Measurable A ∧ Measurable B ∧
        (∀ ω, |A ω| ≤ 2) ∧ (∀ ω, |B ω| ≤ 2) ∧ IndepFun A B P ∧
        P {ω | ε < |Real.arctan (U j ω z) - A ω|} ≤ ENNReal.ofReal ε ∧
        P {ω | ε < |Real.arctan (U j ω (z + s • diag)) - B ω|} ≤ ENNReal.ofReal ε) :
    ∃ r : ℝ, ∀ᵐ f ∂(Λ : Measure Field), f z = r := by
  let g (z : Plane) (f : Field) := Real.arctan (f z)
  have hg (z : Plane) : Continuous (g z) :=
    Real.continuous_arctan.comp (sc_bal_continuous_eval z)
  have hb (z : Plane) (f : Field) : |g z f| ≤ 2 := sc_bal_abs_arctan_le _
  apply sc_bal_ae_arctan_eq_const (Λ : Measure Field) (fun f => f z)
    (sc_bal_continuous_eval z).measurable
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  apply le_of_forall_pos_le_add
  intro δ hδ
  let ε := δ / 40
  have hε : 0 < ε := div_pos hδ (by norm_num)
  obtain ⟨s, hs⟩ := hind ε hε
  let z' := z + s • diag
  have htest (v : Plane) := sc_bal_tendsto_integral_test P U hU Λ hlim (g v) (hg v) 2 (hb v)
  have hpair := sc_bal_tendsto_integral_test P U hU Λ hlim
    (fun f => g z f * g z' f) ((hg z).mul (hg z')) 4 (fun f => by
      rw [abs_mul]
      calc
        _ ≤ 2 * 2 := mul_le_mul (hb z f) (hb z' f) (abs_nonneg _) (by norm_num)
        _ = 4 := by norm_num)
  have hcov := (hpair.sub ((htest z).mul (htest z'))).abs
  have hle : |(∫ f, g z f * g z' f ∂(Λ : Measure Field)) -
      (∫ f, g z f ∂(Λ : Measure Field)) * (∫ f, g z' f ∂(Λ : Measure Field))| ≤ 40 * ε :=
    le_of_tendsto hcov (hs.mono fun j ⟨A, B, hA, hB, hAb, hBb, hI, h₁, h₂⟩ =>
      sc_bal_covariance_bound P ((hg z).measurable.comp (hU j))
        ((hg z').measurable.comp (hU j)) hA hB
        (fun ω => hb z (U j ω)) (fun ω => hb z' (U j ω)) hAb hBb hI hε.le h₁ h₂)
  have heq : g z' =ᵐ[(Λ : Measure Field)] g z :=
    hinv.mono fun f hf => congrArg Real.arctan (hf z s)
  rw [integral_congr_ae heq, integral_congr_ae (heq.mono fun f h => congrArg (g z f * ·) h)] at hle
  change _ ≤ 0 + δ
  convert hle using 1
  dsimp only [ε]
  ring

theorem sc_bal_limit_deterministic
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (c : ℕ → ScStripFrame) (μ : PtNorm 1) (N : ℕ → ℕ) (φ : ℕ → Fin 2 → ℝ → ℝ)
    (hw : Tendsto (fun j => (c j).width μ) atTop atTop)
    (U : ℕ → Config 1 → Field) (hU : ∀ j, Measurable (U j))
    (hpen : ∀ᶠ j in atTop, ∀ᵐ ω ∂P, ∀ z, (c j).penalized μ 0 (N j) (φ j) ω z = (U j ω z : EReal))
    (K : ℝ≥0) (hLip : ∀ᶠ j in atTop, ∀ᵐ ω ∂P, LipschitzWith K (U j ω : Plane → ℝ))
    (Λ : ProbabilityMeasure Field)
    (hlim : Tendsto (fun j => ProbabilityMeasure.map (⟨P, inferInstance⟩ : ProbabilityMeasure
      (Config 1)) (U j))
      atTop (𝓝 Λ))
    (hinv : ∀ᵐ f ∂(Λ : Measure Field), ∀ (z : Plane) (s : ℝ), f (z + s • diag) = f z)
    (hloc : ∀ (z : Plane) (ε : ℝ), 0 < ε → ∃ L > (0 : ℝ), ∀ᶠ j in atTop,
      P {ω | scBalWindowCost (c j) μ (N j) (φ j) z L ω ≠ (U j ω z : EReal)} ≤ ENNReal.ofReal ε) :
    ∃ f₀ : Field, ∀ᵐ f ∂(Λ : Measure Field), f = f₀ := by
  have heval (z : Plane) : ∃ r : ℝ, ∀ᵐ f ∂(Λ : Measure Field), f z = r := by
    apply sc_bal_eval_moment P U hU Λ hlim hinv z
    intro ε hε
    obtain ⟨L, hL, hLbd⟩ := hloc z ε hε
    refine ⟨4 * L, ?_⟩
    filter_upwards [hLbd, hpen, hLip, hw.eventually_ge_atTop ((K : ℝ) * ‖(diag : Plane)‖ / ε)]
      with j hlocj hpenj hLipj hwj
    let W := scBalWindowCost (c j) μ (N j) (φ j) z L
    let m : ℤ := ⌈4 * L * (c j).width μ⌉
    let τ := translate (vtx 0 m)
    let g : EReal → ℝ := Real.arctan ∘ EReal.toReal
    have hg : Measurable g := Real.continuous_arctan.measurable.comp measurable_ereal_toReal
    have hW : Measurable W := sc_bal_measurable_windowCost _ _ _ _ _ _
    have hb (r : EReal) : |g r| ≤ 2 := sc_bal_abs_arctan_le _
    have hind := sc_bal_indep_windowCost F P hP (c j) μ (N j) (φ j) z L m
      (sc_bal_rounded_shift _ _ ((c j).sc_tight_width_pos μ) hL).1
    refine ⟨g ∘ W, g ∘ W ∘ τ, hg.comp hW, hg.comp (hW.comp (measurable_translate _)),
      fun _ => hb _, fun _ => hb _, hind.comp hg hg, ?_, ?_⟩
    · refine (measure_mono (t := {ω | W ω ≠ (U j ω z : EReal)}) ?_).trans hlocj
      intro ω hω
      by_contra heq
      have he : W ω = (U j ω z : EReal) := not_not.mp heq
      change ε < |Real.arctan (U j ω z) - Real.arctan (W ω).toReal| at hω
      rw [he, EReal.toReal_coe, sub_self, abs_zero] at hω
      exact hε.not_gt hω
    · apply sc_bal_shift_error F P hP (c j) μ (N j) (φ j) (U j) (hU j) hpenj K hLipj z L ε hL
        _ hlocj
      exact (div_le_iff₀ ((c j).sc_tight_width_pos μ)).mpr
        (by simpa only [mul_comm ε] using (div_le_iff₀ hε).mp hwj)
  obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq Plane
  choose r hr using fun n => heval (q n)
  have hae : ∀ᵐ f ∂(Λ : Measure Field), ∀ n, f (q n) = r n := ae_all_iff.mpr hr
  obtain ⟨f₀, hf₀⟩ := hae.exists
  refine ⟨f₀, hae.mono fun f hf => ?_⟩
  ext z
  have hc : IsClosed {y | f y = f₀ y} := isClosed_eq f.continuous f₀.continuous
  have hz : z ∈ closure (range q) := hq z
  exact closure_minimal (range_subset_iff.mpr fun n => (hf n).trans (hf₀ n).symm) hc hz

end FPPLattice
