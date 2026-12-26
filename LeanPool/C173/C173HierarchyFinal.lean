/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173HierarchyUnnormalizedContrast
public import LeanPool.C173.C173HierarchyNormalize
public import LeanPool.C173.C173HierarchyHellingerBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Theorem 4 on the actual two finite-window observed Gibbs path laws -/
@[expose] public section
noncomputable section
open Filter Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace C173.Hierarchy
open Pathwise RootDensity Call04

/-- Squared Hellinger on a common dominating reference, with the manuscript's
convention (no factor of one half). -/
def hierarchySquaredHellinger {Y : Type*} [MeasurableSpace Y] (Q P P' : Measure Y) : ℝ :=
  ∫ y, (Real.sqrt ((P.rnDeriv Q y).toReal)-Real.sqrt ((P'.rnDeriv Q y).toReal)) ^ 2 ∂Q

private theorem real_rn_ae {Y : Type*} [MeasurableSpace Y] {Q M : Measure Y}
    [IsProbabilityMeasure Q] {f : Y → ℝ} (hf : Measurable f) (hn : ∀ y, 0 ≤ f y)
    (hM : M = Q.withDensity (fun y ↦ ENNReal.ofReal (f y))) :
    (fun y ↦ (M.rnDeriv Q y).toReal) =ᵐ[Q] f := by
  rw [hM]
  filter_upwards [Measure.rnDeriv_withDensity_left (μ := Q) (ν := Q)
    (ENNReal.measurable_ofReal.comp hf).aemeasurable (Eventually.of_forall fun _ ↦
      ENNReal.ofReal_ne_top),
    Measure.rnDeriv_self Q] with y hy hyQ
  change ((Q.withDensity (ENNReal.ofReal ∘ f)).rnDeriv Q y).toReal = f y
  rw [hy, hyQ, mul_one]
  exact ENNReal.toReal_ofReal (hn y)

private theorem strong_to_real {Y : Type*} [MeasurableSpace Y] {Q : Measure Y}
    {f : Y → ℝ} {p C : ℝ≥0∞} (hC : C < ⊤) {t : ℝ} (ht : 0 ≤ t) (hp : p ≠ 0)
    (h : eLpNorm f p Q ≤ ENNReal.ofReal t * C) :
    MemLp f p Q ∧ lpNorm f p Q ≤ t * C.toReal := by
  have hfin : ENNReal.ofReal t * C < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC
  refine ⟨(memLp_iff_eLpNorm_of_ne_zero hp).2 (h.trans_lt hfin), ?_⟩
  rw [← toReal_eLpNorm]
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal ht] using ENNReal.toReal_mono hfin.ne h

private theorem homogeneous_law_prob {U Ω : Type} [Fintype U] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : Matrix U U ℝ} {T : ℝ} {v : U → ℝ}
    (R : GibbsQuarticPath P K v 0 T) {H : ℝ≥0} (hH : 0 < H) :
    IsProbabilityMeasure (homogeneousObservedLaw (H := H) R) := by
  let : IsProbabilityMeasure (P.map (R.stateSegment H)) :=
    (Measure.isProbabilityMeasure_map_iff (R.stateSegment_aemeasurable (NNReal.coe_pos.mpr
      hH))).2 inferInstance
  have hm : Measurable (Call34.observe (ι := U) (H := (H : ℝ))) :=
    (ContinuousMap.continuous_postcomp _).measurable
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance

variable {U V Ω Ω' X X' : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
  [Nonempty U] [Nonempty V] [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace X]
  [MeasurableSpace X'] {P : Measure Ω} {P' : Measure Ω'} {M : Measure X} {M' : Measure X'}
  [IsProbabilityMeasure P] [IsProbabilityMeasure P'] [IsProbabilityMeasure M]
    [IsProbabilityMeasure M']

/-- Fixed-window treewidth hierarchy, on the literal observed laws:
the real RN density contrast is order w+2 in L² and squared Hellinger is
order 2w+4. The constants depend only on the fixed harmonic witnesses and
window, not on the chosen positive-coupling realizations. -/
theorem native_regular_hierarchy_theorem4 {w : ℕ} (hw : 2 ≤ w)
    (G : SimpleGraph U) [DecidableRel G.Adj] (G' : SimpleGraph V) [DecidableRel G'.Adj]
    {d : ℕ} (hd : G.IsRegularOfDegree d) (hd' : G'.IsRegularOfDegree d)
    (hSize : Fintype.card U = Fintype.card V) (ha : Agree G.Adj G'.Adj w)
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (S : GibbsQuarticPath P' (harmonicGraphMatrix G' α κ) 0 0 T)
    (hiR : R.InitialNoiseIndependent) (hiS : S.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) :
    ∃ δ C E : ℝ, 0 < δ ∧ 0 ≤ C ∧ 0 ≤ E ∧ ∀ u : ℝ, 0 < u → u ≤ δ →
      ∀ (R' : GibbsQuarticPath M (harmonicGraphMatrix G α κ) (fun _ ↦ u) 0 T)
        (S' : GibbsQuarticPath M' (harmonicGraphMatrix G' α κ) (fun _ ↦ u) 0 T),
      let Q := homogeneousObservedLaw (H := H) R
      let Q₁ := homogeneousObservedLaw (H := H) R'
      let Q₂ := homogeneousObservedLaw (H := H) S'
      let D := fun y ↦ (Q₁.rnDeriv Q y).toReal - (Q₂.rnDeriv Q y).toReal
      (MemLp D 2 Q ∧ lpNorm D 2 Q ≤ E * u ^ (w + 2)) ∧
        hierarchySquaredHellinger Q Q₁ Q₂ ≤ C * u ^ (2 * w + 4) := by
  let Q := homogeneousObservedLaw (H := H) R
  let : IsProbabilityMeasure Q := homogeneous_law_prob R hH
  have hQ : Q = homogeneousObservedLaw (H := H) S :=
    native_harmonic_observation_law_eq G G' hSize hα hκ hκ hT R S hiR hiS hH
  let p := 2 * w + 4
  have hp : p ≠ 0 := by dsimp [p]; omega
  have hp₂ : (2 : ℝ≥0∞) ≤ (p : ℝ≥0∞) := by exact_mod_cast (show 2 ≤ p by dsimp [p]; omega)
  have hp₁ : (1 : ℝ≥0∞) ≤ (p : ℝ≥0∞) := (by norm_num : (1 : ℝ≥0∞) ≤ 2).trans hp₂
  have hpT : (p : ℝ≥0∞) ≠ ⊤ := by simp
  obtain ⟨A, hA, hnearR⟩ := native_observedWeight_near_one G hα hκ hT R hiR hH p hp
  obtain ⟨B, hB, hnearS⟩ := native_observedWeight_near_one G' hα hκ hT S hiS hH p hp
  obtain ⟨D, hD, hcontrast⟩ := native_regular_hierarchy_observedWeight_contrast hw
    G G' hd hd' hSize ha hα hκ hT R S hiR hiS hH 2 (by decide)
  let c := max A.toReal B.toReal
  have hc : 0 ≤ c := ENNReal.toReal_nonneg.trans (le_max_left _ _)
  let δ := min 1 (2 * (c + 1))⁻¹
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  let E := 10 * D.toReal
  refine ⟨δ, 4 * E ^ 2 + (8 * c) ^ p, E, hδ, by positivity, by positivity, ?_⟩
  intro u hu hU R' S'
  dsimp only
  let f := homogeneousObservedWeight (H := H) R u
  let g := homogeneousObservedWeight (H := H) S u
  have hU₁ : u ≤ 1 := hU.trans (min_le_left _ _)
  have huul : u ≤ (2 * (c + 1))⁻¹ := hU.trans (min_le_right _ _)
  have hcu : c * u ≤ 1/2 := by
    rw [inv_eq_one_div, le_div_iff₀ (by positivity : 0 < 2 * (c + 1))] at huul
    nlinarith only [huul, hu.le]
  have hRf : eLpNorm (f-1) p Q ≤ ENNReal.ofReal u * A := hnearR u hu.le hU₁
  have hSf : eLpNorm (g-1) p Q ≤ ENNReal.ofReal u * B := by rw [hQ]; exact hnearS u hu.le hU₁
  obtain ⟨hfE, hfn⟩ := strong_to_real hA hu.le (by exact_mod_cast hp) hRf
  obtain ⟨hgE, hgn⟩ := strong_to_real hB hu.le (by exact_mod_cast hp) hSf
  have hOne : MemLp (1 : Call34.BrightPath H → ℝ) p Q := memLp_const 1
  have hf : MemLp f p Q := by simpa only [sub_add_cancel] using hfE.add hOne
  have hg : MemLp g p Q := by simpa only [sub_add_cancel] using hgE.add hOne
  have hfclose : lpNorm (f-1) p Q ≤ c * u := hfn.trans
    (by simpa only [mul_comm u] using mul_le_mul_of_nonneg_left (le_max_left A.toReal
      B.toReal) hu.le)
  have hgclose : lpNorm (g-1) p Q ≤ c * u := hgn.trans
    (by simpa only [mul_comm u] using mul_le_mul_of_nonneg_left (le_max_right A.toReal
      B.toReal) hu.le)
  have hf₂ := hf.mono_exponent hp₂
  have hg₂ := hg.mono_exponent hp₂
  let F := ∫ y, f y ∂Q
  let G₀ := ∫ y, g y ∂Q
  let r : Call34.BrightPath H → ℝ := fun y ↦ f y / F
  let s : Call34.BrightPath H → ℝ := fun y ↦ g y / G₀
  obtain ⟨hF, hRlp, hRclose⟩ := normalize_near_one hp₁ hpT hf hfclose hcu
  obtain ⟨hG, _, _⟩ := normalize_near_one hp₁ hpT hg hgclose hcu
  have hgN : lpNorm g 2 Q ≤ 2 := by
    have ha₀ : lpNorm (1 : Call34.BrightPath H → ℝ) 2 Q = 1 := by
      simp [lpNorm_one' (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤), Measure.real]
    have he : lpNorm (g-1) 2 Q ≤ c * u := (ENNReal.toReal_mono hgE.eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le hp₂)).trans hgclose
    have hgOne : MemLp (1 : Call34.BrightPath H → ℝ) 2 Q := memLp_const 1
    have h := lpNorm_le_lpNorm_add_lpNorm_sub' (f := g) hgOne (by norm_num)
    rw [ha₀] at h
    linarith only [h, he, hcu]
  have hE : eLpNorm (f-g) 2 Q ≤ ENNReal.ofReal (u ^ (w + 2)) * D := hcontrast u hu.le hU₁
  obtain ⟨_, hErr⟩ := strong_to_real hD (pow_nonneg hu.le (w + 2)) (by norm_num) hE
  obtain ⟨hStrong, hNorm⟩ := normalize_quotient_contrast hf₂ hg₂ hF hG hgN hErr
  have hn : lpNorm (fun y ↦ r y-s y) 2 Q ≤ E * u ^ (w + 2) := by
    calc
      _ ≤ 10 * (u ^ (w + 2) * D.toReal) := hNorm
      _ = E * u ^ (w + 2) := by dsimp [E]; ring
  let Q₁ := homogeneousObservedLaw (H := H) R'
  let Q₂ := homogeneousObservedLaw (H := H) S'
  have hLawR : Q₁ = Q.withDensity (fun y ↦ ENNReal.ofReal (r y)) :=
    (native_homogeneous_observed_quotient G hα hκ hT hu.le R hiR R' hH (hf.integrable hp₁)).2
  have hLawS : Q₂ = Q.withDensity (fun y ↦ ENNReal.ofReal (s y)) := by
    have hIg : Integrable g (homogeneousObservedLaw (H := H) S) := by
      rw [← hQ]
      exact hg.integrable hp₁
    have h := (native_homogeneous_observed_quotient G' hα hκ hT hu.le S hiS S' hH hIg).2
    rw [← hQ] at h
    exact h
  obtain ⟨hfM, hfp⟩ := homogeneous_observedWeight_measurable_nonneg (H := H) R u
  obtain ⟨hgM, hgp⟩ := homogeneous_observedWeight_measurable_nonneg (H := H) S u
  have hrM : Measurable r := hfM.div_const _
  have hsM : Measurable s := hgM.div_const _
  have hpR (y : Call34.BrightPath H) : 0 ≤ r y := div_nonneg (hfp y) (by linarith only [hF])
  have hpS (y : Call34.BrightPath H) : 0 ≤ s y := div_nonneg (hgp y) (by linarith only [hG])
  have hrnR := real_rn_ae hrM hpR hLawR
  have hrnS := real_rn_ae hsM hpS hLawS
  have hrn := hrnR.sub hrnS
  have hR₁ : MemLp (r-1) p Q := hRlp.sub (memLp_const 1)
  have hR₂ : eLpNorm (r-1) p Q ≤ ENNReal.ofReal (4 * (c * u)) := by
    rw [← ofReal_lpNorm hR₁]
    exact ENNReal.ofReal_le_ofReal hRclose
  have hHell := finite_hierarchy_hellinger_bound hrM hsM (fun y ↦ ⟨hpR y, hpS y⟩)
    hStrong hp (by positivity : 0 ≤ 4 * (c * u)) hR₂
  have hEqlp : lpNorm (fun y ↦ (Q₁.rnDeriv Q y).toReal-(Q₂.rnDeriv Q y).toReal) 2 Q =
      lpNorm (fun y ↦ r y-s y) 2 Q := congrArg ENNReal.toReal (eLpNorm_congr_ae hrn)
  refine ⟨⟨hStrong.ae_eq hrn.symm, hEqlp.le.trans hn⟩, ?_⟩
  have hHellEq : hierarchySquaredHellinger Q Q₁ Q₂ =
      ∫ y, (Real.sqrt (r y)-Real.sqrt (s y)) ^ 2 ∂Q := by
    apply integral_congr_ae
    filter_upwards [hrnR, hrnS] with y hy₁ hy₂
    rw [hy₁, hy₂]
  rw [hHellEq]
  have hSq : (lpNorm (r-s) 2 Q) ^ 2 ≤ (E * u ^ (w + 2)) ^ 2 :=
    pow_le_pow_left₀ lpNorm_nonneg hn 2
  calc
    _ ≤ 4 * (lpNorm (r-s) 2 Q) ^ 2 + (2 * (4 * (c * u))) ^ p := hHell
    _ ≤ 4 * (E * u ^ (w + 2)) ^ 2 + (2 * (4 * (c * u))) ^ p :=
      add_le_add (mul_le_mul_of_nonneg_left hSq (by norm_num : (0 : ℝ) ≤ 4)) le_rfl
    _ = (4 * E ^ 2 + (8 * c) ^ p) * u ^ (2 * w + 4) := by
      rw [show 2 * (4 * (c * u)) = (8 * c) * u by ring, mul_pow, mul_pow, ← pow_mul]
      have hp' : (w + 2) * 2 = 2 * w + 4 := by omega
      rw [hp']
      dsimp only [p]
      ring

end C173.Hierarchy
