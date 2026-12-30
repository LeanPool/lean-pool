/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Approach.ODefs.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import LeanPool.FPPFluctuations.Curvature.Found.Cond.Outside
import LeanPool.FPPFluctuations.Curvature.Approach.Many.Grid
import LeanPool.FPPFluctuations.Curvature.Approach.Many.Tests
import LeanPool.FPPFluctuations.Curvature.Approach.Many.Tail
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Measurable
import LeanPool.FPPFluctuations.Curvature.Approach.Moment.Project
import LeanPool.FPPFluctuations.Curvature.Approach.ODefs.API
import LeanPool.FPPFluctuations.Curvature.Approach.Renew.Scales
import LeanPool.FPPFluctuations.Curvature.Identity.Freq.ShellGeometry
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Finw08
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The many-failing-radii estimate using the finite cylinder-grid chains (pl:4219–4234). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem many_eventually_grid_scales (μ : PtNorm 1) (c A lam₁ lam₂ υ : ℝ)
    (hc : 0 < c) (h₁ : 0 < lam₁) (h₂ : lam₂ < 1 / 20) (hυ : 0 < υ)
    (T₀ ρ₀ : ℕ)
    (hg : ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
      c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
      c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t) :
    ∃ k₀ ≥ 1, ∀ k ≥ k₀, ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ ρ : ℕ,
      ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₂) ≤ ((ρ * k ^ 19 : ℕ) : ℝ) →
      ((ρ * k ^ 19 : ℕ) : ℝ) ≤ ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁) →
      let L := k ^ 19
      let n : ℝ := ((k ^ 20 : ℕ) : ℝ)
      let T := T₀ + 2
      ρ₀ ≤ T * ρ ∧ 1 ≤ scaleW μ (ρ * L : ℕ) t ∧
      scaleW μ (T * ρ * L : ℕ) t ≤ (T : ℝ) * scaleW μ (ρ * L : ℕ) t ∧
      ((T * ρ * L : ℕ) : ℝ) ≤ 4 * n ^ (1.01 : ℝ) ∧
      21 * (T : ℝ) * ρ * L ≤ 2 * n ^ (1 - lam₁ + υ) := by
  obtain ⟨k₁, h₁'⟩ := renew_eventually_scale_separation μ c A lam₁ lam₂ υ hc h₂ hυ T₀ ρ₀ hg
  obtain ⟨k₂, h₂'⟩ := renew_eventually_scale_separation μ c A lam₁ lam₂ υ hc h₂ hυ
    (7 * (T₀ + 2)) ρ₀ hg
  obtain ⟨k₃, h₃⟩ := renew_eventually_scale_separation μ c A lam₁ lam₂ (lam₁ + 0.01)
    hc h₂ (by linarith) T₀ ρ₀ hg
  refine ⟨max 1 (max k₁ (max k₂ k₃)), le_max_left .., ?_⟩
  intro k hk t ht ρ hlo hhi
  simp only [max_le_iff] at hk
  obtain ⟨_, _, hρ, hW, _, _, hWs, _⟩ := h₁' k hk.2.1 t ht ρ hlo hhi
  have hr := (h₂' k hk.2.2.1 t ht ρ hlo hhi).2.2.2.2.2.2.2
  have hs := (h₃ k hk.2.2.2 t ht ρ hlo hhi).2.2.2.2.2.2.2
  push_cast at hr hs ⊢
  refine ⟨hρ.trans (Nat.le_mul_of_pos_left ρ (by omega)), ?_, ?_, ?_, ?_⟩
  · exact_mod_cast hW
  · simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_pow] using hWs
  · have hn : (0 : ℝ) ≤ (((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ)) := by positivity
    rw [show 1 - lam₁ + (lam₁ + 0.01) = 1.01 by ring] at hs
    push_cast at hs hn
    have hu : (0 : ℝ) ≤ (k : ℝ) ^ 19 := by positivity
    have hv : (0 : ℝ) ≤ ρ := by positivity
    nlinarith only [hs, hn, mul_nonneg hv hu]
  · have hn : (0 : ℝ) ≤ (((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ)) := by positivity
    push_cast at hn
    have hu : (0 : ℝ) ≤ (k : ℝ) ^ 19 := by positivity
    have hv : (0 : ℝ) ≤ ρ := by positivity
    nlinarith only [hr, hn, mul_nonneg hv hu]

private theorem many_floor_width {W : ℝ} (hW : 1 ≤ W) :
    W ≤ 2 * (max 1 ⌊W⌋₊ : ℕ) := by
  have hfloor : 1 ≤ ⌊W⌋₊ := Nat.le_floor (by simpa only [Nat.cast_one] using hW)
  have hlt : W < (⌊W⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [max_eq_right hfloor]
  exact hlt.le.trans (by exact_mod_cast (show ⌊W⌋₊ + 1 ≤ 2 * ⌊W⌋₊ by omega))

open scoped Classical in
private theorem many_project_tests (ν : Edge 1 → Measure ℝ≥0) [∀ e, IsProbabilityMeasure (ν e)]
    (Y : Finset (ℤ × ℤ)) (A : (ℤ × ℤ) → Set (Config 1)) (hmA : ∀ z, MeasurableSet (A z))
    (S box : (ℤ × ℤ) → Set (Edge 1)) (S' : Set (Edge 1))
    (hbox : ∀ z ∈ Y, box z ⊆ S z) (hY' : ∀ z ∈ Y, S z ⊆ S')
    (B' : Set (Config 1)) (hmB' : MeasurableSet B') (C₂ : ℝ)
    (hmoment : ∀ᵐ x ∂Measure.infinitePi ν, condOutsideLIntegral ν (⋃ z ∈ Y, box z)
      (fun ω => (∑ z ∈ Y, (A z).indicator (fun _ => (1 : ℝ≥0∞)) ω) ^ 2) x ≤ ENNReal.ofReal C₂) :
    ∀ᵐ x ∂Measure.infinitePi ν,
      ∑ w ∈ Y, condOutside ν S' {ω | (1 / 2 : ℝ≥0∞) ≤ condOutside ν (S w) (A w ∩ B') ω} x ≤
        (1 / 2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal C₂ ^ (1 / 2 : ℝ) *
          condOutside ν S' B' x ^ (1 / 2 : ℝ) := by
  have hsub : (⋃ z ∈ Y, box z) ⊆ S' := by
    intro i hi
    obtain ⟨z, hz, hi⟩ := mem_iUnion₂.mp hi
    exact hY' z hz (hbox z hz hi)
  let Sz (w : ℤ × ℤ) := if w ∈ Y then S w else ∅
  have hSz (w) : Sz w ⊆ S' := by
    by_cases hw : w ∈ Y
    · simpa only [Sz, ite_eq_left hw] using hY' w hw
    · simp only [Sz, ite_eq_right hw, empty_subset]
  filter_upwards [ae_ae_refill ν S' hmoment] with x hx
  refine le_trans (le_of_eq ?_)
    (sum_condOutside_project_le ν Y A hmA _ S' hsub Sz hSz (ENNReal.ofReal C₂)
      B' hmB' (1 / 2) (by norm_num) x hx)
  apply Finset.sum_congr rfl
  intro w hw
  simp only [Sz, ite_eq_left hw]

private theorem many_start_test_bound (ν : Edge 1 → Measure ℝ≥0)
    [∀ e, IsProbabilityMeasure (ν e)] (Y : Finset (ℤ × ℤ))
    (A : (ℤ × ℤ) → Set (Config 1)) (S : (ℤ × ℤ) → Set (Edge 1))
    {C₂ : ℝ} (hC₂ : 0 < C₂)
    (hproj : ∀ᵐ x ∂Measure.infinitePi ν,
      ∑ w ∈ Y, condOutside ν univ
        {ω | (1 / 2 : ℝ≥0∞) ≤ condOutside ν (S w) (A w ∩ univ) ω} x ≤
        (1 / 2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal C₂ ^ (1 / 2 : ℝ) *
          condOutside ν univ univ x ^ (1 / 2 : ℝ)) :
    ∑ z ∈ Y, Measure.infinitePi ν {ω | (1 / 2 : ℝ≥0∞) ≤ condOutside ν (S z) (A z) ω} ≤
      ENNReal.ofReal (2 * Real.sqrt C₂) := by
  let M := Measure.infinitePi ν
  have hh := hproj
  have huniv (E : Set (Config 1)) (x : Config 1) : condOutside ν univ E x = M E := by
    have heq : {ξ | refill (univ : Set (Edge 1)) x ξ ∈ E} = E := by
      ext ξ
      have h : refill (univ : Set (Edge 1)) x ξ = ξ := funext fun _ => refill_apply_of_mem _ _
        (mem_univ _)
      rw [mem_ofPred_eq, h]
    exact congrArg M heq
  have hconst : (1 / 2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal C₂ ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (2 * Real.sqrt C₂) := by
    rw [show (1 / 2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal 2 by norm_num,
      ENNReal.ofReal_rpow_of_pos hC₂, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.sqrt_eq_rpow]
  simp only [inter_univ, huniv, measure_univ, ENNReal.one_rpow, mul_one, hconst] at hh
  exact eventually_const.mp hh

private theorem many_exceptional_budget {P : Measure (Config 1)} {A B : Set (Config 1)}
    {n e CR K : ℝ} {b : ℕ} (hn : 1 ≤ n) (he20 : e ≤ 20) (hCR : 0 ≤ CR) (hK : 0 ≤ K)
    (hBadR : P A ≤ ENNReal.ofReal (CR * n ^ (-20 : ℝ)))
    (hBadG : P B ≤ ENNReal.ofReal (b * K * n ^ (-e))) :
    P (toMeasurable P (A ∪ B)) ≤ ENNReal.ofReal ((CR + b * K) * n ^ (-e)) := by
  have hrpow : (n : ℝ) ^ (-20 : ℝ) ≤ (n : ℝ) ^ (-e) :=
    Real.rpow_le_rpow_of_exponent_le hn (neg_le_neg he20)
  calc
    P (toMeasurable P (A ∪ B)) = P (A ∪ B) := measure_toMeasurable ..
    _ ≤ P A + P B := measure_union_le _ _
    _ ≤ ENNReal.ofReal (CR * (n : ℝ) ^ (-e)) + ENNReal.ofReal ((b : ℝ) * K * (n : ℝ) ^ (-e)) :=
      add_le_add (hBadR.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hrpow
        hCR))) hBadG
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      rw [add_mul]

private theorem many_dense_union_tail {P : Measure (Config 1)} (R : Finset ℕ)
    {b : ℕ} (hb₀ : 0 < b) {δ K n e : ℝ} (hδ : 0 < δ) (hK : 0 ≤ K)
    (hlength : 1 ≤ δ / 4 * (δ * R.card / (4 * b)))
    (Elist : Finset ℕ → Set (Config 1)) (BadG : Set (Config 1))
    (hElist : ∀ a ∈ Finset.range b, ∀ U ⊆ R.filter (fun j => j % b = a),
      0 < U.card → P (Elist U) ≤ ENNReal.ofReal K *
        ENNReal.ofReal (Real.exp (-(4 * Real.log 4 / δ))) ^ (U.card - 1))
    (hcover : ∀ ω ∈ BadG, ∃ U ⊆ R, 3 * δ / 4 * R.card < (U.card : ℝ) ∧ ∀ V ⊆ U, ω ∈ Elist V)
    (hdecay : Real.exp (-(δ * R.card / (4 * b)) * Real.log 2) ≤ n ^ (-e)) :
    P BadG ≤ ENNReal.ofReal (b * K * n ^ (-e)) := by
  refine (many_measure_dense_union_le P R b hb₀ δ hδ hlength Elist BadG
    (ENNReal.ofReal K) hElist hcover).trans ?_
  have hb' : (b : ℝ≥0∞) = ENNReal.ofReal (b : ℝ) := by simp
  rw [hb', ← ENNReal.ofReal_mul hK, ← ENNReal.ofReal_mul (Nat.cast_nonneg b),
    show (b : ℝ) * (K * Real.exp (-(δ * R.card / (4 * b)) * Real.log 2)) =
      b * K * Real.exp (-(δ * R.card / (4 * b)) * Real.log 2) by ring]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hdecay (by positivity))

private theorem many_project_grid_packing (μ : PtNorm 1) (t : ℝ) {L ρ T : ℕ}
    (hL : 0 < L) (hρ : 0 < ρ) (fine Y : Finset (ℤ × ℤ)) (height : ℤ × ℤ → ℤ)
    (hW : 1 ≤ scaleW μ (ρ * L : ℕ) t)
    (hwidth : scaleW μ (T * ρ * L : ℕ) t ≤ (T : ℝ) * scaleW μ (ρ * L : ℕ) t) :
    let center (ij : ℤ × ℤ) := (gridCut ρ ij.1, gridHeight μ t L ρ ij.1 (height ij))
    Y ⊆ fine.image center → ∀ a c : ℝ,
      (Y.filter fun z => a ≤ ((z.1 * L : ℤ) : ℝ) ∧
        ((z.1 * L : ℤ) : ℝ) < a + ((T * ρ * L : ℕ) : ℝ) ∧
        c ≤ lineOffset t 0 (cutSite L z.1 z.2) ∧
        lineOffset t 0 (cutSite L z.1 z.2) < c + scaleW μ (T * ρ * L : ℕ) t).card ≤
        (T + 1) * (2 * T + 1) := by
  intro center hY a c
  let w := max 1 ⌊scaleW μ (ρ * L : ℕ) t⌋₊
  have hw : 0 < w := Nat.zero_lt_one.trans_le (le_max_left ..)
  have hg (z) (hz : z ∈ Y) : (ρ : ℤ) ∣ z.1 ∧ (w : ℤ) ∣ z.2 := by
    obtain ⟨ij, _, rfl⟩ := Finset.mem_image.mp (hY hz)
    refine ⟨dvd_mul_right _ _, ?_⟩
    simp only [center, gridHeight, w, Nat.cast_mul]
    exact dvd_mul_right _ _
  have hh := hwidth.trans (mul_le_mul_of_nonneg_left (many_floor_width hW) (Nat.cast_nonneg T))
  exact many_grid_packing t hL hρ hw Y hg _ (by linarith only [hh]) a c

open scoped Classical in
private theorem many_extend_test (valid : Prop) (S : Set (Edge 1)) (G : Set (Config 1))
    (hG : MeasurableSet G ∧ IsDeterminedOutside S G) :
    MeasurableSet (if valid then G else univ) ∧
      IsDeterminedOutside S (if valid then G else univ) := by
  by_cases h : valid
  · simpa only [ite_eq_left h] using hG
  · simp only [ite_eq_right h]
    exact ⟨MeasurableSet.univ, fun _ _ _ => Iff.rfl⟩

open scoped Classical in
private theorem many_extend_test_probability (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (valid : Prop) (G : Set (Config 1)) (hG : valid → ENNReal.ofReal (9 / 10) ≤ P G) :
    ENNReal.ofReal (9 / 10) ≤ P (if valid then G else univ) := by
  by_cases h : valid
  · simpa only [ite_eq_left h] using hG h
  · simpa only [ite_eq_right h, measure_univ] using
      (show ENNReal.ofReal (9 / 10 : ℝ) ≤ 1 by norm_num)

open scoped Classical in
private theorem many_spaced_test_tail (ν : Edge 1 → Measure ℝ≥0) [∀ e, IsProbabilityMeasure (ν e)]
    (S : ℕ × (ℤ × ℤ) → Set (Edge 1)) (d₀ : ℕ × (ℤ × ℤ) → Set (Config 1))
    (d : ℕ × (ℤ × ℤ) → ℕ × (ℤ × ℤ) → Set (Config 1))
    (Z : ℕ → Finset (ℤ × ℤ)) (R : Finset ℕ) {b : ℕ} {C D : ℝ≥0∞}
    (hm₀ : ∀ z, MeasurableSet (d₀ z)) (hm : ∀ z w, MeasurableSet (d z w))
    (ht₀ : ∀ z, IsDeterminedOutside (S z) (d₀ z))
    (htd : ∀ z w, IsDeterminedOutside (S w) (d z w))
    (hstart : ∀ j ∈ R, ∑ z ∈ Z j, Measure.infinitePi ν (d₀ (j, z)) ≤ C)
    (hstep : ∀ j' j, j' ∈ R → j ∈ R → ∀ z ∈ Z j,
      ∀ᵐ ω ∂Measure.infinitePi ν, ∑ w ∈ (Z j').filter (fun w => S (j', w) ⊆ S (j, z)),
        condOutside ν (S (j, z)) (d (j, z) (j', w)) ω ≤ D)
    {a : ℕ} {U : Finset ℕ} (hU : U ⊆ R.filter (fun j => j % b = a)) (hU₀ : 0 < U.card) :
    let spaced (V : Finset ℕ) := ∀ j ∈ V, ∀ j' ∈ V, j % b = j' % b
    let Elist (V : Finset ℕ) := if spaced V then manyListEvent S d₀ d Z V else univ
    Measure.infinitePi ν (Elist U) ≤ C * D ^ (U.card - 1) := by
  intro spaced Elist
  have hs : spaced U := fun j hj j' hj' => ((Finset.mem_filter.mp (hU hj)).2).trans
    ((Finset.mem_filter.mp (hU hj')).2).symm
  simp only [Elist, ite_eq_left hs]
  have hUR : U ⊆ R := hU.trans (Finset.filter_subset _ _)
  exact many_measure_list_le ν S d₀ d Z U hU₀ _ _ hm₀ hm ht₀ htd
    (fun j hj => hstart j (hUR hj))
    (fun j hj j' hj' _ z hz => hstep j' j (hUR hj') (hUR hj) z hz)

open scoped Classical in
private theorem many_contains_exceptional {P : Measure (Config 1)} {A : Set (Config 1)}
    {vfinite : Config 1 → Prop} (hfinite : ∀ᵐ ω ∂P, vfinite ω)
    (enc : Config 1 → Finset (ℤ × ℤ)) (bad : Config 1 → (ℤ × ℤ) → Prop) :
    let B := {ω | ω ∉ A ∧ vfinite ω ∧ ∃ ij ∈ enc ω, bad ω ij}
    ∀ᵐ ω ∂P, (∃ ij ∈ enc ω, bad ω ij) → ω ∈ toMeasurable P (A ∪ B) := by
  intro B
  filter_upwards [hfinite] with ω hω hbad
  apply subset_toMeasurable P (A ∪ B)
  by_cases hA : ω ∈ A
  · exact Or.inl hA
  · exact Or.inr ⟨hA, hω, hbad⟩

open scoped Classical in
private theorem many_dense_chain_cover {R : Finset ℕ} {b : ℕ} {δ : ℝ}
    {ω : Config 1} (regular fail : ℕ → Prop)
    (S : ℕ × (ℤ × ℤ) → Set (Edge 1)) (d₀ : ℕ × (ℤ × ℤ) → Set (Config 1))
    (d : ℕ × (ℤ × ℤ) → ℕ × (ℤ × ℤ) → Set (Config 1))
    (Z : ℕ → Finset (ℤ × ℤ)) (center : ℕ → ℤ × ℤ)
    (hcount : ((R.filter fun j => ¬ regular j).card : ℝ) ≤ δ / 4 * R.card)
    (hfail : δ * (R.card : ℝ) < (R.filter fail).card)
    (hcenter : ∀ j ∈ R, center j ∈ Z j)
    (hstart : ∀ j ∈ R, regular j → ω ∈ d₀ (j, center j))
    (hchild : ∀ i j, i ∈ R → j ∈ R → i < j → i % b = j % b →
      regular j → regular i → fail j →
        S (i, center i) ⊆ S (j, center j) ∧ ω ∈ d (j, center j) (i, center i)) :
    let spaced (V : Finset ℕ) := ∀ j ∈ V, ∀ j' ∈ V, j % b = j' % b
    let Elist (V : Finset ℕ) := if spaced V then manyListEvent S d₀ d Z V else univ
    ∃ U ⊆ R, 3 * δ / 4 * R.card < (U.card : ℝ) ∧ ∀ V ⊆ U, ω ∈ Elist V := by
  intro spaced Elist
  let J := R.filter fail
  let U := J.filter regular
  have hcount' : ((J.filter fun j => ¬ regular j).card : ℝ) ≤ δ / 4 * R.card := by
    refine le_trans ?_ hcount
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
  have hsplit : (U.card : ℝ) + ((J.filter fun j => ¬ regular j).card : ℝ) = J.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := J) (p := regular)
  refine ⟨U, (Finset.filter_subset _ _).trans (Finset.filter_subset _ _),
    by linarith only [hcount', hsplit, hfail], ?_⟩
  intro V hVU
  by_cases hs : spaced V
  · simp only [Elist, ite_eq_left hs]
    by_cases hV : 0 < V.card
    · simp only [manyListEvent, dite_eq_left hV, mem_ofPred_eq]
      let m := V.card - 1
      let ex (l : Fin (m + 1)) := manyDescending V (Fin.cast (Nat.sub_add_cancel hV) l)
      have hgood (l : Fin (m + 1)) : ex l ∈ R ∧ fail (ex l) ∧ regular (ex l) := by
        obtain ⟨hJ, hreg⟩ := Finset.mem_filter.mp (hVU (manyDescending_mem V _))
        exact ⟨(Finset.mem_filter.mp hJ).1, (Finset.mem_filter.mp hJ).2, hreg⟩
      have hcStep (l : Fin m) :
          S (ex l.succ, center (ex l.succ)) ⊆ S (ex l.castSucc, center (ex l.castSucc)) ∧
            ω ∈ d (ex l.castSucc, center (ex l.castSucc)) (ex l.succ, center (ex l.succ)) := by
        have hd : ex l.succ < ex l.castSucc := manyDescending_strictAnti V
          (show Fin.cast (Nat.sub_add_cancel hV) l.castSucc <
              Fin.cast (Nat.sub_add_cancel hV) l.succ from l.castSucc_lt_succ)
        exact hchild _ _ (hgood l.succ).1 (hgood l.castSucc).1 hd
          (hs _ (manyDescending_mem V _) _ (manyDescending_mem V _))
          (hgood l.castSucc).2.2 (hgood l.succ).2.2 (hgood l.castSucc).2.1
      exact ⟨fun l => center (ex l), fun l => hcenter _ (hgood l).1, fun l => (hcStep l).1,
        hstart _ (hgood 0).1 (hgood 0).2.2, fun l => (hcStep l).2⟩
    · simp only [manyListEvent, dite_eq_right hV, mem_univ]
  · simp only [Elist, ite_eq_right hs, mem_univ]

private theorem many_nat_grid_margin {i₀ i₁ x : ℤ} {T j : ℕ}
    (h : i₀ + 20 * T * 2 ^ j ≤ x ∧ x + 20 * T * 2 ^ j ≤ i₁) :
    i₀ + 20 * ((T * 2 ^ j : ℕ) : ℤ) ≤ x ∧ x + 20 * ((T * 2 ^ j : ℕ) : ℤ) ≤ i₁ := by
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc] using h

private theorem many_step_margin {i₀ i₁ x : ℤ} {T₀ j : ℕ}
    (h : i₀ + 20 * ((T₀ : ℤ) + 2) * 2 ^ j ≤ x ∧ x + 20 * ((T₀ : ℤ) + 2) * 2 ^ j ≤ i₁) :
    i₀ + 3 * ((T₀ : ℤ) + 2) * 2 ^ j ≤ x ∧ x + 3 * ((T₀ : ℤ) + 2) * 2 ^ j ≤ i₁ := by
  have hle : (3 : ℤ) * (T₀ + 2) * 2 ^ j ≤ 20 * (T₀ + 2) * 2 ^ j := by
    gcongr
    norm_num
  exact ⟨(add_le_add_right hle i₀).trans h.1, (add_le_add_right hle x).trans h.2⟩

private theorem many_step_gap {B : ℝ} {b i j : ℕ}
    (hB : B ≤ (2 : ℝ) ^ b) (hij : i < j) (hmod : i % b = j % b) :
    B * (2 : ℝ) ^ i ≤ (2 : ℝ) ^ j := by
  calc
    _ ≤ (2 : ℝ) ^ b * (2 : ℝ) ^ i := mul_le_mul_of_nonneg_right hB (by positivity)
    _ = (2 : ℝ) ^ (i + b) := by rw [pow_add, mul_comm]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (many_add_le_of_mod_eq hij hmod)

open Classical in
/-- The statement assumed as `h_regular_radii_of_useful` in
`encounter_many_fail_le_of_useful_of_inputs`. -/
private abbrev RegularRadiiOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (lam₁ lam₂ υ A₀ : ℝ) (_hlam₁ : 0 < lam₁)
    (_hlam₁₂ : lam₁ < lam₂) (_hlam₂ : lam₂ < 1 / 20) (_hυ : 0 < υ) (_hυ' : υ < lam₁ / 2)
    (_hA₀ : 1 ≤ A₀) (T₀ : ℕ) (_hT₀ : 4 ≤ T₀) (D₀ : ℝ) (_hD₀ : 1 ≤ D₀),
    ∀ δ₁ : ℝ, 0 < δ₁ →
    ∃ α Creg D CD : ℝ, 0 < α ∧ 0 < Creg ∧ 10 * ((T₀ : ℝ) + 2) < D ∧ 10 * Creg < D ∧
      10 * (D₀ + 2) < D ∧ 0 < CD ∧
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ i₀ i₁ : ℤ, i₀ < i₁ →
      ((((i₁ - i₀) * (k ^ 19 : ℕ) : ℤ)) : ℝ) ≤ 3 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) →
      ∀ f g : Fin 2 → ℤ → EReal,
      (∀ J, ∀ᵐ ω ∂P, layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J) ω ≠ ⊤ ∧
        layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J) ω ≠ ⊥) →
      P {ω | ∃ ij ∈ (Finset.Icc i₀ i₁) ×ˢ (Finset.Icc (-((k ^ 20 : ℕ) : ℤ) ^ 3) (((k ^ 20 : ℕ) : ℤ)
        ^ 3)),
        2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ) ≤ (((ij.1 - i₀) * (k ^ 19 : ℕ) : ℤ) : ℝ) ∧
        2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ) ≤ (((i₁ - ij.1) * (k ^ 19 : ℕ) : ℤ) : ℝ) ∧
        |ij.2 * (⌊scaleW μ (k ^ 19 : ℕ) t⌋₊ : ℤ)| ≤ ((k ^ 20 : ℕ) : ℤ) ^ 3 ∧
        δ₁ * ((radiiExps (k ^ 20) (k ^ 19) lam₁ lam₂).card : ℝ) <
          (((radiiExps (k ^ 20) (k ^ 19) lam₁ lam₂).filter fun j : ℕ =>
            ¬ IsRegularRadius F μ t (k ^ 19) i₀ i₁ f g (Real.log ((k ^ 20 : ℕ) : ℝ) ^ A₀)
              (2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ)) T₀ D₀ α Creg D CD (2 ^ j) ij.1
              (ij.2 * ⌊scaleW μ (k ^ 19 : ℕ) t⌋₊) ω).card : ℝ)} ≤
        ENNReal.ofReal (C * ((k ^ 20 : ℕ) : ℝ) ^ (-20 : ℝ))

open Classical in
/-- The statement assumed as `h_condOutside_approach_ge_half_of_regularRadius` in
`encounter_many_fail_le_of_useful_of_inputs`. -/
private abbrev CondOutsideApproachGeHalfOfRegularRadiusInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (lam₁ lam₂ υ A₀ : ℝ) (_hlam₁ : 0 < lam₁)
    (_hlam₁₂ : lam₁ < lam₂) (_hlam₂ : lam₂ < 1 / 20) (_hυ : 0 < υ) (_hυ' : υ < lam₁ / 2)
    (_hA₀ : 1 ≤ A₀) (T₀ : ℕ) (_hT₀ : 4 ≤ T₀) (D₀ α Creg D CD : ℝ) (_hD₀ : 1 ≤ D₀) (_hα : 0 < α)
    (_hCreg : 0 < Creg) (_hD : 10 * ((T₀ : ℝ) + 2) < D) (_hDC : 10 * Creg < D) (_hCD : 0 < CD),
    ∃ C₀s : ℝ, 10 ≤ C₀s ∧ ∀ C₀ : ℝ, C₀s ≤ C₀ →
    ∀ G : ℕ → ℝ → ℕ → ℤ → ℤ → Set (Config 1),
    (∀ k t ρ κ y, MeasurableSet (G k t ρ κ y) ∧
      IsDeterminedOutside (approachBoxEdges μ t (k ^ 19) ρ κ y)ᶜ (G k t ρ κ y)) →
    (∃ k₁ ρ₁ : ℕ, ∀ k : ℕ, k₁ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ ρ : ℕ, ρ₁ ≤ ρ → ∀ κ y : ℤ,
      ENNReal.ofReal (9 / 10) ≤ P (G k t ρ κ y)) →
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ i₀ i₁ : ℤ, i₀ < i₁ →
      ((((i₁ - i₀) * (k ^ 19 : ℕ) : ℤ)) : ℝ) ≤ 3 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) →
      ∀ (f g : Fin 2 → ℤ → EReal) (j : ℕ),
      ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₂) ≤ ((2 ^ j * k ^ 19 : ℕ) : ℝ) →
      ((2 ^ j * k ^ 19 : ℕ) : ℝ) ≤ ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁) →
      ∀ (i h : ℤ) (ω : Config 1),
      2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ) ≤ (((i - i₀) * (k ^ 19 : ℕ) : ℤ) : ℝ) →
      2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ) ≤ (((i₁ - i) * (k ^ 19 : ℕ) : ℤ) : ℝ) →
      (∀ J, layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J) ω ≠ ⊤ ∧
        layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J) ω ≠ ⊥) →
      IsEncounter μ t (k ^ 19) i₀ i₁ f g (Real.log ((k ^ 20 : ℕ) : ℝ) ^ A₀)
        (2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ)) i h ω →
      IsRegularRadius F μ t (k ^ 19) i₀ i₁ f g (Real.log ((k ^ 20 : ℕ) : ℝ) ^ A₀)
        (2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ)) T₀ D₀ α Creg D CD (2 ^ j) i h ω →
      (1 / 2 : ℝ≥0∞) ≤ condOutside (fun _ : Edge 1 => F)
        (resampleCylinderEdges μ t (k ^ 19) (2 ^ j) (T₀ + 2) D (gridCut (2 ^ j) i)
          (gridHeight μ t (k ^ 19) (2 ^ j) i h))
        (approachEvent μ t (k ^ 19) i₀ i₁ f g ((T₀ + 2) * 2 ^ j) C₀ (gridCut (2 ^ j) i)
            (gridHeight μ t (k ^ 19) (2 ^ j) i h) ∩
          G k t ((T₀ + 2) * 2 ^ j) (gridCut (2 ^ j) i) (gridHeight μ t (k ^ 19) (2 ^ j) i h)) ω

open Classical in
/-- The statement assumed as `h_approach_moment_of_useful` in
`encounter_many_fail_le_of_useful_of_inputs`. -/
private abbrev ApproachMomentOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∀ C₀ : ℝ, 10 ≤ C₀ → ∀ Dstar : ℕ, 1 ≤ Dstar → ∀ j : ℕ, 1 ≤ j → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ ρ₀ : ℕ, ∃ G : ℕ → ℝ → ℕ → ℤ → ℤ → Set (Config 1),
    (∀ k t ρ κ y, MeasurableSet (G k t ρ κ y) ∧
      IsDeterminedOutside (approachBoxEdges μ t (k ^ 19) ρ κ y)ᶜ (G k t ρ κ y)) ∧
    ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ ρ : ℕ, ρ₀ ≤ ρ →
      ((ρ * k ^ 19 : ℕ) : ℝ) ≤ 4 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) →
      (∀ κ y : ℤ, ENNReal.ofReal (1 - ε) ≤ P (G k t ρ κ y)) ∧
      ∀ (i₀ i₁ : ℤ) (Z : Finset (ℤ × ℤ)),
        (∀ z ∈ Z, i₀ + 20 * ρ ≤ z.1 ∧ z.1 + 20 * ρ ≤ i₁) →
        (∀ a c : ℝ, (Z.filter fun z => a ≤ ((z.1 * (k ^ 19 : ℕ) : ℤ) : ℝ) ∧
            ((z.1 * (k ^ 19 : ℕ) : ℤ) : ℝ) < a + ((ρ * k ^ 19 : ℕ) : ℝ) ∧
            c ≤ lineOffset t 0 (cutSite (k ^ 19) z.1 z.2) ∧
            lineOffset t 0 (cutSite (k ^ 19) z.1 z.2) < c + scaleW μ (ρ * k ^ 19 : ℕ) t).card ≤
          Dstar) →
        ∀ (x : Config 1) (f g : Fin 2 → ℤ → EReal),
        (∀ J, ∀ᵐ ξ ∂Measure.infinitePi (fun _ : Edge 1 => F),
          layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J)
              (refill (⋃ z ∈ Z, approachBoxEdges μ t (k ^ 19) ρ z.1 z.2) x ξ) ≠ ⊤ ∧
          layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J)
              (refill (⋃ z ∈ Z, approachBoxEdges μ t (k ^ 19) ρ z.1 z.2) x ξ) ≠ ⊥) →
        ∫⁻ ξ, (∑ z ∈ Z, (approachEvent μ t (k ^ 19) i₀ i₁ f g ρ C₀ z.1 z.2 ∩ G k t ρ z.1
          z.2).indicator
            (fun _ => (1 : ℝ≥0∞))
            (refill (⋃ z ∈ Z, approachBoxEdges μ t (k ^ 19) ρ z.1 z.2) x ξ)) ^ j
          ∂Measure.infinitePi (fun _ : Edge 1 => F) ≤ ENNReal.ofReal C

open Classical in
/-- The statement assumed as `h_condOutside_crossingFail_le_of_useful` in
`encounter_many_fail_le_of_useful_of_inputs`. -/
private abbrev CondOutsideCrossingFailLeOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (lam₁ lam₂ : ℝ) (_hlam₁ : 0 < lam₁)
    (_hlam₁₂ : lam₁ < lam₂) (_hlam₂ : lam₂ < 1 / 20) (T₀ : ℕ) (_hT₀ : 4 ≤ T₀) (τ D : ℝ)
    (_hτ : 0 < τ) (_hτ' : τ < 1 / 4) (_hD : 10 * ((T₀ : ℝ) + 2) < D),
    ∀ M₀ : ℝ, 0 < M₀ → ∀ ξ : ℝ, 0 < ξ → ∃ σ₀ : ℝ, 0 < σ₀ ∧ σ₀ ≤ 1 ∧ ∀ σ : ℝ, 0 < σ → σ ≤ σ₀ →
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ i₀ i₁ : ℤ, i₀ < i₁ →
      ((((i₁ - i₀) * (k ^ 19 : ℕ) : ℤ)) : ℝ) ≤ 3 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) →
      ∀ (f g : Fin 2 → ℤ → EReal) (j : ℕ),
      ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₂) ≤ ((2 ^ j * k ^ 19 : ℕ) : ℝ) →
      ((2 ^ j * k ^ 19 : ℕ) : ℝ) ≤ ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁) →
      ∀ (κ y : ℤ) (ω : Config 1), i₀ + 3 * (T₀ + 2) * 2 ^ j ≤ κ → κ + 3 * (T₀ + 2) * 2 ^ j ≤ i₁ →
      (∀ J, ∀ᵐ ξ' ∂Measure.infinitePi (fun _ : Edge 1 => F),
        layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J)
            (refill (resampleCylinderEdges μ t (k ^ 19) (2 ^ j) (T₀ + 2) D κ y) ω ξ') ≠ ⊤ ∧
        layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J)
            (refill (resampleCylinderEdges μ t (k ^ 19) (2 ^ j) (T₀ + 2) D κ y) ω ξ') ≠ ⊥) →
      condOutside (fun _ : Edge 1 => F) (resampleCylinderEdges μ t (k ^ 19) (2 ^ j) (T₀ + 2) D κ y)
        (crossingFailSet μ t (k ^ 19) i₀ i₁ f g (2 ^ j) (T₀ + 2) T₀ D σ M₀ τ κ y) ω ≤
        ENNReal.ofReal ξ

open Classical in
/-- The statement assumed as `h_child_of_regularRadius` in
`encounter_many_fail_le_of_useful_of_inputs`. -/
private abbrev ChildOfRegularRadiusInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (lam₁ lam₂ υ A₀ : ℝ) (_hlam₁ : 0 < lam₁)
    (_hlam₁₂ : lam₁ < lam₂) (_hlam₂ : lam₂ < 1 / 20) (_hυ : 0 < υ) (_hυ' : υ < lam₁ / 2)
    (_hA₀ : 1 ≤ A₀) (T₀ : ℕ) (_hT₀ : 4 ≤ T₀) (D₀ τ α Creg D CD : ℝ) (_hD₀ : 1 ≤ D₀) (_hτ : 0 < τ)
    (_hτ' : τ < 1 / 4) (_hα : 0 < α) (_hCreg : 0 < Creg) (_hD : 10 * ((T₀ : ℝ) + 2) < D)
    (_hDC : 10 * Creg < D) (_hDD₀ : 10 * (D₀ + 2) < D) (_hCD : 0 < CD),
    ∃ C₀s : ℝ, 10 ≤ C₀s ∧ ∀ C₀ : ℝ, C₀s ≤ C₀ →
    ∀ G : ℕ → ℝ → ℕ → ℤ → ℤ → Set (Config 1),
    (∀ k t ρ κ y, MeasurableSet (G k t ρ κ y) ∧
      IsDeterminedOutside (approachBoxEdges μ t (k ^ 19) ρ κ y)ᶜ (G k t ρ κ y)) →
    (∃ k₁ ρ₁ : ℕ, ∀ k : ℕ, k₁ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ ρ : ℕ, ρ₁ ≤ ρ → ∀ κ y : ℤ,
      ENNReal.ofReal (9 / 10) ≤ P (G k t ρ κ y)) →
    ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ σ : ℝ, 0 < σ → σ ≤ 1 → ∃ Bstar : ℝ, 1 ≤ Bstar ∧ ∃ k₀ : ℕ,
    ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ i₀ i₁ : ℤ, i₀ < i₁ →
      ((((i₁ - i₀) * (k ^ 19 : ℕ) : ℤ)) : ℝ) ≤ 3 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) →
      ∀ (f g : Fin 2 → ℤ → EReal) (j j' : ℕ),
      ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₂) ≤ ((2 ^ j' * k ^ 19 : ℕ) : ℝ) →
      ((2 ^ j * k ^ 19 : ℕ) : ℝ) ≤ ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁) →
      Bstar * 2 ^ j' ≤ 2 ^ j →
      ∀ (i h : ℤ) (ω : Config 1),
      2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ) ≤ (((i - i₀) * (k ^ 19 : ℕ) : ℤ) : ℝ) →
      2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ) ≤ (((i₁ - i) * (k ^ 19 : ℕ) : ℤ) : ℝ) →
      (∀ J, layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J) ω ≠ ⊤ ∧
        layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J) ω ≠ ⊥) →
      IsEncounter μ t (k ^ 19) i₀ i₁ f g (Real.log ((k ^ 20 : ℕ) : ℝ) ^ A₀)
        (2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ)) i h ω →
      IsRegularRadius F μ t (k ^ 19) i₀ i₁ f g (Real.log ((k ^ 20 : ℕ) : ℝ) ^ A₀)
        (2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ)) T₀ D₀ α Creg D CD (2 ^ j) i h ω →
      IsRegularRadius F μ t (k ^ 19) i₀ i₁ f g (Real.log ((k ^ 20 : ℕ) : ℝ) ^ A₀)
        (2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ)) T₀ D₀ α Creg D CD (2 ^ j') i h ω →
      ¬ RadiusPasses μ t (k ^ 19) i₀ i₁ f g σ D₀ τ T₀ (2 ^ j) (cutSite (k ^ 19) i h) ω →
      resampleCylinderEdges μ t (k ^ 19) (2 ^ j') (T₀ + 2) D (gridCut (2 ^ j') i)
          (gridHeight μ t (k ^ 19) (2 ^ j') i h) ⊆
        resampleCylinderEdges μ t (k ^ 19) (2 ^ j) (T₀ + 2) D (gridCut (2 ^ j) i)
          (gridHeight μ t (k ^ 19) (2 ^ j) i h) ∧
      (1 / 2 : ℝ≥0∞) ≤ condOutside (fun _ : Edge 1 => F)
        (resampleCylinderEdges μ t (k ^ 19) (2 ^ j') (T₀ + 2) D (gridCut (2 ^ j') i)
          (gridHeight μ t (k ^ 19) (2 ^ j') i h))
        (approachEvent μ t (k ^ 19) i₀ i₁ f g ((T₀ + 2) * 2 ^ j') C₀ (gridCut (2 ^ j') i)
            (gridHeight μ t (k ^ 19) (2 ^ j') i h) ∩
          G k t ((T₀ + 2) * 2 ^ j') (gridCut (2 ^ j') i) (gridHeight μ t (k ^ 19) (2 ^ j') i h) ∩
          crossingFailSet μ t (k ^ 19) i₀ i₁ f g (2 ^ j) (T₀ + 2) T₀ D σ M₀ τ (gridCut (2 ^ j) i)
            (gridHeight μ t (k ^ 19) (2 ^ j) i h)) ω

open Classical in
/-- The statement assumed as `h_setLIntegral_encounterSet_card_le_of_useful` in
`encounter_many_fail_le_of_useful_of_inputs`. -/
private abbrev SetLIntegralEncounterSetCardLeOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (lam₁ υ A₀ : ℝ) (_hlam₁ : 0 < lam₁) (_hlam₁' : lam₁ <
      1 / 20)
    (_hυ : 0 < υ) (_hυ' : υ < lam₁ / 2) (_hA₀ : 1 ≤ A₀),
    ∀ b : ℝ, 0 < b → ∀ CB : ℝ, 0 < CB → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ i₀ i₁ : ℤ, i₀ < i₁ →
      ((((i₁ - i₀) * (k ^ 19 : ℕ) : ℤ)) : ℝ) ≤ 3 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) →
      ∀ f g : Fin 2 → ℤ → EReal,
      (∀ J, ∀ᵐ ω ∂P, layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J) ω ≠ ⊤ ∧
        layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J) ω ≠ ⊥) →
      ∀ B : Set (Config 1), P B ≤ ENNReal.ofReal (CB * ((k ^ 20 : ℕ) : ℝ) ^ (-b)) →
      ∫⁻ ω in B, ((encounterSet μ t (k ^ 20) (k ^ 19) i₀ i₁ f g
          (Real.log ((k ^ 20 : ℕ) : ℝ) ^ A₀) (2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ)) ω).card :
            ℝ≥0∞) ∂P ≤
        ENNReal.ofReal (C * ((k ^ 20 : ℕ) : ℝ) ^ (-(b / 4)))

open Classical in
private theorem encounter_many_fail_le_of_useful_of_inputs_core_part1 (F : Measure ℝ≥0)
    (P : Measure (Config (1 : ℕ))) (μ : PtNorm (1 : ℕ)) (lam₁ lam₂ υ : ℝ) (T₀ : ℕ)
    (_hT₀ : (4 : ℕ) ≤ T₀) :
    let T : ℕ := T₀ + (2 : ℕ)
    ∀ (_hT : (1 : ℕ) ≤ T) (_kR : ℕ) (C₀r : ℝ) (C₀p : ℝ),
    let C₀ : ℝ := max C₀r C₀p
    ∀ (C₂ : ℝ) (kM : ℕ) (ρM : ℕ) (G₀ : ℕ → ℝ → ℕ → ℤ → ℤ → Set (Config (1 : ℕ)))
      (_hMoment : ∀ (k : ℕ), kM ≤ k → ∀ (t : ℝ), |t| ≤ (5 / 4 : ℝ) → ∀ (ρ : ℕ), ρM ≤ ρ → (↑(ρ * k
          ^ (19 : ℕ)) : ℝ) ≤ (4 : ℝ) * (↑(k ^ (20 : ℕ)) : ℝ) ^ (1.01 : ℝ) → (∀ (κ y : ℤ),
          ENNReal.ofReal ((1 : ℝ) - (1 / 10 : ℝ)) ≤ (P : Set (Config (1 : ℕ)) → ℝ≥0∞) (G₀ k t ρ κ
          y)) ∧ ∀ (i₀ i₁ : ℤ) (Z : Finset (ℤ × ℤ)), (∀ z ∈ Z, i₀ + (20 : ℤ) * (↑ρ : ℤ) ≤ z.1 ∧ z.1
          + (20 : ℤ) * (↑ρ : ℤ) ≤ i₁) → (∀ (a c : ℝ), {z ∈ Z | a ≤ (↑(z.1 * (↑(k ^ (19 : ℕ)) : ℤ))
          : ℝ) ∧ (↑(z.1 * (↑(k ^ (19 : ℕ)) : ℤ)) : ℝ) < a + (↑(ρ * k ^ (19 : ℕ)) : ℝ) ∧ c ≤
          lineOffset t (0 : ℝ) (cutSite (k ^ (19 : ℕ)) z.1 z.2) ∧ lineOffset t (0 : ℝ) (cutSite (k
          ^ (19 : ℕ)) z.1 z.2) < c + scaleW μ (↑(ρ * k ^ (19 : ℕ)) : ℝ) t}.card ≤ (T + (1 : ℕ)) *
          ((2 : ℕ) * T + (1 : ℕ))) → ∀ (x : Config (1 : ℕ)) (f g : Fin (2 : ℕ) → ℤ → EReal), (∀ (J
          : Fin (2 : ℕ)), ∀ᵐ (ξ : Edge (1 : ℕ) → ℝ≥0) ∂Measure.infinitePi fun (_x : Edge (1 : ℕ)) ↦
          F, layeredValue μ t (k ^ (19 : ℕ)) i₀ i₁ (f J) (g J) (refill (⋃ z ∈ Z, approachBoxEdges
          μ t (k ^ (19 : ℕ)) ρ z.1 z.2) x ξ) ≠ ⊤ ∧ layeredValue μ t (k ^ (19 : ℕ)) i₀ i₁ (f J) (g
          J) (refill (⋃ z ∈ Z, approachBoxEdges μ t (k ^ (19 : ℕ)) ρ z.1 z.2) x ξ) ≠ ⊥) → (∫⁻ (ξ :
          Edge (1 : ℕ) → ℝ≥0), (∑ z ∈ Z, (approachEvent μ t (k ^ (19 : ℕ)) i₀ i₁ f g ρ C₀ z.1 z.2
          ∩ G₀ k t ρ z.1 z.2).indicator (fun (_x : Config (1 : ℕ)) ↦ (1 : ℝ≥0∞)) (refill (⋃ z ∈ Z,
          approachBoxEdges μ t (k ^ (19 : ℕ)) ρ z.1 z.2) x ξ)) ^ (2 : ℕ) ∂Measure.infinitePi fun
          (_x : Edge (1 : ℕ)) ↦ F) ≤ ENNReal.ofReal C₂),
    let admissible : ℕ → ℕ → Prop := fun (k ρ : ℕ) ↦ (↑(ρ * k ^ (19 : ℕ)) : ℝ) ≤ (4 : ℝ) * (↑(k ^
        (20 : ℕ)) : ℝ) ^ (1.01 : ℝ)
    let G : ℕ → ℝ → ℕ → ℤ → ℤ → Set (Config (1 : ℕ)) := fun (k : ℕ) (t : ℝ) (ρ : ℕ) (κ y : ℤ) ↦ if
        admissible k ρ then G₀ k t ρ κ y else univ
    ∀ (_kN : ℕ) (_kB : ℕ) (_kC : ℕ) (_kA : ℕ) (_kE : ℕ) (_kQ : ℕ) (kS : ℕ) (_hkS : kS ≥ (1 : ℕ))
      (_hSc : ∀ k ≥ kS, ∀ (t : ℝ), |t| ≤ (5 / 4 : ℝ) → ∀ (ρ : ℕ), (↑(k ^ (20 : ℕ)) : ℝ) ^ ((1 : ℝ)
          - lam₂) ≤ (↑(ρ * k ^ (19 : ℕ)) : ℝ) → (↑(ρ * k ^ (19 : ℕ)) : ℝ) ≤ (↑(k ^ (20 : ℕ)) : ℝ)
          ^ ((1 : ℝ) - lam₁) →
          have L := k ^ (19 : ℕ);
          have n := (↑(k ^ (20 : ℕ)) : ℝ);
          have T := T₀ + (2 : ℕ);
          ρM ≤ T * ρ ∧ (1 : ℝ) ≤ scaleW μ (↑(ρ * L) : ℝ) t ∧ scaleW μ (↑(T * ρ * L) : ℝ) t ≤ (↑T :
          ℝ) * scaleW μ (↑(ρ * L) : ℝ) t ∧ (↑(T * ρ * L) : ℝ) ≤ (4 : ℝ) * n ^ (1.01 : ℝ) ∧ (21 :
          ℝ) * (↑T : ℝ) * (↑ρ : ℝ) * (↑L : ℝ) ≤ (2 : ℝ) * n ^ ((1 : ℝ) - lam₁ + υ)) (k : ℕ)
      (t : ℝ) (_ht : |t| ≤ (5 / 4 : ℝ)) (i₀ : ℤ) (i₁ : ℤ) (f : Fin (2 : ℕ) → ℤ → EReal)
      (g : Fin (2 : ℕ) → ℤ → EReal) (_hkM : kM ≤ k) (_hkS' : kS ≤ k),
    let n : ℕ := k ^ (20 : ℕ)
    let L : ℕ := k ^ (19 : ℕ)
    let R : Finset ℕ := radiiExps n L lam₁ lam₂
    let Rstar : ℝ := (2 : ℝ) * (↑n : ℝ) ^ ((1 : ℝ) - lam₁ + υ)
    let ν : Edge (1 : ℕ) → Measure ℝ≥0 := fun (_x : Edge (1 : ℕ)) ↦ F
    let vfinite : Config (1 : ℕ) → Prop := fun (ω : Config (1 : ℕ)) ↦ ∀ (J : Fin (2 : ℕ)),
        layeredValue μ t L i₀ i₁ (f J) (g J) ω ≠ ⊤ ∧ layeredValue μ t L i₀ i₁ (f J) (g J) ω ≠ ⊥
    let window : Finset (ℤ × ℤ) := Finset.Icc i₀ i₁ ×ˢ Finset.Icc (-(↑n : ℤ) ^ (3 : ℕ)) ((↑n : ℤ)
        ^ (3 : ℕ))
    let height : ℤ × ℤ → ℤ := fun (ij : ℤ × ℤ) ↦ ij.2 * (↑⌊scaleW μ (↑L : ℝ) t⌋₊ : ℤ)
    let fine : Finset (ℤ × ℤ) := {ij ∈ window | Rstar ≤ (↑((ij.1 - i₀) * (↑L : ℤ)) : ℝ) ∧ Rstar ≤
        (↑((i₁ - ij.1) * (↑L : ℤ)) : ℝ) ∧ |height ij| ≤ (↑n : ℤ) ^ (3 : ℕ)}
    let center : ℕ → ℤ × ℤ → ℤ × ℤ := fun (j : ℕ) (ij : ℤ × ℤ) ↦ (gridCut ((2 : ℕ) ^ j) ij.1,
        gridHeight μ t L ((2 : ℕ) ^ j) ij.1 (height ij))
    let Z : ℕ → Finset (ℤ × ℤ) := fun (j : ℕ) ↦ Finset.image (center j) fine
    let A : ℕ × ℤ × ℤ → Set (Config (1 : ℕ)) := fun (z : ℕ × ℤ × ℤ) ↦ approachEvent μ t L i₀ i₁ f
        g (T * (2 : ℕ) ^ z.1) C₀ z.2.1 z.2.2 ∩ G k t (T * (2 : ℕ) ^ z.1) z.2.1 z.2.2
    let box : ℕ × ℤ × ℤ → Set (Edge (1 : ℕ)) := fun (z : ℕ × ℤ × ℤ) ↦ approachBoxEdges μ t L (T *
        (2 : ℕ) ^ z.1) z.2.1 z.2.2
    ∀ (_hL : (0 : ℕ) < L)
      (_hradius : ∀ j ∈ R, (↑n : ℝ) ^ ((1 : ℝ) - lam₂) ≤ (↑((2 : ℕ) ^ j * L) : ℝ) ∧ (↑((2 : ℕ) ^ j
          * L) : ℝ) ≤ (↑n : ℝ) ^ ((1 : ℝ) - lam₁))
      (_hsize : ∀ j ∈ R,
          have L := k ^ (19 : ℕ);
          have n := (↑(k ^ (20 : ℕ)) : ℝ);
          have T := T₀ + (2 : ℕ);
          ρM ≤ T * (2 : ℕ) ^ j ∧ (1 : ℝ) ≤ scaleW μ (↑((2 : ℕ) ^ j * L) : ℝ) t ∧ scaleW μ (↑(T *
          (2 : ℕ) ^ j * L) : ℝ) t ≤ (↑T : ℝ) * scaleW μ (↑((2 : ℕ) ^ j * L) : ℝ) t ∧ (↑(T * (2 :
          ℕ) ^ j * L) : ℝ) ≤ (4 : ℝ) * n ^ (1.01 : ℝ) ∧ (21 : ℝ) * (↑T : ℝ) * (↑((2 : ℕ) ^ j) : ℝ)
          * (↑L : ℝ) ≤ (2 : ℝ) * n ^ ((1 : ℝ) - lam₁ + υ)) (_hρ : ∀ (j : ℕ), (1 : ℕ) ≤ (2 : ℕ) ^ j)
      (_hmargin : ∀ j ∈ R, ∀ z ∈ Z j, i₀ + (20 : ℤ) * (↑T : ℤ) * (2 : ℤ) ^ j ≤ z.1 ∧ z.1 + (20 :
          ℤ) * (↑T : ℤ) * (2 : ℤ) ^ j ≤ i₁)
      (_hpacking : ∀ j ∈ R, ∀ Y ⊆ Z j, ∀ (a c : ℝ), {z ∈ Y | a ≤ (↑(z.1 * (↑L : ℤ)) : ℝ) ∧ (↑(z.1
          * (↑L : ℤ)) : ℝ) < a + (↑((T₀ + (2 : ℕ)) * (2 : ℕ) ^ j * L) : ℝ) ∧ c ≤ lineOffset t (0 :
          ℝ) (cutSite L z.1 z.2) ∧ lineOffset t (0 : ℝ) (cutSite L z.1 z.2) < c + scaleW μ (↑((T₀
          + (2 : ℕ)) * (2 : ℕ) ^ j * L) : ℝ) t}.card ≤ (T₀ + (2 : ℕ) + (1 : ℕ)) * ((2 : ℕ) * (T₀ +
          (2 : ℕ)) + (1 : ℕ))) (j : ℕ) (_hj : j ∈ R) (Y : Finset (ℤ × ℤ)) (_hY : Y ⊆ Z j),
    let H : Set (Edge (1 : ℕ)) := ⋃ z ∈ Y, box (j, z)
    ∀ (x : Edge (1 : ℕ) → ℝ≥0)
      (_hx : ∀ᵐ (ξ : Edge (1 : ℕ) → ℝ≥0) ∂Measure.infinitePi ν, vfinite (refill H x ξ)),
    condOutsideLIntegral ν (⋃ z ∈ Y, box (j, z)) (fun (ω : Edge (1 : ℕ) → ℝ≥0) ↦ (∑ z ∈ Y, (A (j,
        z)).indicator (fun (_x : Config (1 : ℕ)) ↦ (1 : ℝ≥0∞)) ω) ^ (2 : ℕ)) x ≤ ENNReal.ofReal C₂
          := by
  intro T hT kR C₀r C₀p C₀ C₂ kM ρM G₀ hMoment admissible G kN kB kC kA kE kQ kS hkS hSc k t ht i₀
    i₁ f g hkM hkS' n L R Rstar ν vfinite window height fine center Z A box hL hradius hsize hρ
      hmargin hpacking j hj Y hY H x hx
  have hlen : admissible k (T * 2 ^ j) := (hsize j hj).2.2.2.1
  have hYM : ∀ z ∈ Y, i₀ + 20 * ((T * 2 ^ j : ℕ) : ℤ) ≤ z.1 ∧
      z.1 + 20 * ((T * 2 ^ j : ℕ) : ℤ) ≤ i₁ :=
    fun z hz => many_nat_grid_margin (hmargin j hj z (hY hz))
  have hm' := (hMoment k hkM t ht (T * 2 ^ j) (hsize j hj).1 hlen).2 i₀ i₁ Y
    hYM (hpacking j hj Y hY) x f g
    (fun J => hx.mono fun ω hω => hω J)
  simpa only [condOutsideLIntegral, box, A, G, ite_eq_left hlen] using hm'

open Classical in
private theorem encounter_many_fail_le_of_useful_of_inputs_core_hcover (F : Measure ℝ≥0)
    (μ : PtNorm (1 : ℕ)) (lam₁ lam₂ υ A₀ : ℝ) (T₀ : ℕ) (D₀ τ δ : ℝ) :
    let T : ℕ := T₀ + (2 : ℕ)
    ∀ (α : ℝ) (Creg : ℝ) (D : ℝ) (CD : ℝ) (C₀r : ℝ) (C₀p : ℝ),
    let C₀ : ℝ := max C₀r C₀p
    ∀ (G₀ : ℕ → ℝ → ℕ → ℤ → ℤ → Set (Config (1 : ℕ))),
    let admissible : ℕ → ℕ → Prop := fun (k ρ : ℕ) ↦ (↑(ρ * k ^ (19 : ℕ)) : ℝ) ≤ (4 : ℝ) * (↑(k ^
        (20 : ℕ)) : ℝ) ^ (1.01 : ℝ)
    let G : ℕ → ℝ → ℕ → ℤ → ℤ → Set (Config (1 : ℕ)) := fun (k : ℕ) (t : ℝ) (ρ : ℕ) (κ y : ℤ) ↦ if
        admissible k ρ then G₀ k t ρ κ y else univ
    ∀ (kN : ℕ)
      (_hN : ∀ (k : ℕ), kN ≤ k → ∀ (t : ℝ), |t| ≤ (5 / 4 : ℝ) → ∀ (i₀ i₁ : ℤ), i₀ < i₁ → (↑((i₁ -
          i₀) * (↑(k ^ (19 : ℕ)) : ℤ)) : ℝ) ≤ (3 : ℝ) * (↑(k ^ (20 : ℕ)) : ℝ) ^ (1.01 : ℝ) → ∀ (f
          g : Fin (2 : ℕ) → ℤ → EReal) (j : ℕ), (↑(k ^ (20 : ℕ)) : ℝ) ^ ((1 : ℝ) - lam₂) ≤ (↑((2 :
          ℕ) ^ j * k ^ (19 : ℕ)) : ℝ) → (↑((2 : ℕ) ^ j * k ^ (19 : ℕ)) : ℝ) ≤ (↑(k ^ (20 : ℕ)) :
          ℝ) ^ ((1 : ℝ) - lam₁) → ∀ (i h : ℤ) (ω : Config (1 : ℕ)), (2 : ℝ) * (↑(k ^ (20 : ℕ)) :
          ℝ) ^ ((1 : ℝ) - lam₁ + υ) ≤ (↑((i - i₀) * (↑(k ^ (19 : ℕ)) : ℤ)) : ℝ) → (2 : ℝ) * (↑(k ^
          (20 : ℕ)) : ℝ) ^ ((1 : ℝ) - lam₁ + υ) ≤ (↑((i₁ - i) * (↑(k ^ (19 : ℕ)) : ℤ)) : ℝ) → (∀
          (J : Fin (2 : ℕ)), layeredValue μ t (k ^ (19 : ℕ)) i₀ i₁ (f J) (g J) ω ≠ ⊤ ∧
          layeredValue μ t (k ^ (19 : ℕ)) i₀ i₁ (f J) (g J) ω ≠ ⊥) → IsEncounter μ t (k ^ (19 :
          ℕ)) i₀ i₁ f g (Real.log (↑(k ^ (20 : ℕ)) : ℝ) ^ A₀) ((2 : ℝ) * (↑(k ^ (20 : ℕ)) : ℝ) ^
          ((1 : ℝ) - lam₁ + υ)) i h ω → IsRegularRadius F μ t (k ^ (19 : ℕ)) i₀ i₁ f g (Real.log
          (↑(k ^ (20 : ℕ)) : ℝ) ^ A₀) ((2 : ℝ) * (↑(k ^ (20 : ℕ)) : ℝ) ^ ((1 : ℝ) - lam₁ + υ)) T₀
          D₀ α Creg D CD ((2 : ℕ) ^ j) i h ω → (1 / 2 : ℝ≥0∞) ≤ condOutside (fun (_x : Edge (1 :
          ℕ)) ↦ F) (resampleCylinderEdges μ t (k ^ (19 : ℕ)) ((2 : ℕ) ^ j) (T₀ + (2 : ℕ)) D
          (gridCut ((2 : ℕ) ^ j) i) (gridHeight μ t (k ^ (19 : ℕ)) ((2 : ℕ) ^ j) i h))
          (approachEvent μ t (k ^ (19 : ℕ)) i₀ i₁ f g ((T₀ + (2 : ℕ)) * (2 : ℕ) ^ j) C₀ (gridCut
          ((2 : ℕ) ^ j) i) (gridHeight μ t (k ^ (19 : ℕ)) ((2 : ℕ) ^ j) i h) ∩ G k t ((T₀ + (2 :
          ℕ)) * (2 : ℕ) ^ j) (gridCut ((2 : ℕ) ^ j) i) (gridHeight μ t (k ^ (19 : ℕ)) ((2 : ℕ) ^
          j) i h)) ω) (M₀ : ℝ) (σ : ℝ) (Bstar : ℝ) (kC : ℕ)
      (_hC : ∀ (k : ℕ), kC ≤ k → ∀ (t : ℝ), |t| ≤ (5 / 4 : ℝ) → ∀ (i₀ i₁ : ℤ), i₀ < i₁ → (↑((i₁ -
          i₀) * (↑(k ^ (19 : ℕ)) : ℤ)) : ℝ) ≤ (3 : ℝ) * (↑(k ^ (20 : ℕ)) : ℝ) ^ (1.01 : ℝ) → ∀ (f
          g : Fin (2 : ℕ) → ℤ → EReal) (j j' : ℕ), (↑(k ^ (20 : ℕ)) : ℝ) ^ ((1 : ℝ) - lam₂) ≤
          (↑((2 : ℕ) ^ j' * k ^ (19 : ℕ)) : ℝ) → (↑((2 : ℕ) ^ j * k ^ (19 : ℕ)) : ℝ) ≤ (↑(k ^ (20
          : ℕ)) : ℝ) ^ ((1 : ℝ) - lam₁) → Bstar * (2 : ℝ) ^ j' ≤ (2 : ℝ) ^ j → ∀ (i h : ℤ) (ω :
          Config (1 : ℕ)), (2 : ℝ) * (↑(k ^ (20 : ℕ)) : ℝ) ^ ((1 : ℝ) - lam₁ + υ) ≤ (↑((i - i₀) *
          (↑(k ^ (19 : ℕ)) : ℤ)) : ℝ) → (2 : ℝ) * (↑(k ^ (20 : ℕ)) : ℝ) ^ ((1 : ℝ) - lam₁ + υ) ≤
          (↑((i₁ - i) * (↑(k ^ (19 : ℕ)) : ℤ)) : ℝ) → (∀ (J : Fin (2 : ℕ)), layeredValue μ t (k ^
          (19 : ℕ)) i₀ i₁ (f J) (g J) ω ≠ ⊤ ∧ layeredValue μ t (k ^ (19 : ℕ)) i₀ i₁ (f J) (g J) ω
          ≠ ⊥) → IsEncounter μ t (k ^ (19 : ℕ)) i₀ i₁ f g (Real.log (↑(k ^ (20 : ℕ)) : ℝ) ^ A₀)
          ((2 : ℝ) * (↑(k ^ (20 : ℕ)) : ℝ) ^ ((1 : ℝ) - lam₁ + υ)) i h ω → IsRegularRadius F μ t
          (k ^ (19 : ℕ)) i₀ i₁ f g (Real.log (↑(k ^ (20 : ℕ)) : ℝ) ^ A₀) ((2 : ℝ) * (↑(k ^ (20 :
          ℕ)) : ℝ) ^ ((1 : ℝ) - lam₁ + υ)) T₀ D₀ α Creg D CD ((2 : ℕ) ^ j) i h ω → IsRegularRadius
          F μ t (k ^ (19 : ℕ)) i₀ i₁ f g (Real.log (↑(k ^ (20 : ℕ)) : ℝ) ^ A₀) ((2 : ℝ) * (↑(k ^
          (20 : ℕ)) : ℝ) ^ ((1 : ℝ) - lam₁ + υ)) T₀ D₀ α Creg D CD ((2 : ℕ) ^ j') i h ω →
          ¬RadiusPasses μ t (k ^ (19 : ℕ)) i₀ i₁ f g σ D₀ τ T₀ ((2 : ℕ) ^ j) (cutSite (k ^ (19 :
          ℕ)) i h) ω → resampleCylinderEdges μ t (k ^ (19 : ℕ)) ((2 : ℕ) ^ j') (T₀ + (2 : ℕ)) D
          (gridCut ((2 : ℕ) ^ j') i) (gridHeight μ t (k ^ (19 : ℕ)) ((2 : ℕ) ^ j') i h) ⊆
          resampleCylinderEdges μ t (k ^ (19 : ℕ)) ((2 : ℕ) ^ j) (T₀ + (2 : ℕ)) D (gridCut ((2 :
          ℕ) ^ j) i) (gridHeight μ t (k ^ (19 : ℕ)) ((2 : ℕ) ^ j) i h) ∧ (1 / 2 : ℝ≥0∞) ≤
          condOutside (fun (_x : Edge (1 : ℕ)) ↦ F) (resampleCylinderEdges μ t (k ^ (19 : ℕ)) ((2 :
          ℕ) ^ j') (T₀ + (2 : ℕ)) D (gridCut ((2 : ℕ) ^ j') i) (gridHeight μ t (k ^ (19 : ℕ)) ((2
          : ℕ) ^ j') i h)) (approachEvent μ t (k ^ (19 : ℕ)) i₀ i₁ f g ((T₀ + (2 : ℕ)) * (2 : ℕ) ^
          j') C₀ (gridCut ((2 : ℕ) ^ j') i) (gridHeight μ t (k ^ (19 : ℕ)) ((2 : ℕ) ^ j') i h) ∩ G
          k t ((T₀ + (2 : ℕ)) * (2 : ℕ) ^ j') (gridCut ((2 : ℕ) ^ j') i) (gridHeight μ t (k ^ (19
          : ℕ)) ((2 : ℕ) ^ j') i h) ∩ crossingFailSet μ t (k ^ (19 : ℕ)) i₀ i₁ f g ((2 : ℕ) ^ j)
          (T₀ + (2 : ℕ)) T₀ D σ M₀ τ (gridCut ((2 : ℕ) ^ j) i) (gridHeight μ t (k ^ (19 : ℕ)) ((2
          : ℕ) ^ j) i h)) ω) (aux1 : ℕ) (_hb : Bstar < (2 : ℝ) ^ aux1),
    let b : ℕ := aux1 + (1 : ℕ)
    ∀ (_hbStar : Bstar ≤ (2 : ℝ) ^ b) (k : ℕ) (t : ℝ) (_ht : |t| ≤ (5 / 4 : ℝ)) (i₀ : ℤ) (i₁ : ℤ)
      (_hi₀₁ : i₀ < i₁)
      (_hspan : (↑((i₁ - i₀) * (↑(k ^ (19 : ℕ)) : ℤ)) : ℝ) ≤ (3 : ℝ) * (↑(k ^ (20 : ℕ)) : ℝ) ^
          (1.01 : ℝ)) (f : Fin (2 : ℕ) → ℤ → EReal) (g : Fin (2 : ℕ) → ℤ → EReal) (_hkN : kN ≤ k)
      (_hkC : kC ≤ k),
    let n : ℕ := k ^ (20 : ℕ)
    let L : ℕ := k ^ (19 : ℕ)
    let R : Finset ℕ := radiiExps n L lam₁ lam₂
    let Pstar : ℝ := Real.log (↑n : ℝ) ^ A₀
    let Rstar : ℝ := (2 : ℝ) * (↑n : ℝ) ^ ((1 : ℝ) - lam₁ + υ)
    let ν : Edge (1 : ℕ) → Measure ℝ≥0 := fun (_x : Edge (1 : ℕ)) ↦ F
    let vfinite : Config (1 : ℕ) → Prop := fun (ω : Config (1 : ℕ)) ↦ ∀ (J : Fin (2 : ℕ)),
        layeredValue μ t L i₀ i₁ (f J) (g J) ω ≠ ⊤ ∧ layeredValue μ t L i₀ i₁ (f J) (g J) ω ≠ ⊥
    let window : Finset (ℤ × ℤ) := Finset.Icc i₀ i₁ ×ˢ Finset.Icc (-(↑n : ℤ) ^ (3 : ℕ)) ((↑n : ℤ)
        ^ (3 : ℕ))
    let height : ℤ × ℤ → ℤ := fun (ij : ℤ × ℤ) ↦ ij.2 * (↑⌊scaleW μ (↑L : ℝ) t⌋₊ : ℤ)
    let fine : Finset (ℤ × ℤ) := {ij ∈ window | Rstar ≤ (↑((ij.1 - i₀) * (↑L : ℤ)) : ℝ) ∧ Rstar ≤
        (↑((i₁ - ij.1) * (↑L : ℤ)) : ℝ) ∧ |height ij| ≤ (↑n : ℤ) ^ (3 : ℕ)}
    let center : ℕ → ℤ × ℤ → ℤ × ℤ := fun (j : ℕ) (ij : ℤ × ℤ) ↦ (gridCut ((2 : ℕ) ^ j) ij.1,
        gridHeight μ t L ((2 : ℕ) ^ j) ij.1 (height ij))
    let Z : ℕ → Finset (ℤ × ℤ) := fun (j : ℕ) ↦ Finset.image (center j) fine
    let A : ℕ × ℤ × ℤ → Set (Config (1 : ℕ)) := fun (z : ℕ × ℤ × ℤ) ↦ approachEvent μ t L i₀ i₁ f
        g (T * (2 : ℕ) ^ z.1) C₀ z.2.1 z.2.2 ∩ G k t (T * (2 : ℕ) ^ z.1) z.2.1 z.2.2
    let B : ℕ × ℤ × ℤ → Set (Config (1 : ℕ)) := fun (z : ℕ × ℤ × ℤ) ↦ crossingFailSet μ t L i₀ i₁
        f g ((2 : ℕ) ^ z.1) T T₀ D σ M₀ τ z.2.1 z.2.2
    let S : ℕ × ℤ × ℤ → Set (Edge (1 : ℕ)) := fun (z : ℕ × ℤ × ℤ) ↦ resampleCylinderEdges μ t L
        ((2 : ℕ) ^ z.1) T D z.2.1 z.2.2
    let d₀ : ℕ × ℤ × ℤ → Set (Edge (1 : ℕ) → ℝ≥0) := fun (z : ℕ × ℤ × ℤ) ↦ {ω : Edge (1 : ℕ) → ℝ≥0
        | (1 / 2 : ℝ≥0∞) ≤ condOutside ν (S z) (A z) ω}
    let d : ℕ × ℤ × ℤ → ℕ × ℤ × ℤ → Set (Edge (1 : ℕ) → ℝ≥0) := fun (z w : ℕ × ℤ × ℤ) ↦ {ω : Edge
        (1 : ℕ) → ℝ≥0 | (1 / 2 : ℝ≥0∞) ≤ condOutside ν (S w) (A w ∩ B z) ω}
    ∀
      (_hradius : ∀ j ∈ R, (↑n : ℝ) ^ ((1 : ℝ) - lam₂) ≤ (↑((2 : ℕ) ^ j * L) : ℝ) ∧ (↑((2 : ℕ) ^ j
          * L) : ℝ) ≤ (↑n : ℝ) ^ ((1 : ℝ) - lam₁)),
    let regular : ℤ × ℤ → Config (1 : ℕ) → ℕ → Prop := fun (ij : ℤ × ℤ) (ω : Config (1 : ℕ)) (j :
        ℕ) ↦ IsRegularRadius F μ t L i₀ i₁ f g Pstar Rstar T₀ D₀ α Creg D CD ((2 : ℕ) ^ j) ij.1
        (height ij) ω
    let Fail : ℤ × ℤ → Config (1 : ℕ) → ℕ → Prop := fun (ij : ℤ × ℤ) (ω : Config (1 : ℕ)) (j : ℕ)
        ↦ ¬RadiusPasses μ t L i₀ i₁ f g σ D₀ τ T₀ ((2 : ℕ) ^ j) (cutSite L ij.1 (height ij)) ω
    let enc : Config (1 : ℕ) → Finset (ℤ × ℤ) := encounterSet μ t n L i₀ i₁ f g Pstar Rstar
    let bad : Config (1 : ℕ) → ℤ × ℤ → Prop := fun (ω : Config (1 : ℕ)) (ij : ℤ × ℤ) ↦ δ *
        (↑R.card : ℝ) < (↑(Finset.filter (Fail ij ω) R).card : ℝ)
    let BadR : Set (Config (1 : ℕ)) := {ω : Config (1 : ℕ) | ∃ ij ∈ fine, δ / (4 : ℝ) * (↑R.card :
        ℝ) < (↑{j ∈ R | ¬regular ij ω j}.card : ℝ)}
    let BadG : Set (Config (1 : ℕ)) := {ω : Config (1 : ℕ) | ω ∉ BadR ∧ vfinite ω ∧ ∃ ij ∈ enc ω,
        bad ω ij}
    let spaced : Finset ℕ → Prop := fun (V : Finset ℕ) ↦ ∀ j ∈ V, ∀ j' ∈ V, j % b = j' % b
    let Elist : Finset ℕ → Set (Edge (1 : ℕ) → ℝ≥0) := fun (V : Finset ℕ) ↦ if spaced V then
        manyListEvent S d₀ d Z V else univ
    ∀ (ω : Config (1 : ℕ)) (_hω : ω ∈ BadG),
    ∃ U ⊆ R, (3 : ℝ) * δ / (4 : ℝ) * (↑R.card : ℝ) < (↑U.card : ℝ) ∧ ∀ V ⊆ U, ω ∈ Elist V := by
  intro T α Creg D CD C₀r C₀p C₀ G₀ admissible G kN hN M₀ σ Bstar kC hC _ hb b hbStar k t ht i₀ i₁
    hi₀₁ hspan f g hkN hkC n L R Pstar Rstar ν vfinite window height fine center Z A B S d₀ d
      hradius regular Fail enc bad BadR BadG spaced Elist ω hω
  obtain ⟨hnot, hval, ij, hij, hfails⟩ := hω
  obtain ⟨hwin, hl, hr, hh, hEnc⟩ := Finset.mem_filter.mp hij
  have hij' : ij ∈ fine := Finset.mem_filter.mpr ⟨hwin, hl, hr, hh⟩
  refine many_dense_chain_cover (R := R) (b := b) (δ := δ) (regular ij ω) (Fail ij ω)
    S d₀ d Z (fun j => center j ij) (le_of_not_gt fun h => hnot ⟨ij, hij', h⟩)
    (by
      dsimp only [bad] at hfails
      have hf := @Finset.filter_congr_decidable ℕ R (Fail ij ω)
        (fun j => inferInstanceAs (Decidable (¬ RadiusPasses μ t L i₀ i₁ f g σ D₀ τ T₀
          (2 ^ j) (cutSite L ij.1 (height ij)) ω))) (fun j => Classical.propDecidable _)
      exact hf ▸ hfails)
    (fun _ _ => Finset.mem_image_of_mem _ hij') ?_ ?_
  · intro j hj hreg
    exact hN k hkN t ht i₀ i₁ hi₀₁ hspan f g j (hradius j hj).1
      (hradius j hj).2 ij.1 (height ij) ω hl hr hval hEnc hreg
  · intro i j hi hj hij hmod hregJ hregI hfailJ
    have hpow := many_step_gap hbStar hij hmod
    exact hC k hkC t ht i₀ i₁ hi₀₁ hspan f g j i (hradius i hi).1 (hradius j hj).2 hpow
      ij.1 (height ij) ω hl hr hval hEnc hregJ hregI hfailJ

open Classical in
private theorem encounter_many_fail_le_of_useful_of_inputs_core_part3 (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (P : Measure (Config (1 : ℕ))) (_hP : IsIIDWeights P F)
    (μ : PtNorm (1 : ℕ)) (lam₁ lam₂ υ : ℝ) (T₀ : ℕ) (_hT₀ : (4 : ℕ) ≤ T₀) (τ δ : ℝ) :
    let T : ℕ := T₀ + (2 : ℕ)
    ∀ (_hT : (1 : ℕ) ≤ T) (D : ℝ) (_hD : (10 : ℝ) * ((↑T₀ : ℝ) + (2 : ℝ)) < D) (_kR : ℕ) (C₀r : ℝ)
      (C₀p : ℝ),
    let C₀ : ℝ := max C₀r C₀p
    ∀ (C₂ : ℝ) (kM : ℕ) (ρM : ℕ) (G₀ : ℕ → ℝ → ℕ → ℤ → ℤ → Set (Config (1 : ℕ)))
      (_hG₀ : ∀ (k : ℕ) (t : ℝ) (ρ : ℕ) (κ y : ℤ), MeasurableSet (G₀ k t ρ κ y) ∧
          IsDeterminedOutside (approachBoxEdges μ t (k ^ (19 : ℕ)) ρ κ y)ᶜ (G₀ k t ρ κ y))
      (_hMoment : ∀ (k : ℕ), kM ≤ k → ∀ (t : ℝ), |t| ≤ (5 / 4 : ℝ) → ∀ (ρ : ℕ), ρM ≤ ρ → (↑(ρ * k ^
          (19 : ℕ)) : ℝ) ≤ (4 : ℝ) * (↑(k ^ (20 : ℕ)) : ℝ) ^ (1.01 : ℝ) → (∀ (κ y : ℤ),
          ENNReal.ofReal ((1 : ℝ) - (1 / 10 : ℝ)) ≤ (P : Set (Config (1 : ℕ)) → ℝ≥0∞) (G₀ k t ρ κ
          y)) ∧ ∀ (i₀ i₁ : ℤ) (Z : Finset (ℤ × ℤ)), (∀ z ∈ Z, i₀ + (20 : ℤ) * (↑ρ : ℤ) ≤ z.1 ∧ z.1
          + (20 : ℤ) * (↑ρ : ℤ) ≤ i₁) → (∀ (a c : ℝ), {z ∈ Z | a ≤ (↑(z.1 * (↑(k ^ (19 : ℕ)) : ℤ))
          : ℝ) ∧ (↑(z.1 * (↑(k ^ (19 : ℕ)) : ℤ)) : ℝ) < a + (↑(ρ * k ^ (19 : ℕ)) : ℝ) ∧ c ≤
          lineOffset t (0 : ℝ) (cutSite (k ^ (19 : ℕ)) z.1 z.2) ∧ lineOffset t (0 : ℝ) (cutSite (k
          ^ (19 : ℕ)) z.1 z.2) < c + scaleW μ (↑(ρ * k ^ (19 : ℕ)) : ℝ) t}.card ≤ (T + (1 : ℕ)) *
          ((2 : ℕ) * T + (1 : ℕ))) → ∀ (x : Config (1 : ℕ)) (f g : Fin (2 : ℕ) → ℤ → EReal), (∀ (J
          : Fin (2 : ℕ)), ∀ᵐ (ξ : Edge (1 : ℕ) → ℝ≥0) ∂Measure.infinitePi fun (_x : Edge (1 : ℕ)) ↦
          F, layeredValue μ t (k ^ (19 : ℕ)) i₀ i₁ (f J) (g J) (refill (⋃ z ∈ Z, approachBoxEdges
          μ t (k ^ (19 : ℕ)) ρ z.1 z.2) x ξ) ≠ ⊤ ∧ layeredValue μ t (k ^ (19 : ℕ)) i₀ i₁ (f J) (g
          J) (refill (⋃ z ∈ Z, approachBoxEdges μ t (k ^ (19 : ℕ)) ρ z.1 z.2) x ξ) ≠ ⊥) → (∫⁻ (ξ :
          Edge (1 : ℕ) → ℝ≥0), (∑ z ∈ Z, (approachEvent μ t (k ^ (19 : ℕ)) i₀ i₁ f g ρ C₀ z.1 z.2
          ∩ G₀ k t ρ z.1 z.2).indicator (fun (_x : Config (1 : ℕ)) ↦ (1 : ℝ≥0∞)) (refill (⋃ z ∈ Z,
          approachBoxEdges μ t (k ^ (19 : ℕ)) ρ z.1 z.2) x ξ)) ^ (2 : ℕ) ∂Measure.infinitePi fun
          (_x : Edge (1 : ℕ)) ↦ F) ≤ ENNReal.ofReal C₂),
    let admissible : ℕ → ℕ → Prop := fun (k ρ : ℕ) ↦ (↑(ρ * k ^ (19 : ℕ)) : ℝ) ≤ (4 : ℝ) * (↑(k ^
        (20 : ℕ)) : ℝ) ^ (1.01 : ℝ)
    let G : ℕ → ℝ → ℕ → ℤ → ℤ → Set (Config (1 : ℕ)) := fun (k : ℕ) (t : ℝ) (ρ : ℕ) (κ y : ℤ) ↦ if
        admissible k ρ then G₀ k t ρ κ y else univ
    ∀
      (_hG : ∀ (k : ℕ) (t : ℝ) (ρ : ℕ) (κ y : ℤ), MeasurableSet (if admissible k ρ then G₀ k t ρ κ
          y else univ) ∧ IsDeterminedOutside (approachBoxEdges μ t (k ^ (19 : ℕ)) ρ κ y)ᶜ (if
          admissible k ρ then G₀ k t ρ κ y else univ)) (_kN : ℕ) (M₀ : ℝ) (ξ : ℝ)
      (_hstepConstant : (1 / 2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal C₂ ^ (1 / 2 : ℝ) * ENNReal.ofReal ξ ^ (1
          / 2 : ℝ) = ENNReal.ofReal (Real.exp (-((4 : ℝ) * Real.log (4 : ℝ) / δ)))) (σ : ℝ)
      (kB : ℕ)
      (_hB : ∀ (k : ℕ), kB ≤ k → ∀ (t : ℝ), |t| ≤ (5 / 4 : ℝ) → ∀ (i₀ i₁ : ℤ), i₀ < i₁ → (↑((i₁ -
          i₀) * (↑(k ^ (19 : ℕ)) : ℤ)) : ℝ) ≤ (3 : ℝ) * (↑(k ^ (20 : ℕ)) : ℝ) ^ (1.01 : ℝ) → ∀ (f
          g : Fin (2 : ℕ) → ℤ → EReal) (j : ℕ), (↑(k ^ (20 : ℕ)) : ℝ) ^ ((1 : ℝ) - lam₂) ≤ (↑((2 :
          ℕ) ^ j * k ^ (19 : ℕ)) : ℝ) → (↑((2 : ℕ) ^ j * k ^ (19 : ℕ)) : ℝ) ≤ (↑(k ^ (20 : ℕ)) :
          ℝ) ^ ((1 : ℝ) - lam₁) → ∀ (κ y : ℤ) (ω : Config (1 : ℕ)), i₀ + (3 : ℤ) * ((↑T₀ : ℤ) + (2
          : ℤ)) * (2 : ℤ) ^ j ≤ κ → κ + (3 : ℤ) * ((↑T₀ : ℤ) + (2 : ℤ)) * (2 : ℤ) ^ j ≤ i₁ → (∀ (J
          : Fin (2 : ℕ)), ∀ᵐ (ξ' : Edge (1 : ℕ) → ℝ≥0) ∂Measure.infinitePi fun (_x : Edge (1 : ℕ))
          ↦ F, layeredValue μ t (k ^ (19 : ℕ)) i₀ i₁ (f J) (g J) (refill (resampleCylinderEdges μ
          t (k ^ (19 : ℕ)) ((2 : ℕ) ^ j) (T₀ + (2 : ℕ)) D κ y) ω ξ') ≠ ⊤ ∧ layeredValue μ t (k ^
          (19 : ℕ)) i₀ i₁ (f J) (g J) (refill (resampleCylinderEdges μ t (k ^ (19 : ℕ)) ((2 : ℕ) ^
          j) (T₀ + (2 : ℕ)) D κ y) ω ξ') ≠ ⊥) → condOutside (fun (_x : Edge (1 : ℕ)) ↦ F)
          (resampleCylinderEdges μ t (k ^ (19 : ℕ)) ((2 : ℕ) ^ j) (T₀ + (2 : ℕ)) D κ y)
          (crossingFailSet μ t (k ^ (19 : ℕ)) i₀ i₁ f g ((2 : ℕ) ^ j) (T₀ + (2 : ℕ)) T₀ D σ M₀ τ κ
          y) ω ≤ ENNReal.ofReal ξ) (_kC : ℕ) (_kA : ℕ) (_kE : ℕ) (_kQ : ℕ) (kS : ℕ)
      (_hkS : kS ≥ (1 : ℕ))
      (_hSc : ∀ k ≥ kS, ∀ (t : ℝ), |t| ≤ (5 / 4 : ℝ) → ∀ (ρ : ℕ), (↑(k ^ (20 : ℕ)) : ℝ) ^ ((1 : ℝ)
          - lam₂) ≤ (↑(ρ * k ^ (19 : ℕ)) : ℝ) → (↑(ρ * k ^ (19 : ℕ)) : ℝ) ≤ (↑(k ^ (20 : ℕ)) : ℝ)
          ^ ((1 : ℝ) - lam₁) →
          have L := k ^ (19 : ℕ);
          have n := (↑(k ^ (20 : ℕ)) : ℝ);
          have T := T₀ + (2 : ℕ);
          ρM ≤ T * ρ ∧ (1 : ℝ) ≤ scaleW μ (↑(ρ * L) : ℝ) t ∧ scaleW μ (↑(T * ρ * L) : ℝ) t ≤ (↑T :
          ℝ) * scaleW μ (↑(ρ * L) : ℝ) t ∧ (↑(T * ρ * L) : ℝ) ≤ (4 : ℝ) * n ^ (1.01 : ℝ) ∧ (21 :
          ℝ) * (↑T : ℝ) * (↑ρ : ℝ) * (↑L : ℝ) ≤ (2 : ℝ) * n ^ ((1 : ℝ) - lam₁ + υ)) (k : ℕ)
      (t : ℝ) (_ht : |t| ≤ (5 / 4 : ℝ)) (i₀ : ℤ) (i₁ : ℤ) (_hi₀₁ : i₀ < i₁)
      (_hspan : (↑((i₁ - i₀) * (↑(k ^ (19 : ℕ)) : ℤ)) : ℝ) ≤ (3 : ℝ) * (↑(k ^ (20 : ℕ)) : ℝ) ^
          (1.01 : ℝ)) (f : Fin (2 : ℕ) → ℤ → EReal) (g : Fin (2 : ℕ) → ℤ → EReal)
      (_hfin : ∀ (J : Fin (2 : ℕ)), ∀ᵐ (ω : Config (1 : ℕ)) ∂P, layeredValue μ t (k ^ (19 : ℕ)) i₀
          i₁ (f J) (g J) ω ≠ ⊤ ∧ layeredValue μ t (k ^ (19 : ℕ)) i₀ i₁ (f J) (g J) ω ≠ ⊥)
      (_hkM : kM ≤ k) (_hkB : kB ≤ k) (_hkS' : kS ≤ k),
    let n : ℕ := k ^ (20 : ℕ)
    let L : ℕ := k ^ (19 : ℕ)
    let R : Finset ℕ := radiiExps n L lam₁ lam₂
    let Rstar : ℝ := (2 : ℝ) * (↑n : ℝ) ^ ((1 : ℝ) - lam₁ + υ)
    let ν : Edge (1 : ℕ) → Measure ℝ≥0 := fun (_x : Edge (1 : ℕ)) ↦ F
    let M : Measure (Edge (1 : ℕ) → ℝ≥0) := Measure.infinitePi ν
    ∀ (_hPM : P = M),
    let vfinite : Config (1 : ℕ) → Prop := fun (ω : Config (1 : ℕ)) ↦ ∀ (J : Fin (2 : ℕ)),
        layeredValue μ t L i₀ i₁ (f J) (g J) ω ≠ ⊤ ∧ layeredValue μ t L i₀ i₁ (f J) (g J) ω ≠ ⊥
    ∀ (_hf' : ∀ᵐ (ω : Config (1 : ℕ)) ∂M, vfinite ω),
    let window : Finset (ℤ × ℤ) := Finset.Icc i₀ i₁ ×ˢ Finset.Icc (-(↑n : ℤ) ^ (3 : ℕ)) ((↑n : ℤ)
        ^ (3 : ℕ))
    let height : ℤ × ℤ → ℤ := fun (ij : ℤ × ℤ) ↦ ij.2 * (↑⌊scaleW μ (↑L : ℝ) t⌋₊ : ℤ)
    let fine : Finset (ℤ × ℤ) := {ij ∈ window | Rstar ≤ (↑((ij.1 - i₀) * (↑L : ℤ)) : ℝ) ∧ Rstar ≤
        (↑((i₁ - ij.1) * (↑L : ℤ)) : ℝ) ∧ |height ij| ≤ (↑n : ℤ) ^ (3 : ℕ)}
    let center : ℕ → ℤ × ℤ → ℤ × ℤ := fun (j : ℕ) (ij : ℤ × ℤ) ↦ (gridCut ((2 : ℕ) ^ j) ij.1,
        gridHeight μ t L ((2 : ℕ) ^ j) ij.1 (height ij))
    let Z : ℕ → Finset (ℤ × ℤ) := fun (j : ℕ) ↦ Finset.image (center j) fine
    let A : ℕ × ℤ × ℤ → Set (Config (1 : ℕ)) := fun (z : ℕ × ℤ × ℤ) ↦ approachEvent μ t L i₀ i₁ f
        g (T * (2 : ℕ) ^ z.1) C₀ z.2.1 z.2.2 ∩ G k t (T * (2 : ℕ) ^ z.1) z.2.1 z.2.2
    let B : ℕ × ℤ × ℤ → Set (Config (1 : ℕ)) := fun (z : ℕ × ℤ × ℤ) ↦ crossingFailSet μ t L i₀ i₁
        f g ((2 : ℕ) ^ z.1) T T₀ D σ M₀ τ z.2.1 z.2.2
    let S : ℕ × ℤ × ℤ → Set (Edge (1 : ℕ)) := fun (z : ℕ × ℤ × ℤ) ↦ resampleCylinderEdges μ t L
        ((2 : ℕ) ^ z.1) T D z.2.1 z.2.2
    let box : ℕ × ℤ × ℤ → Set (Edge (1 : ℕ)) := fun (z : ℕ × ℤ × ℤ) ↦ approachBoxEdges μ t L (T *
        (2 : ℕ) ^ z.1) z.2.1 z.2.2
    let d : ℕ × ℤ × ℤ → ℕ × ℤ × ℤ → Set (Edge (1 : ℕ) → ℝ≥0) := fun (z w : ℕ × ℤ × ℤ) ↦ {ω : Edge
        (1 : ℕ) → ℝ≥0 | (1 / 2 : ℝ≥0∞) ≤ condOutside ν (S w) (A w ∩ B z) ω}
    ∀ (_hmA : ∀ (z : ℕ × ℤ × ℤ), MeasurableSet (A z))
      (_hmB : ∀ (z : ℕ × ℤ × ℤ), MeasurableSet (B z)) (_hL : (0 : ℕ) < L)
      (_hradius : ∀ j ∈ R, (↑n : ℝ) ^ ((1 : ℝ) - lam₂) ≤ (↑((2 : ℕ) ^ j * L) : ℝ) ∧ (↑((2 : ℕ) ^ j
          * L) : ℝ) ≤ (↑n : ℝ) ^ ((1 : ℝ) - lam₁))
      (_hsize : ∀ j ∈ R,
          have L := k ^ (19 : ℕ);
          have n := (↑(k ^ (20 : ℕ)) : ℝ);
          have T := T₀ + (2 : ℕ);
          ρM ≤ T * (2 : ℕ) ^ j ∧ (1 : ℝ) ≤ scaleW μ (↑((2 : ℕ) ^ j * L) : ℝ) t ∧ scaleW μ (↑(T *
          (2 : ℕ) ^ j * L) : ℝ) t ≤ (↑T : ℝ) * scaleW μ (↑((2 : ℕ) ^ j * L) : ℝ) t ∧ (↑(T * (2 :
          ℕ) ^ j * L) : ℝ) ≤ (4 : ℝ) * n ^ (1.01 : ℝ) ∧ (21 : ℝ) * (↑T : ℝ) * (↑((2 : ℕ) ^ j) : ℝ)
          * (↑L : ℝ) ≤ (2 : ℝ) * n ^ ((1 : ℝ) - lam₁ + υ)) (_hρ : ∀ (j : ℕ), (1 : ℕ) ≤ (2 : ℕ) ^ j)
      (_hmargin : ∀ j ∈ R, ∀ z ∈ Z j, i₀ + (20 : ℤ) * (↑T : ℤ) * (2 : ℤ) ^ j ≤ z.1 ∧ z.1 + (20 : ℤ)
          * (↑T : ℤ) * (2 : ℤ) ^ j ≤ i₁) (_hbox : ∀ j ∈ R, ∀ (z : ℤ × ℤ), box (j, z) ⊆ S (j, z))
      (_hpacking : ∀ j ∈ R, ∀ Y ⊆ Z j, ∀ (a c : ℝ), {z ∈ Y | a ≤ (↑(z.1 * (↑L : ℤ)) : ℝ) ∧ (↑(z.1 *
          (↑L : ℤ)) : ℝ) < a + (↑((T₀ + (2 : ℕ)) * (2 : ℕ) ^ j * L) : ℝ) ∧ c ≤ lineOffset t (0 :
          ℝ) (cutSite L z.1 z.2) ∧ lineOffset t (0 : ℝ) (cutSite L z.1 z.2) < c + scaleW μ (↑((T₀
          + (2 : ℕ)) * (2 : ℕ) ^ j * L) : ℝ) t}.card ≤ (T₀ + (2 : ℕ) + (1 : ℕ)) * ((2 : ℕ) * (T₀ +
          (2 : ℕ)) + (1 : ℕ)))
      (_hmoment : ∀ j ∈ R, ∀ Y ⊆ Z j, ∀ᵐ (x : Edge (1 : ℕ) → ℝ≥0) ∂M, condOutsideLIntegral ν (⋃ z ∈
          Y, box (j, z)) (fun (ω : Edge (1 : ℕ) → ℝ≥0) ↦ (∑ z ∈ Y, (A (j, z)).indicator (fun (_x :
          Config (1 : ℕ)) ↦ (1 : ℝ≥0∞)) ω) ^ (2 : ℕ)) x ≤ ENNReal.ofReal C₂)
      (_hproj : ∀ j ∈ R, ∀ Y ⊆ Z j, ∀ (S' : Set (Edge (1 : ℕ))), (∀ w ∈ Y, S (j, w) ⊆ S') → ∀ (B'
          : Set (Config (1 : ℕ))), MeasurableSet B' → ∀ᵐ (x : Edge (1 : ℕ) → ℝ≥0)
          ∂Measure.infinitePi ν, ∑ w ∈ Y, condOutside ν S' {ω : Edge (1 : ℕ) → ℝ≥0 | (1 / 2 :
          ℝ≥0∞) ≤ condOutside ν (S (j, w)) (A (j, w) ∩ B') ω} x ≤ (1 / 2 : ℝ≥0∞)⁻¹ *
          ENNReal.ofReal C₂ ^ (1 / 2 : ℝ) * condOutside ν S' B' x ^ (1 / 2 : ℝ)) (j' : ℕ) (j : ℕ)
      (_hj' : j' ∈ R) (_hj : j ∈ R) (z : ℤ × ℤ) (_hz : z ∈ Z j),
    let _Y : Finset (ℤ × ℤ) := {w ∈ Z j' | S (j', w) ⊆ S (j, z)}
    ∀ᵐ (ω : Edge (1 : ℕ) → ℝ≥0) ∂M, ∑ w ∈ Z j' with S (j', w) ⊆ S (j, z), condOutside ν (S (j, z))
        (d (j, z) (j', w)) ω ≤ ENNReal.ofReal (Real.exp (-((4 : ℝ) * Real.log (4 : ℝ) / δ))) := by
  intro T hT D hD kR C₀r C₀p C₀ C₂ kM ρM G₀ hG₀ hMoment admissible G hG kN M₀ ξ hstepConstant σ kB
    hB kC kA kE kQ kS hkS hSc k t ht i₀ i₁ hi₀₁ hspan f g hfin hkM hkB hkS' n L R Rstar ν M hPM
      vfinite hf' window height fine center Z A B S box d hmA hmB hL hradius hsize hρ hmargin hbox
        hpacking hmoment hproj j' j hj' hj z hz Y
  have hp := hproj j' hj' Y (Finset.filter_subset _ _) (S (j, z))
    (fun w hw => (Finset.mem_filter.mp hw).2) (B (j, z)) (hmB _)
  have hfin' := ae_ae_refill ν (S (j, z)) hf'
  obtain ⟨hl, hr⟩ := many_step_margin (hmargin j hj z hz)
  filter_upwards [hp, hfin'] with x hx hfx
  have hh := hB k hkB t ht i₀ i₁ hi₀₁ hspan f g j (hradius j hj).1 (hradius j hj).2 z.1 z.2
    x hl hr (fun J => hfx.mono fun ω hω => hω J)
  refine hx.trans ?_
  rw [← hstepConstant]
  exact mul_le_mul_right (ENNReal.rpow_le_rpow hh (by norm_num : (0 : ℝ) ≤ 1 / 2)) _

open Classical in
/-- The proof of `encounter_many_fail_le_of_useful_of_inputs`, stated with names for its long
hypotheses. -/
private theorem encounter_many_fail_le_of_useful_of_inputs_core
    (h_regular_radii_of_useful : RegularRadiiOfUsefulInput)
    (h_condOutside_approach_ge_half_of_regularRadius :
      CondOutsideApproachGeHalfOfRegularRadiusInput)
    (h_approach_moment_of_useful : ApproachMomentOfUsefulInput)
    (h_condOutside_crossingFail_le_of_useful : CondOutsideCrossingFailLeOfUsefulInput)
    (h_child_of_regularRadius : ChildOfRegularRadiusInput)
    (h_setLIntegral_encounterSet_card_le_of_useful : SetLIntegralEncounterSetCardLeOfUsefulInput)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F) (P : Measure (Config 1))
    [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (lam₁ lam₂ υ A₀ : ℝ) (hlam₁ : 0 < lam₁) (hlam₁₂ : lam₁
      < lam₂) (hlam₂ : lam₂ < 1 / 20) (hυ : 0 < υ) (hυ' : υ < lam₁ / 2) (hA₀ : 1 ≤ A₀) (T₀ : ℕ)
    (hT₀ : 4 ≤ T₀) (D₀ τ : ℝ) (hD₀ : 1 ≤ D₀) (hτ : 0 < τ) (hτ' : τ < 1 / 4) :
    ∀ δ : ℝ, 0 < δ → ∃ σ c₁ C : ℝ, 0 < σ ∧ 0 < c₁ ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ i₀ i₁ : ℤ, i₀ < i₁ →
      ((((i₁ - i₀) * (k ^ 19 : ℕ) : ℤ)) : ℝ) ≤ 3 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) →
      ∀ f g : Fin 2 → ℤ → EReal,
      (∀ J, ∀ᵐ ω ∂P, layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J) ω ≠ ⊤ ∧
        layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J) ω ≠ ⊥) →
      ∫⁻ ω, (((encounterSet μ t (k ^ 20) (k ^ 19) i₀ i₁ f g
          (Real.log ((k ^ 20 : ℕ) : ℝ) ^ A₀) (2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ)) ω).filter
          fun ij => δ * ((radiiExps (k ^ 20) (k ^ 19) lam₁ lam₂).card : ℝ) <
            (((radiiExps (k ^ 20) (k ^ 19) lam₁ lam₂).filter fun j : ℕ =>
              ¬ RadiusPasses μ t (k ^ 19) i₀ i₁ f g σ D₀ τ T₀ (2 ^ j)
                (cutSite (k ^ 19) ij.1 (ij.2 * ⌊scaleW μ (k ^ 19 : ℕ) t⌋₊)) ω).card : ℝ)).card :
        ℝ≥0∞) ∂P ≤
        ENNReal.ofReal (C * ((k ^ 20 : ℕ) : ℝ) ^ (-c₁)) := by
  intro δ hδ
  let T := T₀ + 2
  have hT : 1 ≤ T := by dsimp [T]; omega
  have hDstar : 1 ≤ (T + 1) * (2 * T + 1) := Nat.succ_le_of_lt (by positivity)
  obtain ⟨α, Creg, D, CD, hα, hCreg, hD, hDC, hDD₀, hCD, CR, hCR, kR, hR⟩ :=
    h_regular_radii_of_useful F hU P hP μ hμ lam₁ lam₂ υ A₀
      hlam₁ hlam₁₂ hlam₂ hυ hυ' hA₀ T₀ hT₀ D₀ hD₀ (δ / 4) (by positivity)
  obtain ⟨C₀r, hC₀r, hRenew⟩ :=
    h_condOutside_approach_ge_half_of_regularRadius F hU P hP μ hμ lam₁ lam₂ υ A₀
      hlam₁ hlam₁₂ hlam₂ hυ hυ' hA₀ T₀ hT₀ D₀ α Creg D CD hD₀ hα hCreg hD hDC hCD
  obtain ⟨C₀p, hC₀p, hChild⟩ :=
    h_child_of_regularRadius F hU P hP μ hμ lam₁ lam₂ υ A₀
      hlam₁ hlam₁₂ hlam₂ hυ hυ' hA₀ T₀ hT₀ D₀ τ α Creg D CD hD₀ hτ hτ'
      hα hCreg hD hDC hDD₀ hCD
  let C₀ := max C₀r C₀p
  obtain ⟨C₂, hC₂, kM, ρM, G₀, hG₀, hMoment⟩ := h_approach_moment_of_useful F hU P hP μ hμ
    C₀ (hC₀r.trans (le_max_left ..)) _ hDstar 2 (by norm_num) (1 / 10) (by norm_num)
  -- Extend the box tests by the sure event beyond the length range of the moment bound.
  let admissible (k ρ : ℕ) := ((ρ * k ^ 19 : ℕ) : ℝ) ≤ 4 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ)
  let G (k : ℕ) (t : ℝ) (ρ : ℕ) (κ y : ℤ) := if admissible k ρ then G₀ k t ρ κ y else univ
  have hG (k t ρ κ y) := many_extend_test (admissible k ρ) _ _ (hG₀ k t ρ κ y)
  have hGprob : ∃ k₁ ρ₁ : ℕ, ∀ k ≥ k₁, ∀ t : ℝ, |t| ≤ 5 / 4 →
      ∀ ρ ≥ ρ₁, ∀ κ y : ℤ, ENNReal.ofReal (9 / 10) ≤ P (G k t ρ κ y) := by
    refine ⟨kM, ρM, fun k hk t ht ρ hρ κ y => many_extend_test_probability P (admissible k ρ) _ ?_⟩
    intro h
    simpa only [show (9 / 10 : ℝ) = 1 - 1 / 10 by norm_num] using
      (hMoment k hk t ht ρ hρ h).1 κ y
  obtain ⟨kN, hN⟩ := hRenew C₀ (le_max_left ..) G hG hGprob
  obtain ⟨M₀, hM₀, hChild⟩ := hChild C₀ (le_max_right ..) G hG hGprob
  obtain ⟨ξ, hξ, hstepConstant⟩ := many_step_constant C₂ δ hC₂
  obtain ⟨σ, hσ, hσ₁, hCross⟩ :=
    h_condOutside_crossingFail_le_of_useful F hU P hP μ hμ lam₁ lam₂ hlam₁
      hlam₁₂ hlam₂ T₀ hT₀ τ D hτ hτ' hD M₀ hM₀ ξ hξ
  obtain ⟨kB, hB⟩ := hCross σ hσ le_rfl
  obtain ⟨Bstar, _, kC, hC⟩ := hChild σ hσ hσ₁
  obtain ⟨b, hb⟩ := pow_unbounded_of_one_lt Bstar (show (1 : ℝ) < 2 by norm_num)
  let b := b + 1
  have hbStar : Bstar ≤ (2 : ℝ) ^ b := hb.le.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))
  obtain ⟨a, ha, kA, hA⟩ := freq_radiiExps_card_ge lam₁ lam₂ hlam₁ hlam₁₂ hlam₂
  obtain ⟨e, he, he20, kE, hE⟩ := many_tail_decay δ a hδ ha (Nat.succ_pos _)
  let K := 2 * Real.sqrt C₂
  have hK : 0 < K := mul_pos (by norm_num) (Real.sqrt_pos.mpr hC₂)
  let CB := CR + b * K
  have hCB : 0 < CB := add_pos_of_pos_of_nonneg hCR (by positivity)
  obtain ⟨C, hCpos, kQ, hQ⟩ :=
    h_setLIntegral_encounterSet_card_le_of_useful F hU P hP μ hμ lam₁ υ A₀
      hlam₁ (hlam₁₂.trans hlam₂) hυ hυ' hA₀ e he CB hCB
  obtain ⟨c, hc, hg⟩ := scaleR_growth F hU P hP μ hμ (5 / 4) (by norm_num)
  obtain ⟨kS, hkS, hSc⟩ := many_eventually_grid_scales μ c A₀ lam₁ lam₂ υ hc hlam₁ hlam₂ hυ T₀ ρM hg
  refine ⟨σ, e / 4, C, hσ, by positivity, hCpos,
    max kR (max kM (max kN (max kB (max kC (max kA (max kE (max kQ kS))))))), ?_⟩
  intro k hk t ht i₀ i₁ hi₀₁ hspan f g hfin
  simp only [max_le_iff] at hk
  obtain ⟨hkR, hkM, hkN, hkB, hkC, hkA, hkE, hkQ, hkS'⟩ := hk
  let n := k ^ 20
  let L := k ^ 19
  let R := radiiExps n L lam₁ lam₂
  let Pstar := Real.log (n : ℝ) ^ A₀
  let Rstar := 2 * (n : ℝ) ^ (1 - lam₁ + υ)
  let ν := fun _ : Edge 1 => F
  let M := Measure.infinitePi ν
  have hPM : P = M := CurvatureVariance.Infra.FPP.IsIIDWeights.eq_infinitePi hP
  let vfinite (ω : Config 1) := ∀ J, layeredValue μ t L i₀ i₁ (f J) (g J) ω ≠ ⊤ ∧
      layeredValue μ t L i₀ i₁ (f J) (g J) ω ≠ ⊥
  have hf' : ∀ᵐ ω ∂M, vfinite ω := hPM ▸ ae_all_iff.mpr hfin
  let window := Finset.Icc i₀ i₁ ×ˢ Finset.Icc (-((n : ℤ) ^ 3)) ((n : ℤ) ^ 3)
  let height (ij : ℤ × ℤ) : ℤ := ij.2 * (⌊scaleW μ L t⌋₊ : ℕ)
  let fine := window.filter fun ij => Rstar ≤ (((ij.1 - i₀) * L : ℤ) : ℝ) ∧
    Rstar ≤ (((i₁ - ij.1) * L : ℤ) : ℝ) ∧ |height ij| ≤ (n : ℤ) ^ 3
  let center (j : ℕ) (ij : ℤ × ℤ) := (gridCut (2 ^ j) ij.1, gridHeight μ t L (2 ^ j) ij.1 (height
    ij))
  let Z (j : ℕ) := fine.image (center j)
  let W (j : ℕ) := scaleW μ ((2 ^ j * L : ℕ) : ℝ) t
  let A (z : ℕ × (ℤ × ℤ)) := approachEvent μ t L i₀ i₁ f g (T * 2 ^ z.1) C₀ z.2.1 z.2.2 ∩
    G k t (T * 2 ^ z.1) z.2.1 z.2.2
  let B (z : ℕ × (ℤ × ℤ)) := crossingFailSet μ t L i₀ i₁ f g (2 ^ z.1) T T₀ D σ M₀ τ z.2.1 z.2.2
  let S (z : ℕ × (ℤ × ℤ)) := resampleCylinderEdges μ t L (2 ^ z.1) T D z.2.1 z.2.2
  let box (z : ℕ × (ℤ × ℤ)) := approachBoxEdges μ t L (T * 2 ^ z.1) z.2.1 z.2.2
  let d₀ (z : ℕ × (ℤ × ℤ)) := {ω | (1 / 2 : ℝ≥0∞) ≤ condOutside ν (S z) (A z) ω}
  let d (z w : ℕ × (ℤ × ℤ)) := {ω | (1 / 2 : ℝ≥0∞) ≤ condOutside ν (S w) (A w ∩ B z) ω}
  have hmA (z) : MeasurableSet (A z) := (measurableSet_approachEvent ..).inter (hG ..).1
  have hmB (z) : MeasurableSet (B z) := measurableSet_crossingFailSet ..
  have hm₀ (z) : MeasurableSet (d₀ z) := measurableSet_le measurable_const (measurable_condOutside
    ν _ (hmA z))
  have hm (z w) : MeasurableSet (d z w) :=
    measurableSet_le measurable_const (measurable_condOutside ν _ ((hmA w).inter (hmB z)))
  have ht₀ (z) : IsDeterminedOutside (S z) (d₀ z) := many_threshold_determined ν _ _ _
  have htd (z w) : IsDeterminedOutside (S w) (d z w) := many_threshold_determined ν _ _ _
  have hL : 0 < L := Nat.pow_pos (by have := hkS.trans hkS'; omega)
  have hradius (j) (hj : j ∈ R) :
      (n : ℝ) ^ (1 - lam₂) ≤ ((2 ^ j * L : ℕ) : ℝ) ∧
      ((2 ^ j * L : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 - lam₁) := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using (Finset.mem_filter.mp hj).2
  have hsize (j) (hj : j ∈ R) :=
    hSc k hkS' t ht (2 ^ j) (hradius j hj).1 (hradius j hj).2
  have hρ (j : ℕ) : 1 ≤ (2 : ℕ) ^ j := Nat.one_le_pow _ _ (by norm_num)
  have hmargin (j) (hj : j ∈ R) (z) (hz : z ∈ Z j) :
      i₀ + 20 * T * 2 ^ j ≤ z.1 ∧ z.1 + 20 * T * 2 ^ j ≤ i₁ := by
    obtain ⟨ij, hij, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨_, hl, hr, _⟩ := Finset.mem_filter.mp hij
    exact many_grid_margin hL (hρ j) (hsize j hj).2.2.2.2 hT hl hr
  have hbox (j) (hj : j ∈ R) (z) : box (j, z) ⊆ S (j, z) :=
    approachBoxEdges_subset_resampleCylinderEdges μ t L (2 ^ j) T₀ (hρ j) D hD
      (by simpa only [Nat.cast_mul] using (hsize j hj).2.1)
      (by simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, L] using (hsize j hj).2.2.1) z.1
        z.2
  have hpacking (j) (hj : j ∈ R) (Y : Finset (ℤ × ℤ)) (hY : Y ⊆ Z j) :=
    many_project_grid_packing μ t hL (zero_lt_one.trans_le (hρ j)) fine Y height
      (hsize j hj).2.1 (hsize j hj).2.2.1 hY
  have hmoment (j) (hj : j ∈ R) (Y : Finset (ℤ × ℤ)) (hY : Y ⊆ Z j) :
      ∀ᵐ x ∂M, condOutsideLIntegral ν (⋃ z ∈ Y, box (j, z))
        (fun ω => (∑ z ∈ Y, (A (j, z)).indicator (fun _ => (1 : ℝ≥0∞)) ω) ^ 2) x ≤
          ENNReal.ofReal C₂ := by
    let H := ⋃ z ∈ Y, box (j, z)
    filter_upwards [ae_ae_refill ν H hf'] with x hx
    exact encounter_many_fail_le_of_useful_of_inputs_core_part1 F P μ lam₁ lam₂ υ T₀ hT₀ hT kR C₀r
      C₀p C₂ kM ρM G₀ hMoment kN kB kC kA kE kQ kS hkS hSc k t ht i₀ i₁ f g hkM hkS' hL hradius
      hsize hρ hmargin hpacking j hj Y hY x hx
  have hproj (j) (hj : j ∈ R) (Y : Finset (ℤ × ℤ)) (hY : Y ⊆ Z j)
      (S' : Set (Edge 1)) (hY' : ∀ w ∈ Y, S (j, w) ⊆ S')
      (B' : Set (Config 1)) (hmB' : MeasurableSet B') :=
    many_project_tests ν Y (fun z => A (j, z)) (fun z => hmA (j, z))
      (fun z => S (j, z)) (fun z => box (j, z)) S' (fun z _ => hbox j hj z) hY'
      B' hmB' C₂ (hmoment j hj Y hY)
  have hstart (j) (hj : j ∈ R) : ∑ z ∈ Z j, M (d₀ (j, z)) ≤ ENNReal.ofReal K :=
    many_start_test_bound ν (Z j) (fun z => A (j, z)) (fun z => S (j, z)) hC₂
      (hproj j hj (Z j) (fun _ h => h) univ (fun _ _ => subset_univ _) univ MeasurableSet.univ)
  have hstep (j' j) (hj' : j' ∈ R) (hj : j ∈ R) (z) (hz : z ∈ Z j) :
      ∀ᵐ ω ∂M, ∑ w ∈ (Z j').filter (fun w => S (j', w) ⊆ S (j, z)),
        condOutside ν (S (j, z)) (d (j, z) (j', w)) ω ≤
          ENNReal.ofReal (Real.exp (-(4 * Real.log 4 / δ))) := by
    let Y := (Z j').filter (fun w => S (j', w) ⊆ S (j, z))
    exact encounter_many_fail_le_of_useful_of_inputs_core_part3 F P hP μ lam₁ lam₂ υ T₀ hT₀ τ δ hT
      D hD kR C₀r C₀p C₂ kM ρM G₀ hG₀ hMoment hG kN M₀ ξ hstepConstant σ kB hB kC kA kE kQ kS hkS
      hSc k t ht i₀ i₁ hi₀₁ hspan f g hfin hkM hkB hkS' hPM hf' hmA hmB hL hradius hsize hρ
      hmargin hbox hpacking hmoment hproj j' j hj' hj z hz
  let regular (ij : ℤ × ℤ) (ω : Config 1) (j : ℕ) :=
    IsRegularRadius F μ t L i₀ i₁ f g Pstar Rstar T₀ D₀ α Creg D CD (2 ^ j) ij.1 (height ij) ω
  let Fail (ij : ℤ × ℤ) (ω : Config 1) (j : ℕ) :=
    ¬ RadiusPasses μ t L i₀ i₁ f g σ D₀ τ T₀ (2 ^ j) (cutSite L ij.1 (height ij)) ω
  let enc := encounterSet μ t n L i₀ i₁ f g Pstar Rstar
  let bad (ω : Config 1) (ij : ℤ × ℤ) := δ * (R.card : ℝ) < ((R.filter (Fail ij ω)).card : ℝ)
  let BadR : Set (Config 1) := {ω | ∃ ij ∈ fine,
    δ / 4 * (R.card : ℝ) < ((R.filter fun j => ¬ regular ij ω j).card : ℝ)}
  have hBadR : P BadR ≤ ENNReal.ofReal (CR * (n : ℝ) ^ (-20 : ℝ)) := by
    refine (measure_mono ?_).trans (hR k hkR t ht i₀ i₁ hi₀₁ hspan f g hfin)
    rintro ω ⟨ij, hij, hbad⟩
    obtain ⟨hwin, hl, hr, hh⟩ := Finset.mem_filter.mp hij
    exact ⟨ij, hwin, hl, hr, hh, hbad⟩
  let BadG : Set (Config 1) := {ω | ω ∉ BadR ∧ vfinite ω ∧ ∃ ij ∈ enc ω, bad ω ij}
  -- Only lists in a single residue class contribute to the union estimate.
  let spaced (V : Finset ℕ) := ∀ j ∈ V, ∀ j' ∈ V, j % b = j' % b
  let Elist (V : Finset ℕ) := if spaced V then manyListEvent S d₀ d Z V else univ
  have hElist (a' : ℕ) (_ha' : a' ∈ Finset.range b) (U : Finset ℕ)
      (hU : U ⊆ R.filter (fun j => j % b = a')) (hU₀ : 0 < U.card) :=
    many_spaced_test_tail ν S d₀ d Z R hm₀ hm ht₀ htd hstart hstep hU hU₀
  have hcover (ω) (hω : ω ∈ BadG) :
      ∃ U ⊆ R, 3 * δ / 4 * R.card < (U.card : ℝ) ∧ ∀ V ⊆ U, ω ∈ Elist V := by
    exact encounter_many_fail_le_of_useful_of_inputs_core_hcover F μ lam₁ lam₂ υ A₀ T₀ D₀ τ δ α
      Creg D CD C₀r C₀p G₀ kN hN M₀ σ Bstar kC hC _ hb hbStar k t ht i₀ i₁ hi₀₁ hspan f g hkN hkC
      hradius ω hω
  obtain ⟨hlength, hdecay⟩ := hE k hkE R.card (hA k hkA)
  have hBadG : P BadG ≤ ENNReal.ofReal (b * K * (n : ℝ) ^ (-e)) := by
    rw [hPM]
    exact many_dense_union_tail R (Nat.succ_pos _) hδ hK.le hlength Elist BadG hElist hcover hdecay
  -- Integrate the encounter count over a measurable cover of the two bad events.
  let exceptional := toMeasurable P (BadR ∪ BadG)
  have hn : (1 : ℝ) ≤ n := by
    exact_mod_cast (Nat.one_le_pow 20 k (by have := hkS.trans hkS'; omega))
  have hmeasure : P exceptional ≤ ENNReal.ofReal (CB * (n : ℝ) ^ (-e)) :=
    many_exceptional_budget hn he20 hCR.le hK.le hBadR hBadG
  have hfinite : ∀ᵐ ω ∂P, vfinite ω := hPM.symm ▸ hf'
  have hcontain := many_contains_exceptional (A := BadR) hfinite enc bad
  exact (many_lintegral_filter_card_le P enc bad exceptional (measurableSet_toMeasurable ..)
    hcontain).trans (hQ k hkQ t ht i₀ i₁ hi₀₁ hspan f g hfin exceptional hmeasure)

open Classical in
/-- The expected number of encounters with many failed radii (o:many), from the published inputs. -/
theorem encounter_many_fail_le_of_useful_of_inputs
    (h_regular_radii_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (lam₁ lam₂ υ A₀ : ℝ) (_hlam₁ : 0 < lam₁)
    (_hlam₁₂ : lam₁ < lam₂) (_hlam₂ : lam₂ < 1 / 20) (_hυ : 0 < υ) (_hυ' : υ < lam₁ / 2)
    (_hA₀ : 1 ≤ A₀) (T₀ : ℕ) (_hT₀ : 4 ≤ T₀) (D₀ : ℝ) (_hD₀ : 1 ≤ D₀),
    ∀ δ₁ : ℝ, 0 < δ₁ →
    ∃ α Creg D CD : ℝ, 0 < α ∧ 0 < Creg ∧ 10 * ((T₀ : ℝ) + 2) < D ∧ 10 * Creg < D ∧
      10 * (D₀ + 2) < D ∧ 0 < CD ∧
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ i₀ i₁ : ℤ, i₀ < i₁ →
      ((((i₁ - i₀) * (k ^ 19 : ℕ) : ℤ)) : ℝ) ≤ 3 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) →
      ∀ f g : Fin 2 → ℤ → EReal,
      (∀ J, ∀ᵐ ω ∂P, layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J) ω ≠ ⊤ ∧
        layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J) ω ≠ ⊥) →
      P {ω | ∃ ij ∈ (Finset.Icc i₀ i₁) ×ˢ (Finset.Icc (-((k ^ 20 : ℕ) : ℤ) ^ 3) (((k ^ 20 : ℕ) : ℤ)
        ^ 3)),
        2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ) ≤ (((ij.1 - i₀) * (k ^ 19 : ℕ) : ℤ) : ℝ) ∧
        2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ) ≤ (((i₁ - ij.1) * (k ^ 19 : ℕ) : ℤ) : ℝ) ∧
        |ij.2 * (⌊scaleW μ (k ^ 19 : ℕ) t⌋₊ : ℤ)| ≤ ((k ^ 20 : ℕ) : ℤ) ^ 3 ∧
        δ₁ * ((radiiExps (k ^ 20) (k ^ 19) lam₁ lam₂).card : ℝ) <
          (((radiiExps (k ^ 20) (k ^ 19) lam₁ lam₂).filter fun j : ℕ =>
            ¬ IsRegularRadius F μ t (k ^ 19) i₀ i₁ f g (Real.log ((k ^ 20 : ℕ) : ℝ) ^ A₀)
              (2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ)) T₀ D₀ α Creg D CD (2 ^ j) ij.1
              (ij.2 * ⌊scaleW μ (k ^ 19 : ℕ) t⌋₊) ω).card : ℝ)} ≤
        ENNReal.ofReal (C * ((k ^ 20 : ℕ) : ℝ) ^ (-20 : ℝ)))
    (h_condOutside_approach_ge_half_of_regularRadius : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (lam₁ lam₂ υ A₀ : ℝ) (_hlam₁ : 0 < lam₁)
    (_hlam₁₂ : lam₁ < lam₂) (_hlam₂ : lam₂ < 1 / 20) (_hυ : 0 < υ) (_hυ' : υ < lam₁ / 2)
    (_hA₀ : 1 ≤ A₀) (T₀ : ℕ) (_hT₀ : 4 ≤ T₀) (D₀ α Creg D CD : ℝ) (_hD₀ : 1 ≤ D₀) (_hα : 0 < α)
    (_hCreg : 0 < Creg) (_hD : 10 * ((T₀ : ℝ) + 2) < D) (_hDC : 10 * Creg < D) (_hCD : 0 < CD),
    ∃ C₀s : ℝ, 10 ≤ C₀s ∧ ∀ C₀ : ℝ, C₀s ≤ C₀ →
    ∀ G : ℕ → ℝ → ℕ → ℤ → ℤ → Set (Config 1),
    (∀ k t ρ κ y, MeasurableSet (G k t ρ κ y) ∧
      IsDeterminedOutside (approachBoxEdges μ t (k ^ 19) ρ κ y)ᶜ (G k t ρ κ y)) →
    (∃ k₁ ρ₁ : ℕ, ∀ k : ℕ, k₁ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ ρ : ℕ, ρ₁ ≤ ρ → ∀ κ y : ℤ,
      ENNReal.ofReal (9 / 10) ≤ P (G k t ρ κ y)) →
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ i₀ i₁ : ℤ, i₀ < i₁ →
      ((((i₁ - i₀) * (k ^ 19 : ℕ) : ℤ)) : ℝ) ≤ 3 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) →
      ∀ (f g : Fin 2 → ℤ → EReal) (j : ℕ),
      ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₂) ≤ ((2 ^ j * k ^ 19 : ℕ) : ℝ) →
      ((2 ^ j * k ^ 19 : ℕ) : ℝ) ≤ ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁) →
      ∀ (i h : ℤ) (ω : Config 1),
      2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ) ≤ (((i - i₀) * (k ^ 19 : ℕ) : ℤ) : ℝ) →
      2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ) ≤ (((i₁ - i) * (k ^ 19 : ℕ) : ℤ) : ℝ) →
      (∀ J, layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J) ω ≠ ⊤ ∧
        layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J) ω ≠ ⊥) →
      IsEncounter μ t (k ^ 19) i₀ i₁ f g (Real.log ((k ^ 20 : ℕ) : ℝ) ^ A₀)
        (2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ)) i h ω →
      IsRegularRadius F μ t (k ^ 19) i₀ i₁ f g (Real.log ((k ^ 20 : ℕ) : ℝ) ^ A₀)
        (2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ)) T₀ D₀ α Creg D CD (2 ^ j) i h ω →
      (1 / 2 : ℝ≥0∞) ≤ condOutside (fun _ : Edge 1 => F)
        (resampleCylinderEdges μ t (k ^ 19) (2 ^ j) (T₀ + 2) D (gridCut (2 ^ j) i)
          (gridHeight μ t (k ^ 19) (2 ^ j) i h))
        (approachEvent μ t (k ^ 19) i₀ i₁ f g ((T₀ + 2) * 2 ^ j) C₀ (gridCut (2 ^ j) i)
            (gridHeight μ t (k ^ 19) (2 ^ j) i h) ∩
          G k t ((T₀ + 2) * 2 ^ j) (gridCut (2 ^ j) i) (gridHeight μ t (k ^ 19) (2 ^ j) i h)) ω)
    (h_approach_moment_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∀ C₀ : ℝ, 10 ≤ C₀ → ∀ Dstar : ℕ, 1 ≤ Dstar → ∀ j : ℕ, 1 ≤ j → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ ρ₀ : ℕ, ∃ G : ℕ → ℝ → ℕ → ℤ → ℤ → Set (Config 1),
    (∀ k t ρ κ y, MeasurableSet (G k t ρ κ y) ∧
      IsDeterminedOutside (approachBoxEdges μ t (k ^ 19) ρ κ y)ᶜ (G k t ρ κ y)) ∧
    ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ ρ : ℕ, ρ₀ ≤ ρ →
      ((ρ * k ^ 19 : ℕ) : ℝ) ≤ 4 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) →
      (∀ κ y : ℤ, ENNReal.ofReal (1 - ε) ≤ P (G k t ρ κ y)) ∧
      ∀ (i₀ i₁ : ℤ) (Z : Finset (ℤ × ℤ)),
        (∀ z ∈ Z, i₀ + 20 * ρ ≤ z.1 ∧ z.1 + 20 * ρ ≤ i₁) →
        (∀ a c : ℝ, (Z.filter fun z => a ≤ ((z.1 * (k ^ 19 : ℕ) : ℤ) : ℝ) ∧
            ((z.1 * (k ^ 19 : ℕ) : ℤ) : ℝ) < a + ((ρ * k ^ 19 : ℕ) : ℝ) ∧
            c ≤ lineOffset t 0 (cutSite (k ^ 19) z.1 z.2) ∧
            lineOffset t 0 (cutSite (k ^ 19) z.1 z.2) < c + scaleW μ (ρ * k ^ 19 : ℕ) t).card ≤
          Dstar) →
        ∀ (x : Config 1) (f g : Fin 2 → ℤ → EReal),
        (∀ J, ∀ᵐ ξ ∂Measure.infinitePi (fun _ : Edge 1 => F),
          layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J)
              (refill (⋃ z ∈ Z, approachBoxEdges μ t (k ^ 19) ρ z.1 z.2) x ξ) ≠ ⊤ ∧
          layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J)
              (refill (⋃ z ∈ Z, approachBoxEdges μ t (k ^ 19) ρ z.1 z.2) x ξ) ≠ ⊥) →
        ∫⁻ ξ, (∑ z ∈ Z, (approachEvent μ t (k ^ 19) i₀ i₁ f g ρ C₀ z.1 z.2 ∩ G k t ρ z.1
          z.2).indicator
            (fun _ => (1 : ℝ≥0∞))
            (refill (⋃ z ∈ Z, approachBoxEdges μ t (k ^ 19) ρ z.1 z.2) x ξ)) ^ j
          ∂Measure.infinitePi (fun _ : Edge 1 => F) ≤ ENNReal.ofReal C)
    (h_condOutside_crossingFail_le_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (lam₁ lam₂ : ℝ) (_hlam₁ : 0 < lam₁)
    (_hlam₁₂ : lam₁ < lam₂) (_hlam₂ : lam₂ < 1 / 20) (T₀ : ℕ) (_hT₀ : 4 ≤ T₀) (τ D : ℝ)
    (_hτ : 0 < τ) (_hτ' : τ < 1 / 4) (_hD : 10 * ((T₀ : ℝ) + 2) < D),
    ∀ M₀ : ℝ, 0 < M₀ → ∀ ξ : ℝ, 0 < ξ → ∃ σ₀ : ℝ, 0 < σ₀ ∧ σ₀ ≤ 1 ∧ ∀ σ : ℝ, 0 < σ → σ ≤ σ₀ →
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ i₀ i₁ : ℤ, i₀ < i₁ →
      ((((i₁ - i₀) * (k ^ 19 : ℕ) : ℤ)) : ℝ) ≤ 3 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) →
      ∀ (f g : Fin 2 → ℤ → EReal) (j : ℕ),
      ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₂) ≤ ((2 ^ j * k ^ 19 : ℕ) : ℝ) →
      ((2 ^ j * k ^ 19 : ℕ) : ℝ) ≤ ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁) →
      ∀ (κ y : ℤ) (ω : Config 1), i₀ + 3 * (T₀ + 2) * 2 ^ j ≤ κ → κ + 3 * (T₀ + 2) * 2 ^ j ≤ i₁ →
      (∀ J, ∀ᵐ ξ' ∂Measure.infinitePi (fun _ : Edge 1 => F),
        layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J)
            (refill (resampleCylinderEdges μ t (k ^ 19) (2 ^ j) (T₀ + 2) D κ y) ω ξ') ≠ ⊤ ∧
        layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J)
            (refill (resampleCylinderEdges μ t (k ^ 19) (2 ^ j) (T₀ + 2) D κ y) ω ξ') ≠ ⊥) →
      condOutside (fun _ : Edge 1 => F) (resampleCylinderEdges μ t (k ^ 19) (2 ^ j) (T₀ + 2) D κ y)
        (crossingFailSet μ t (k ^ 19) i₀ i₁ f g (2 ^ j) (T₀ + 2) T₀ D σ M₀ τ κ y) ω ≤
        ENNReal.ofReal ξ)
    (h_child_of_regularRadius : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (lam₁ lam₂ υ A₀ : ℝ) (_hlam₁ : 0 < lam₁)
    (_hlam₁₂ : lam₁ < lam₂) (_hlam₂ : lam₂ < 1 / 20) (_hυ : 0 < υ) (_hυ' : υ < lam₁ / 2)
    (_hA₀ : 1 ≤ A₀) (T₀ : ℕ) (_hT₀ : 4 ≤ T₀) (D₀ τ α Creg D CD : ℝ) (_hD₀ : 1 ≤ D₀) (_hτ : 0 < τ)
    (_hτ' : τ < 1 / 4) (_hα : 0 < α) (_hCreg : 0 < Creg) (_hD : 10 * ((T₀ : ℝ) + 2) < D)
    (_hDC : 10 * Creg < D) (_hDD₀ : 10 * (D₀ + 2) < D) (_hCD : 0 < CD),
    ∃ C₀s : ℝ, 10 ≤ C₀s ∧ ∀ C₀ : ℝ, C₀s ≤ C₀ →
    ∀ G : ℕ → ℝ → ℕ → ℤ → ℤ → Set (Config 1),
    (∀ k t ρ κ y, MeasurableSet (G k t ρ κ y) ∧
      IsDeterminedOutside (approachBoxEdges μ t (k ^ 19) ρ κ y)ᶜ (G k t ρ κ y)) →
    (∃ k₁ ρ₁ : ℕ, ∀ k : ℕ, k₁ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ ρ : ℕ, ρ₁ ≤ ρ → ∀ κ y : ℤ,
      ENNReal.ofReal (9 / 10) ≤ P (G k t ρ κ y)) →
    ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ σ : ℝ, 0 < σ → σ ≤ 1 → ∃ Bstar : ℝ, 1 ≤ Bstar ∧ ∃ k₀ : ℕ,
    ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ i₀ i₁ : ℤ, i₀ < i₁ →
      ((((i₁ - i₀) * (k ^ 19 : ℕ) : ℤ)) : ℝ) ≤ 3 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) →
      ∀ (f g : Fin 2 → ℤ → EReal) (j j' : ℕ),
      ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₂) ≤ ((2 ^ j' * k ^ 19 : ℕ) : ℝ) →
      ((2 ^ j * k ^ 19 : ℕ) : ℝ) ≤ ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁) →
      Bstar * 2 ^ j' ≤ 2 ^ j →
      ∀ (i h : ℤ) (ω : Config 1),
      2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ) ≤ (((i - i₀) * (k ^ 19 : ℕ) : ℤ) : ℝ) →
      2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ) ≤ (((i₁ - i) * (k ^ 19 : ℕ) : ℤ) : ℝ) →
      (∀ J, layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J) ω ≠ ⊤ ∧
        layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J) ω ≠ ⊥) →
      IsEncounter μ t (k ^ 19) i₀ i₁ f g (Real.log ((k ^ 20 : ℕ) : ℝ) ^ A₀)
        (2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ)) i h ω →
      IsRegularRadius F μ t (k ^ 19) i₀ i₁ f g (Real.log ((k ^ 20 : ℕ) : ℝ) ^ A₀)
        (2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ)) T₀ D₀ α Creg D CD (2 ^ j) i h ω →
      IsRegularRadius F μ t (k ^ 19) i₀ i₁ f g (Real.log ((k ^ 20 : ℕ) : ℝ) ^ A₀)
        (2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ)) T₀ D₀ α Creg D CD (2 ^ j') i h ω →
      ¬ RadiusPasses μ t (k ^ 19) i₀ i₁ f g σ D₀ τ T₀ (2 ^ j) (cutSite (k ^ 19) i h) ω →
      resampleCylinderEdges μ t (k ^ 19) (2 ^ j') (T₀ + 2) D (gridCut (2 ^ j') i)
          (gridHeight μ t (k ^ 19) (2 ^ j') i h) ⊆
        resampleCylinderEdges μ t (k ^ 19) (2 ^ j) (T₀ + 2) D (gridCut (2 ^ j) i)
          (gridHeight μ t (k ^ 19) (2 ^ j) i h) ∧
      (1 / 2 : ℝ≥0∞) ≤ condOutside (fun _ : Edge 1 => F)
        (resampleCylinderEdges μ t (k ^ 19) (2 ^ j') (T₀ + 2) D (gridCut (2 ^ j') i)
          (gridHeight μ t (k ^ 19) (2 ^ j') i h))
        (approachEvent μ t (k ^ 19) i₀ i₁ f g ((T₀ + 2) * 2 ^ j') C₀ (gridCut (2 ^ j') i)
            (gridHeight μ t (k ^ 19) (2 ^ j') i h) ∩
          G k t ((T₀ + 2) * 2 ^ j') (gridCut (2 ^ j') i) (gridHeight μ t (k ^ 19) (2 ^ j') i h) ∩
          crossingFailSet μ t (k ^ 19) i₀ i₁ f g (2 ^ j) (T₀ + 2) T₀ D σ M₀ τ (gridCut (2 ^ j) i)
            (gridHeight μ t (k ^ 19) (2 ^ j) i h)) ω)
    (h_setLIntegral_encounterSet_card_le_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (lam₁ υ A₀ : ℝ) (_hlam₁ : 0 < lam₁) (_hlam₁' : lam₁ <
      1 / 20)
    (_hυ : 0 < υ) (_hυ' : υ < lam₁ / 2) (_hA₀ : 1 ≤ A₀),
    ∀ b : ℝ, 0 < b → ∀ CB : ℝ, 0 < CB → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ i₀ i₁ : ℤ, i₀ < i₁ →
      ((((i₁ - i₀) * (k ^ 19 : ℕ) : ℤ)) : ℝ) ≤ 3 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) →
      ∀ f g : Fin 2 → ℤ → EReal,
      (∀ J, ∀ᵐ ω ∂P, layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J) ω ≠ ⊤ ∧
        layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J) ω ≠ ⊥) →
      ∀ B : Set (Config 1), P B ≤ ENNReal.ofReal (CB * ((k ^ 20 : ℕ) : ℝ) ^ (-b)) →
      ∫⁻ ω in B, ((encounterSet μ t (k ^ 20) (k ^ 19) i₀ i₁ f g
          (Real.log ((k ^ 20 : ℕ) : ℝ) ^ A₀) (2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ)) ω).card :
            ℝ≥0∞) ∂P ≤
        ENNReal.ofReal (C * ((k ^ 20 : ℕ) : ℝ) ^ (-(b / 4))))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (lam₁ lam₂ υ A₀ : ℝ) (hlam₁ : 0 < lam₁) (hlam₁₂ : lam₁
      < lam₂)
    (hlam₂ : lam₂ < 1 / 20) (hυ : 0 < υ) (hυ' : υ < lam₁ / 2) (hA₀ : 1 ≤ A₀)
    (T₀ : ℕ) (hT₀ : 4 ≤ T₀) (D₀ τ : ℝ) (hD₀ : 1 ≤ D₀) (hτ : 0 < τ) (hτ' : τ < 1 / 4) :
    ∀ δ : ℝ, 0 < δ → ∃ σ c₁ C : ℝ, 0 < σ ∧ 0 < c₁ ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ i₀ i₁ : ℤ, i₀ < i₁ →
      ((((i₁ - i₀) * (k ^ 19 : ℕ) : ℤ)) : ℝ) ≤ 3 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) →
      ∀ f g : Fin 2 → ℤ → EReal,
      (∀ J, ∀ᵐ ω ∂P, layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J) ω ≠ ⊤ ∧
        layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J) ω ≠ ⊥) →
      ∫⁻ ω, (((encounterSet μ t (k ^ 20) (k ^ 19) i₀ i₁ f g
          (Real.log ((k ^ 20 : ℕ) : ℝ) ^ A₀) (2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ)) ω).filter
          fun ij => δ * ((radiiExps (k ^ 20) (k ^ 19) lam₁ lam₂).card : ℝ) <
            (((radiiExps (k ^ 20) (k ^ 19) lam₁ lam₂).filter fun j : ℕ =>
              ¬ RadiusPasses μ t (k ^ 19) i₀ i₁ f g σ D₀ τ T₀ (2 ^ j)
                (cutSite (k ^ 19) ij.1 (ij.2 * ⌊scaleW μ (k ^ 19 : ℕ) t⌋₊)) ω).card : ℝ)).card :
        ℝ≥0∞) ∂P ≤
        ENNReal.ofReal (C * ((k ^ 20 : ℕ) : ℝ) ^ (-c₁)) :=
  encounter_many_fail_le_of_useful_of_inputs_core h_regular_radii_of_useful
    h_condOutside_approach_ge_half_of_regularRadius h_approach_moment_of_useful
    h_condOutside_crossingFail_le_of_useful h_child_of_regularRadius
    h_setLIntegral_encounterSet_card_le_of_useful F hU P hP μ hμ lam₁ lam₂ υ A₀ hlam₁ hlam₁₂ hlam₂
    hυ hυ' hA₀ T₀ hT₀ D₀ τ hD₀ hτ hτ'

end FPPCurvature
