/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Cutoff
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Identity.Tel.Bounds
import LeanPool.FPPFluctuations.Curvature.Identity.Tel.Continuation
import LeanPool.FPPFluctuations.Curvature.Identity.Tel.LayerLaw
import LeanPool.FPPFluctuations.Curvature.Identity.Tel.Integral
import LeanPool.FPPFluctuations.Curvature.Found.Sample.Laws
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import LeanPool.FPPFluctuations.Lattice.Strip.Geometry
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic.Linarith

/-! Second-moment bounds for the displaced values (pl:3436–3438). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice CurvatureVariance.Infra.FPP

private theorem mass_enorm_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (c : ℝ) :
    eLpNorm (fun _ : Ω => c) 2 P = ENNReal.ofReal |c| := by
  rw [eLpNorm_const c (by norm_num) (IsProbabilityMeasure.ne_zero P), measure_univ,
    ENNReal.one_rpow, mul_one, ← ofReal_norm, Real.norm_eq_abs]

private theorem mass_eLpNorm_walkCost {F : Measure ℝ≥0} {P : Measure (Config 1)}
    (hP : IsIIDWeights P F)
    {u v : Vertex 1} (γ : (latticeGraph 1).Walk u v) :
    eLpNorm (fun ω => (walkCost ω γ : ℝ)) 2 P ≤
      γ.length * eLpNorm (fun x : ℝ≥0 => (x : ℝ)) 2 F := by
  rw [walkCost_eq_sum_fun]
  refine (eLpNorm_sum_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans_eq ?_
  simp only [IdentDistrib.eLpNorm_eq (IsIIDWeights.identDistrib hP _), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, SimpleGraph.Walk.length_darts]

private theorem mass_const_height_kernel {L : ℕ} (hL : 2 ≤ L)
    (μ : PtNorm 1) (t : ℝ) (i y : ℤ)
    {F : Measure ℝ≥0} {P : Measure (Config 1)} [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) :
    ∃ U : Config 1 → ℝ, Measurable U ∧ (∀ ω, 0 ≤ U ω) ∧
      (∀ ω, layerKernel μ t L i ω y y ≤ (U ω : EReal)) ∧
      eLpNorm U 2 P ≤ (L + 2 : ℝ≥0∞) * eLpNorm (fun x : ℝ≥0 => (x : ℝ)) 2 F +
        ENNReal.ofReal (|dualSlopeCost μ (deriv (slopeCost μ) t)| * L) := by
  let u := cutSite L i y
  let v := cutSite L (i + 1) y
  have he : (i + 1) * (L : ℤ) = i * L + L := by rw [add_mul, one_mul]
  have hw : i * (L : ℤ) + 2 ≤ (i + 1) * L := by omega
  have hu : InStrip (i * L) ((i + 1) * L) u := ⟨le_rfl, by change i * (L : ℤ) ≤ _; omega⟩
  have hv : InStrip (i * L) ((i + 1) * L) v := ⟨by change _ ≤ (i + 1) * (L : ℤ); omega, le_rfl⟩
  obtain ⟨γ, hγ, _, hlen⟩ := exists_isStripWalk_isPath_length_le hw hu hv
  let C := dualSlopeCost μ (deriv (slopeCost μ) t)
  have hc : kernelPrice μ t (vtx L (y - y)) = C * L := by
    simp [C, kernelPrice, vtx]
  refine ⟨fun ω => (walkCost ω γ : ℝ) + |C| * L,
    (measurable_walkCost_real γ).add_const _, fun ω => by positivity, ?_, ?_⟩
  · intro ω
    rw [layerKernel, layeredTime_succ (by omega), hc, sub_eq_add_neg, EReal.coe_add]
    refine add_le_add (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (stripTime_le_walkCost _ _ ω γ hγ))
      ?_
    rw [← EReal.coe_neg, EReal.coe_le_coe_iff, ← neg_mul]
    exact mul_le_mul_of_nonneg_right (neg_le_abs _) (Nat.cast_nonneg _)
  · have hlen' : γ.length ≤ L + 2 := by
      simpa [u, v, cutSite, vtx, he, l1Norm] using hlen
    refine (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans ?_
    rw [mass_enorm_const, abs_of_nonneg (by positivity : 0 ≤ |C| * L)]
    have hlen'' : (γ.length : ℝ≥0∞) ≤ (L + 2 : ℝ≥0∞) := by exact_mod_cast hlen'
    exact add_le_add_left ((mass_eLpNorm_walkCost hP γ).trans
      (mul_le_mul_left hlen'' _)) _


private theorem mass_dispMin_upper {L : ℕ} (hL : 2 ≤ L) (μ : PtNorm 1) (t : ℝ) (d : ℕ)
    (pr : LayerProblem) (i : ℕ) (hi : i ≤ pr.m)
    {y : ℤ} (hy : y ∈ pr.grp .A) (hy0 : pr.price .A y = 0)
    {F : Measure ℝ≥0} {P : Measure (Config 1)} [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) :
    ∃ U : Config 1 → ℝ, Measurable U ∧ (∀ ω, 0 ≤ U ω) ∧
      (∀ ω b, dispMin μ t L d pr ω i b ≤ (U ω : EReal)) ∧
      eLpNorm U 2 P ≤ (2 * pr.m : ℝ≥0∞) *
        ((L + 2 : ℝ≥0∞) * eLpNorm (fun x : ℝ≥0 => (x : ℝ)) 2 F +
          ENNReal.ofReal (|dualSlopeCost μ (deriv (slopeCost μ) t)| * L)) +
        ENNReal.ofReal (|pr.q - deriv (slopeCost μ) t| * d) := by
  classical
  let B := (L + 2 : ℝ≥0∞) * eLpNorm (fun x : ℝ≥0 => (x : ℝ)) 2 F +
    ENNReal.ofReal (|dualSlopeCost μ (deriv (slopeCost μ) t)| * L)
  let δ := pr.q - deriv (slopeCost μ) t
  choose K hKm hK₀ hK hKn using fun (j z : ℤ) => mass_const_height_kernel hL μ t j z hP
  have hsum (S : Finset ℕ) (z : ℤ) (f : ℕ → ℤ) :
      eLpNorm (∑ j ∈ S, K (f j) z) 2 P ≤ (S.card : ℝ≥0∞) * B := by
    refine (eLpNorm_sum_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans ?_
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := S) fun j _ => hKn (f j) z)
  let A (j : ℕ) := ∑ a ∈ Finset.range j, K a y
  let H (j : ℕ) (z : ℤ) := ∑ a ∈ Finset.range j, K ((pr.m : ℤ) - (a + 1)) z
  have hA (j : ℕ) (ω : Config 1) :
      arrival μ t L pr .A ω j y ≤ ((δ * y + A j ω : ℝ) : EReal) := by
    induction j with
    | zero => simp [arrival, hy, hy0, A, δ]
    | succ j ih =>
        rw [arrival]
        have h := add_le_add ih (hK j y ω)
        refine (iInf_le _ y).trans (h.trans_eq ?_)
        rw [← EReal.coe_add, EReal.coe_eq_coe_iff]
        simp only [A, Finset.sum_range_succ, Finset.sum_apply]
        ring
  have hH (j : ℕ) (z : ℤ) (ω : Config 1) :
      contFromEnd μ t L pr ω j z ≤ ((-δ * z + H j z ω : ℝ) : EReal) := by
    induction j with
    | zero =>
        change ((-(δ * z) : ℝ) : EReal) ≤ ((-δ * z + H 0 z ω : ℝ) : EReal)
        simp only [H, Finset.range_zero, Finset.sum_empty, Pi.zero_apply, add_zero, neg_mul,
          le_refl]
    | succ j ih =>
        rw [contFromEnd]
        have h := add_le_add (hK ((pr.m : ℤ) - (j + 1)) z ω) ih
        refine (iInf_le _ z).trans (h.trans_eq ?_)
        rw [← EReal.coe_add, EReal.coe_eq_coe_iff]
        simp only [H, Finset.sum_range_succ, Finset.sum_apply]
        ring
  let U := (A i + H (pr.m - i) y) + H (pr.m - i) (y - d) + fun _ => |δ| * d
  have hAm : Measurable (A i) := by
    simpa only [A, ← Finset.sum_apply] using
      Finset.measurable_sum (Finset.range i) (fun j _ => hKm j y)
  have hHm (z : ℤ) : Measurable (H (pr.m - i) z) :=
    by simpa only [H, ← Finset.sum_apply] using
      Finset.measurable_sum (Finset.range (pr.m - i)) (fun j _ => hKm ((pr.m : ℤ) - (j + 1)) z)
  have hA₀ (ω : Config 1) : 0 ≤ A i ω := by
    simp only [A, Finset.sum_apply]
    exact Finset.sum_nonneg fun j _ => hK₀ j y ω
  have hH₀ (z : ℤ) (ω : Config 1) : 0 ≤ H (pr.m - i) z ω := by
    simp only [H, Finset.sum_apply]
    exact Finset.sum_nonneg fun j _ => hK₀ _ z ω
  refine ⟨U, ((hAm.add (hHm y)).add (hHm (y - d))).add measurable_const,
    fun ω => add_nonneg (add_nonneg (add_nonneg (hA₀ ω) (hH₀ y ω)) (hH₀ (y - d) ω))
      (by positivity), ?_, ?_⟩
  · intro ω b
    refine (iInf_le _ y).trans ?_
    have h : classMin μ t L pr ω i b y ≤ ((δ * y + A i ω : ℝ) : EReal) :=
      (min_le_left _ _).trans (hA i ω)
    unfold labelShift
    split_ifs
    · refine (add_le_add h (hH _ _ ω)).trans ?_
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      simp only [U, Pi.add_apply, Int.cast_sub, Int.cast_natCast]
      have hδ := mul_le_mul_of_nonneg_right (le_abs_self δ) (show (0 : ℝ) ≤ d by positivity)
      linarith only [hδ, hH₀ y ω]
    · rw [sub_zero]
      refine (add_le_add h (hH _ _ ω)).trans ?_
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      simp only [U, Pi.add_apply]
      linarith only [hH₀ (y - d) ω, show 0 ≤ |δ| * (d : ℝ) by positivity]
  · have hAn : eLpNorm (A i) 2 P ≤ i * B := by
      simpa only [A, Finset.card_range] using hsum (Finset.range i) y (fun a => a)
    have hHn (z : ℤ) : eLpNorm (H (pr.m - i) z) 2 P ≤ ((pr.m - i : ℕ) : ℝ≥0∞) * B := by
      simpa only [H, Finset.card_range] using hsum (Finset.range (pr.m - i)) z
        (fun a => (pr.m : ℤ) - (a + 1))
    have hadd {f g : Config 1 → ℝ} :
        eLpNorm (f + g) 2 P ≤ eLpNorm f 2 P + eLpNorm g 2 P :=
      eLpNorm_add_le (by norm_num)
    calc
      _ ≤ ((i : ℝ≥0∞) * B + ((pr.m - i : ℕ) : ℝ≥0∞) * B) +
          ((pr.m - i : ℕ) : ℝ≥0∞) * B + ENNReal.ofReal (|δ| * d) := by
        refine (hadd (f := (A i + H (pr.m - i) y) + H (pr.m - i) (y - d))).trans ?_
        rw [mass_enorm_const, abs_of_nonneg (by positivity : 0 ≤ |δ| * d)]
        exact add_le_add_left (hadd.trans
          (add_le_add (hadd.trans (add_le_add hAn (hHn y))) (hHn _))) _
      _ ≤ _ := by
        rw [← add_mul, ← add_mul, ← Nat.cast_add, Nat.add_sub_of_le hi]
        change _ ≤ (2 * pr.m : ℝ≥0∞) * B + ENNReal.ofReal (|δ| * d)
        apply add_le_add_left
        gcongr
        exact_mod_cast (show pr.m + (pr.m - i) ≤ 2 * pr.m by omega)

private theorem mass_lagMin_le_cut_cost (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem)
    (ω : Config 1) (i : ℕ) (b : ℝ) (y : ℤ)
    (hcut : ∀ J, levelMin μ t L pr J ω =
      ⨅ w : ℤ, arrival μ t L pr J ω i w + continuation μ t L pr ω i w) :
    lagMin μ t L pr ω b ≤ classMin μ t L pr ω i b y + continuation μ t L pr ω i y := by
  unfold lagMin classMin
  rw [min_def (arrival μ t L pr .A ω i y)]
  split_ifs
  · exact (min_le_left _ _).trans ((hcut .A).trans_le (iInf_le _ y))
  · rw [add_right_comm]
    exact (min_le_right _ _).trans (add_le_add_left ((hcut .B).trans_le (iInf_le _ y)) _)

private theorem mass_dispMin_eLpNorm_le {L : ℕ} (hL : 2 ≤ L) (μ : PtNorm 1) (t : ℝ) (d : ℕ)
    (pr : LayerProblem) (i : ℕ) (hi : i ≤ pr.m)
    {y : ℤ} (hy : y ∈ pr.grp .A) (hy0 : pr.price .A y = 0)
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] {P : Measure (Config 1)} [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) {M : ℝ≥0∞}
    (hcut : ∀ᵐ ω ∂P, ∀ J, levelMin μ t L pr J ω =
      ⨅ w : ℤ, arrival μ t L pr J ω i w + continuation μ t L pr ω i w)
    (hfin : ∀ᵐ ω ∂P, ∀ J, ∃ r : ℝ, levelMin μ t L pr J ω = (r : EReal))
    (hM : ∀ J, eLpNorm (fun ω => (levelMin μ t L pr J ω).toReal) 2 P ≤ M)
    {b T : ℝ} (hb : |b| ≤ T) :
    eLpNorm (fun ω => (dispMin μ t L d pr ω i b).toReal) 2 P ≤
      4 * M + ENNReal.ofReal (T + 2 * |pr.q - deriv (slopeCost μ) t| * d) +
        (2 * pr.m : ℝ≥0∞) *
          ((L + 2 : ℝ≥0∞) * eLpNorm (fun x : ℝ≥0 => (x : ℝ)) 2 F +
            ENNReal.ofReal (|dualSlopeCost μ (deriv (slopeCost μ) t)| * L)) := by
  classical
  let S := telSuffixField L i (-(d : ℤ))
  let C := (pr.q - deriv (slopeCost μ) t) * (d : ℝ)
  let A (J : Cls) (ω : Config 1) := (levelMin μ t L pr J ω).toReal
  let G (ω : Config 1) := |A .A ω| + |A .B ω| + |A .A (S ω)| + |A .B (S ω)| + (T + |C|)
  have hS : MeasurePreserving S P P := tel_measurePreserving_suffixField hP L i _
  obtain ⟨U, _, hU₀, hU, hUn⟩ := mass_dispMin_upper hL μ t d pr i hi hy hy0 hP
  have hG : eLpNorm G 2 P ≤ 4 * M + ENNReal.ofReal (T + |C|) := by
    have habs (J : Cls) : eLpNorm (fun ω => |A J ω|) 2 P ≤ M := by
      simp only [← Real.norm_eq_abs]
      rw [eLpNorm_norm _ (measurable_levelMin μ t L pr J).ereal_toReal.aestronglyMeasurable]
      exact hM J
    have hshift (J : Cls) : eLpNorm ((fun ω => |A J ω|) ∘ S) 2 P ≤ M := by
      simp only [← Real.norm_eq_abs]
      rw [eLpNorm_comp_measurePreserving
        ((measurable_levelMin μ t L pr J).ereal_toReal.norm.aestronglyMeasurable) hS]
      exact habs J
    have ht : 0 ≤ T + |C| := add_nonneg ((abs_nonneg b).trans hb) (abs_nonneg C)
    change eLpNorm (((((fun ω => |A .A ω|) + (fun ω => |A .B ω|)) +
      ((fun ω => |A .A ω|) ∘ S)) + ((fun ω => |A .B ω|) ∘ S)) +
      fun _ => T + |C|) 2 P ≤ _
    exact (eLpNorm_add_le (by norm_num)).trans (add_le_add
      ((eLpNorm_add_le (by norm_num)).trans (add_le_add
        ((eLpNorm_add_le (by norm_num)).trans (add_le_add
          ((eLpNorm_add_le (by norm_num)).trans (add_le_add (habs .A) (habs .B)))
          (hshift .A))) (hshift .B)) |>.trans_eq (by
            rw [show (4 : ℝ≥0∞) = 1 + 1 + 1 + 1 by norm_num]
            simp only [add_mul, one_mul]))
      (by rw [mass_enorm_const, abs_of_nonneg ht]))
  have hdom : ∀ᵐ ω ∂P, |(dispMin μ t L d pr ω i b).toReal| ≤ (G + U) ω := by
    filter_upwards [hcut, hfin, hS.quasiMeasurePreserving.ae hcut,
      hS.quasiMeasurePreserving.ae hfin] with ω hw hf hwS hfS
    have hG₀ : 0 ≤ G ω := by
      have := (abs_nonneg b).trans hb
      dsimp [G]
      positivity
    have hlag (v : Config 1) (hv : ∀ J, ∃ r : ℝ, levelMin μ t L pr J v = (r : EReal))
        (hAv : -G ω + T + |C| ≤ A .A v) (hBv : -G ω + T + |C| ≤ A .B v) :
        ((-G ω + |C| : ℝ) : EReal) ≤ lagMin μ t L pr v b := by
      obtain ⟨a, ha⟩ := hv .A
      obtain ⟨z, hz⟩ := hv .B
      change -G ω + T + |C| ≤ (levelMin μ t L pr .A v).toReal at hAv
      change -G ω + T + |C| ≤ (levelMin μ t L pr .B v).toReal at hBv
      rw [ha, EReal.toReal_coe] at hAv
      rw [hz, EReal.toReal_coe] at hBv
      rw [lagMin, ha, hz, ← EReal.coe_add, le_min_iff, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
      exact ⟨by linarith only [hAv, abs_nonneg b, hb], by linarith only [hBv, neg_abs_le b, hb]⟩
    have hl₀ := hlag ω hf
      (by dsimp only [G]; linarith only [neg_abs_le (A .A ω), abs_nonneg (A .B ω),
        abs_nonneg (A .A (S ω)), abs_nonneg (A .B (S ω))])
      (by dsimp only [G]; linarith only [neg_abs_le (A .B ω), abs_nonneg (A .A ω),
        abs_nonneg (A .A (S ω)), abs_nonneg (A .B (S ω))])
    have hl₁ := hlag (S ω) hfS
      (by dsimp only [G]; linarith only [neg_abs_le (A .A (S ω)), abs_nonneg (A .B (S ω)),
        abs_nonneg (A .A ω), abs_nonneg (A .B ω)])
      (by dsimp only [G]; linarith only [neg_abs_le (A .B (S ω)), abs_nonneg (A .A (S ω)),
        abs_nonneg (A .A ω), abs_nonneg (A .B ω)])
    have hlo : ((-G ω : ℝ) : EReal) ≤ dispMin μ t L d pr ω i b := by
      unfold dispMin
      refine le_iInf fun z => ?_
      unfold labelShift
      split_ifs
      · have hcont : continuation μ t L pr ω i (z - d) =
            continuation μ t L pr (S ω) i z + (C : EReal) := by
          simpa only [C, S, sub_eq_add_neg, Int.cast_neg, mul_neg, neg_neg, Int.cast_natCast] using
            tel_continuation_suffixField μ t (by omega : 1 ≤ L) pr ω i (-(d : ℤ)) z
        have hclass : classMin μ t L pr ω i b z = classMin μ t L pr (S ω) i b z := by
          simp only [classMin, S, tel_arrival_suffixField]
        rw [hcont, hclass, ← add_assoc]
        calc
          ((-G ω : ℝ) : EReal) ≤ ((-G ω + |C| : ℝ) : EReal) + (C : EReal) := by
            rw [← EReal.coe_add, EReal.coe_le_coe_iff]
            linarith only [neg_abs_le C]
          _ ≤ _ := add_le_add_left (hl₁.trans (mass_lagMin_le_cut_cost μ t L pr (S ω) i b z hwS)) _
      · rw [sub_zero]
        exact (EReal.coe_le_coe_iff.mpr (le_add_of_nonneg_right (abs_nonneg C))).trans
          (hl₀.trans (mass_lagMin_le_cut_cost μ t L pr ω i b z hw))
    have hhi := hU ω b
    have hrl := EReal.toReal_le_toReal hlo (EReal.coe_ne_bot _) (ne_top_of_le_ne_top
      (EReal.coe_ne_top _) hhi)
    have hrh := EReal.toReal_le_toReal hhi (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hlo)
      (EReal.coe_ne_top _)
    simp only [EReal.toReal_coe] at hrl hrh
    exact abs_le.mpr ⟨by dsimp; linarith only [hrl, hU₀ ω], by dsimp; linarith only [hrh, hG₀]⟩
  have hmeas := (tel_measurable_dispMin_at_lag μ t L d pr i b).aestronglyMeasurable (μ := P)
  refine ((eLpNorm_mono_ae_real hmeas (hdom.mono fun ω hω => by simpa only [Real.norm_eq_abs] using
    hω)).trans
    ((eLpNorm_add_le (by norm_num)).trans (add_le_add hG hUn))).trans_eq ?_
  have hC : |C| = |pr.q - deriv (slopeCost μ) t| * d := by
    dsimp only [C]
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have hsum : ENNReal.ofReal (T + |C|) + ENNReal.ofReal (|pr.q - deriv (slopeCost μ) t| * d) =
      ENNReal.ofReal (T + 2 * |pr.q - deriv (slopeCost μ) t| * d) := by
    rw [← ENNReal.ofReal_add (add_nonneg ((abs_nonneg b).trans hb) (abs_nonneg C)) (by positivity),
      hC]
    congr 1
    ring
  rw [← hsum]
  ac_rfl


/-- An upper bound for the L² norm of a layer difference at a fixed lag.
The lower bound drops the label constraint and uses the two suffix shifts.
The upper bound uses constant-height strip paths from a zero-price start. -/
theorem mass_dStar_eLpNorm_le {L : ℕ} (hL : 2 ≤ L) (μ : PtNorm 1) (t : ℝ) (d n : ℕ)
    (pr : LayerProblem) (i : ℕ) (hi : i < pr.m)
    {y : ℤ} (hy : y ∈ pr.grp .A) (hy0 : pr.price .A y = 0)
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] {P : Measure (Config 1)} [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) {M : ℝ≥0∞}
    (hcut : ∀ᵐ ω ∂P, ∀ j ≤ pr.m, ∀ J, levelMin μ t L pr J ω =
      ⨅ w : ℤ, arrival μ t L pr J ω j w + continuation μ t L pr ω j w)
    (hcont : ∀ᵐ ω ∂P, ∀ j ≤ pr.m, ∀ w, continuation μ t L pr ω j w ≠ ⊥)
    (hfin : ∀ᵐ ω ∂P, ∀ J, ∃ r : ℝ, levelMin μ t L pr J ω = (r : EReal))
    (hM : ∀ J, eLpNorm (fun ω => (levelMin μ t L pr J ω).toReal) 2 P ≤ M)
    {b T : ℝ} (hb : |b| ≤ T) :
    eLpNorm (fun ω => dStar μ t L d n pr ω i b) 2 (sampleLaw F) ≤
      2 * (4 * M + ENNReal.ofReal (T + 2 * |pr.q - deriv (slopeCost μ) t| * d) +
        (2 * pr.m : ℝ≥0∞) *
          ((L + 2 : ℝ≥0∞) * eLpNorm (fun x : ℝ≥0 => (x : ℝ)) 2 F +
            ENNReal.ofReal (|dualSlopeCost μ (deriv (slopeCost μ) t)| * L))) := by
  have hi₁ := Nat.succ_le_of_lt hi
  let D (j : ℕ) (ω : Config 1) := (dispMin μ t L d pr ω j b).toReal
  let S (ω : RSample) := lagModField μ t L d n pr ω i b
  have hp := measurePreserving_primaryField F hP
  have hs := tel_measurePreserving_lagModField F hP μ t L d n pr i b
  have hm (j : ℕ) : AEStronglyMeasurable (D j) P :=
    (tel_measurable_dispMin_at_lag μ t L d pr j b).aestronglyMeasurable
  have heq : (fun ω => (vMinus μ t L d n pr ω i b).toReal) =ᵐ[sampleLaw F] D i ∘ S := by
    filter_upwards [hs.quasiMeasurePreserving.ae hcont] with ω hω
    exact congrArg EReal.toReal (tel_vMinus_eq_dispMin_mod μ t L d n pr ω hi b (hω i hi.le))
  have hs' : (fun ω => dStar μ t L d n pr ω i b) =ᵐ[sampleLaw F]
      (D (i + 1) ∘ primaryField) + -(D i ∘ S) := by
    filter_upwards [heq] with ω hω
    change D (i + 1) (primaryField ω) - (vMinus μ t L d n pr ω i b).toReal = _
    rw [hω]
    exact sub_eq_add_neg _ _
  rw [eLpNorm_congr_ae hs', two_mul]
  refine (eLpNorm_add_le (by norm_num)).trans (add_le_add ?_ ?_)
  · rw [eLpNorm_comp_measurePreserving (hm _) hp]
    exact mass_dispMin_eLpNorm_le hL μ t d pr _ hi₁ hy hy0 hP
      (hcut.mono fun ω hω => hω _ hi₁) hfin hM hb
  · rw [eLpNorm_neg, eLpNorm_comp_measurePreserving (hm _) hs]
    exact mass_dispMin_eLpNorm_le hL μ t d pr _ hi.le hy hy0 hP
      (hcut.mono fun ω hω => hω i hi.le) hfin hM hb

end FPPCurvature
