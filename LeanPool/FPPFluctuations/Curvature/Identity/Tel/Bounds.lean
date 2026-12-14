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
import LeanPool.FPPFluctuations.Curvature.Identity.Tel.Continuation
import LeanPool.FPPFluctuations.Curvature.Identity.Tel.LayerLaw
import LeanPool.FPPFluctuations.Curvature.Identity.Tel.Measurable
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import LeanPool.FPPFluctuations.Lattice.Strip.Geometry
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.Tactic.Linarith

/-! Bounds and the deterministic substitution formula for the displaced minimum
(pl:3385, 3435–3438). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice CurvatureVariance.Infra.FPP

private theorem tel_layerKernel_const_height {L : ℕ} (hL : 2 ≤ L)
    (μ : PtNorm 1) (t : ℝ) (i y : ℤ) :
    ∃ B : Config 1 → ℝ,
      (∀ ω, layerKernel μ t L i ω y y ≤ (B ω : EReal)) ∧
      ∀ (F : Measure ℝ≥0) (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F →
        Integrable (fun x : ℝ≥0 => (x : ℝ)) F → Integrable B P := by
  let u := cutSite L i y
  let v := cutSite L (i + 1) y
  have he : (i + 1) * (L : ℤ) = i * L + L := by rw [add_mul, one_mul]
  have hw : i * (L : ℤ) + 2 ≤ (i + 1) * L := by omega
  have hu : InStrip (i * L) ((i + 1) * L) u := ⟨le_rfl, by change i * (L : ℤ) ≤ _; omega⟩
  have hv : InStrip (i * L) ((i + 1) * L) v := ⟨by change _ ≤ (i + 1) * (L : ℤ); omega, le_rfl⟩
  obtain ⟨γ, hγ, _, _⟩ := exists_isStripWalk_isPath_length_le hw hu hv
  refine ⟨fun ω => (walkCost ω γ : ℝ) - kernelPrice μ t (vtx L (y - y)), ?_, ?_⟩
  · intro ω
    rw [layerKernel, layeredTime_succ (by omega), EReal.coe_sub]
    simp only [sub_eq_add_neg]
    exact add_le_add_left
      (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (stripTime_le_walkCost _ _ ω γ hγ)) _
  · intro F P _ hP hF
    exact (IsIIDWeights.integrable_walkCost hP γ hF).sub (integrable_const _)

private theorem tel_arrival_upper {L : ℕ} (hL : 2 ≤ L) (μ : PtNorm 1) (t : ℝ)
    (pr : LayerProblem) (J : Cls) {y : ℤ} (hy : y ∈ pr.grp J) (i : ℕ) :
    ∃ B : Config 1 → ℝ, (∀ ω, arrival μ t L pr J ω i y ≤ (B ω : EReal)) ∧
      ∀ (F : Measure ℝ≥0) (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F →
        Integrable (fun x : ℝ≥0 => (x : ℝ)) F → Integrable B P := by
  induction i with
  | zero =>
    exact ⟨fun _ => pr.price J y + (pr.q - deriv (slopeCost μ) t) * y,
      fun ω => by simp only [arrival, ite_eq_left hy, le_refl],
      fun _ _ _ _ _ => integrable_const _⟩
  | succ i ih =>
    obtain ⟨A, hA, hiA⟩ := ih
    obtain ⟨K, hK, hiK⟩ := tel_layerKernel_const_height hL μ t i y
    refine ⟨fun ω => A ω + K ω, fun ω => ?_, fun F P _ hP hF => (hiA F P hP hF).add (hiK F P hP hF)⟩
    rw [EReal.coe_add, arrival]
    exact (iInf_le _ y).trans (add_le_add (hA ω) (hK ω))

private theorem tel_contFromEnd_upper {L : ℕ} (hL : 2 ≤ L) (μ : PtNorm 1) (t : ℝ)
    (pr : LayerProblem) (y : ℤ) (k : ℕ) :
    ∃ B : Config 1 → ℝ, (∀ ω, contFromEnd μ t L pr ω k y ≤ (B ω : EReal)) ∧
      ∀ (F : Measure ℝ≥0) (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F →
        Integrable (fun x : ℝ≥0 => (x : ℝ)) F → Integrable B P := by
  induction k with
  | zero =>
    exact ⟨fun _ => _, fun ω => le_rfl, fun _ _ _ _ _ => integrable_const _⟩
  | succ k ih =>
    obtain ⟨A, hA, hiA⟩ := ih
    obtain ⟨K, hK, hiK⟩ := tel_layerKernel_const_height hL μ t ((pr.m : ℤ) - (k + 1)) y
    refine ⟨fun ω => K ω + A ω, fun ω => ?_, fun F P _ hP hF => (hiK F P hP hF).add (hiA F P hP hF)⟩
    rw [EReal.coe_add, contFromEnd]
    exact (iInf_le _ y).trans (add_le_add (hK ω) (hA ω))

private theorem tel_dispMin_upper {L : ℕ} (hL : 2 ≤ L) (μ : PtNorm 1) (t : ℝ) (d : ℕ)
    (pr : LayerProblem) (hA : (pr.grp .A).Nonempty) (i : ℕ) :
    ∃ B : Config 1 → ℝ, (∀ ω b, dispMin μ t L d pr ω i b ≤ (B ω : EReal)) ∧
      ∀ (F : Measure ℝ≥0) (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F →
        Integrable (fun x : ℝ≥0 => (x : ℝ)) F → Integrable B P := by
  classical
  obtain ⟨y, hy⟩ := hA
  obtain ⟨A, hA, hiA⟩ := tel_arrival_upper hL μ t pr .A hy i
  obtain ⟨V, hV, hiV⟩ := tel_contFromEnd_upper hL μ t pr y (pr.m - i)
  obtain ⟨W, hW, hiW⟩ := tel_contFromEnd_upper hL μ t pr (y - d) (pr.m - i)
  refine ⟨fun ω => A ω + max (V ω) (W ω), fun ω b => ?_,
    fun F P _ hP hF => (hiA F P hP hF).add ((hiV F P hP hF).sup (hiW F P hP hF))⟩
  unfold dispMin
  rw [EReal.coe_add]
  refine (iInf_le _ y).trans (add_le_add ((min_le_left _ _).trans (hA ω)) ?_)
  unfold labelShift
  split_ifs
  · exact (hW ω).trans (EReal.coe_le_coe_iff.mpr (le_max_right _ _))
  · rw [sub_zero]
    exact (hV ω).trans (EReal.coe_le_coe_iff.mpr (le_max_left _ _))

/-- The gap-dependent layer change gives the displaced minimum in the new field,
whenever its continuation array at this cut is bounded below. -/
theorem tel_vMinus_eq_dispMin_mod (μ : PtNorm 1) (t : ℝ) (L d n : ℕ) (pr : LayerProblem)
    (ω : RSample) {i : ℕ} (hi : i < pr.m) (b : ℝ)
    (hfin : ∀ y, continuation μ t L pr (lagModField μ t L d n pr ω i b) i y ≠ ⊥) :
    vMinus μ t L d n pr ω i b =
      dispMin μ t L d pr (lagModField μ t L d n pr ω i b) i b := by
  let ω' := lagModField μ t L d n pr ω i b
  let ω₀ := primaryField ω
  have hω (e : Edge 1) (he : ¬ InLayer L i e) : ω' e = ω₀ e :=
    modLayer_apply_of_not_inLayer _ _ he
  have ha (J : Cls) (y : ℤ) : arrival μ t L pr J ω' i y = arrival μ t L pr J ω₀ i y :=
    tel_arrival_congr μ t L pr i (fun e _ _ he => hω e fun hn => (ne_of_lt he) hn.2) J y
  have hs (y : ℤ) : labelShift μ t L d pr ω' i b y = labelShift μ t L d pr ω₀ i b y := by
    classical
    unfold labelShift LabelOne
    simp only [ha]
    split_ifs <;> rfl
  have hc (w : ℤ) :
      continuation μ t L pr ω₀ (i + 1) w = continuation μ t L pr ω' (i + 1) w :=
    (tel_continuation_congr μ t L pr (i + 1)
      (fun e _ hlo _ => hω e fun hn => by have he := hn.2; omega) w).symm
  change vMinus μ t L d n pr ω i b = dispMin μ t L d pr ω' i b
  unfold vMinus dispMin
  congr 1
  funext y
  rw [classMin, classMin, ha, ha, hs]
  change ∀ w : ℤ, continuation μ t L pr (primaryField ω) (i + 1) w =
    continuation μ t L pr ω' (i + 1) w at hc
  simp_rw [hc, add_assoc]
  let z := y - labelShift μ t L d pr ω₀ i b y
  change (⨅ w : ℤ, _ + (layerKernel μ t L i ω' z w + continuation μ t L pr ω' (i + 1) w)) =
    _ + continuation μ t L pr ω' i z
  have hf := hfin z
  change continuation μ t L pr ω' i z ≠ ⊥ at hf
  rw [tel_continuation_step μ t L pr ω' hi z] at hf ⊢
  simp_rw [add_comm (min _ _)]
  exact (tel_iInf_add _ _ (fun _ => hf)).symm

private theorem tel_lagMin_le_cut_cost (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem)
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

/-- First-moment domination on the lag window for a displaced minimum. The
lower bound uses both fields corresponding to the two possible shifts. -/
theorem tel_dispMin_dominated (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (hF : Integrable (fun x : ℝ≥0 => (x : ℝ)) F)
    (μ : PtNorm 1) (t : ℝ) {L : ℕ} (hL : 2 ≤ L) (d : ℕ)
    (pr : LayerProblem) (hA : (pr.grp .A).Nonempty) (i : ℕ) (B : ℝ)
    (hcut : ∀ᵐ ω ∂P, ∀ J, levelMin μ t L pr J ω =
      ⨅ w : ℤ, arrival μ t L pr J ω i w + continuation μ t L pr ω i w)
    (hfin : ∀ᵐ ω ∂P, ∀ J, ∃ r : ℝ, levelMin μ t L pr J ω = (r : EReal))
    (hI : ∀ J, Integrable (fun ω => (levelMin μ t L pr J ω).toReal) P) :
    ∃ G : Config 1 → ℝ, Integrable G P ∧ ∀ᵐ ω ∂P, ∀ b, |b| ≤ B →
      dispMin μ t L d pr ω i b ≠ ⊥ ∧ dispMin μ t L d pr ω i b ≠ ⊤ ∧
        |(dispMin μ t L d pr ω i b).toReal| ≤ G ω := by
  classical
  let T := telSuffixField L i (-(d : ℤ))
  let C := (pr.q - deriv (slopeCost μ) t) * (d : ℝ)
  let A (J : Cls) (ω : Config 1) := (levelMin μ t L pr J ω).toReal
  let G₀ (ω : Config 1) := |A .A ω| + |A .B ω| + |A .A (T ω)| + |A .B (T ω)| + B + |C|
  have hT : MeasurePreserving T P P := tel_measurePreserving_suffixField hP L i _
  obtain ⟨U, hU, hIU⟩ := tel_dispMin_upper hL μ t d pr hA i
  have hG₀ : Integrable G₀ P :=
    (((((hI .A).abs.add (hI .B).abs).add (hT.integrable_comp_of_integrable (hI .A).abs)).add
      (hT.integrable_comp_of_integrable (hI .B).abs)).add (integrable_const B)).add
      (integrable_const |C|)
  refine ⟨fun ω => G₀ ω + |U ω|, hG₀.add (hIU F P hP hF).abs, ?_⟩
  filter_upwards [hcut, hfin, hT.quasiMeasurePreserving.ae hcut,
    hT.quasiMeasurePreserving.ae hfin] with ω hw hf hwT hfT b hb
  have hG : 0 ≤ G₀ ω := by
    have hB := (abs_nonneg b).trans hb
    dsimp only [G₀]
    positivity
  have hlag (v : Config 1) (hv : ∀ J, ∃ r : ℝ, levelMin μ t L pr J v = (r : EReal))
      (hAv : -G₀ ω + B + |C| ≤ A .A v) (hBv : -G₀ ω + B + |C| ≤ A .B v) :
      ((-G₀ ω + |C| : ℝ) : EReal) ≤ lagMin μ t L pr v b := by
    obtain ⟨a, ha⟩ := hv .A
    obtain ⟨z, hz⟩ := hv .B
    have hab := neg_abs_le b
    change -G₀ ω + B + |C| ≤ (levelMin μ t L pr .A v).toReal at hAv
    change -G₀ ω + B + |C| ≤ (levelMin μ t L pr .B v).toReal at hBv
    rw [ha, EReal.toReal_coe] at hAv
    rw [hz, EReal.toReal_coe] at hBv
    rw [lagMin, ha, hz, ← EReal.coe_add, le_min_iff, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    exact ⟨by linarith only [hAv, abs_nonneg b, hb], by linarith only [hBv, hab, hb]⟩
  have hl₀ := hlag ω hf
    (by dsimp only [G₀]; linarith only [neg_abs_le (A .A ω), abs_nonneg (A .B ω),
      abs_nonneg (A .A (T ω)), abs_nonneg (A .B (T ω))])
    (by dsimp only [G₀]; linarith only [neg_abs_le (A .B ω), abs_nonneg (A .A ω),
      abs_nonneg (A .A (T ω)), abs_nonneg (A .B (T ω))])
  have hl₁ := hlag (T ω) hfT
    (by dsimp only [G₀]; linarith only [neg_abs_le (A .A (T ω)), abs_nonneg (A .B (T ω)),
      abs_nonneg (A .A ω), abs_nonneg (A .B ω)])
    (by dsimp only [G₀]; linarith only [neg_abs_le (A .B (T ω)), abs_nonneg (A .A (T ω)),
      abs_nonneg (A .A ω), abs_nonneg (A .B ω)])
  have hlo : ((-G₀ ω : ℝ) : EReal) ≤ dispMin μ t L d pr ω i b := by
    unfold dispMin
    refine le_iInf fun y => ?_
    unfold labelShift
    split_ifs
    · have hcont : continuation μ t L pr ω i (y - d) =
          continuation μ t L pr (T ω) i y + (C : EReal) := by
        simpa only [C, T, sub_eq_add_neg, Int.cast_neg, mul_neg, neg_neg, Int.cast_natCast] using
          tel_continuation_suffixField μ t (by omega : 1 ≤ L) pr ω i (-(d : ℤ)) y
      have hclass : classMin μ t L pr ω i b y = classMin μ t L pr (T ω) i b y := by
        simp only [classMin, T, tel_arrival_suffixField]
      rw [hcont, hclass, ← add_assoc]
      calc
        ((-G₀ ω : ℝ) : EReal) ≤ ((-G₀ ω + |C| : ℝ) : EReal) + (C : EReal) := by
          rw [← EReal.coe_add, EReal.coe_le_coe_iff]
          linarith only [neg_abs_le C]
        _ ≤ _ := add_le_add_left (hl₁.trans (tel_lagMin_le_cut_cost μ t L pr (T ω) i b y hwT)) _
    · rw [sub_zero]
      exact (EReal.coe_le_coe_iff.mpr (le_add_of_nonneg_right (abs_nonneg C))).trans
        (hl₀.trans (tel_lagMin_le_cut_cost μ t L pr ω i b y hw))
  have hhi := hU ω b
  have hbot := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hlo
  have htop : dispMin μ t L d pr ω i b ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hhi
  have hrl := EReal.toReal_le_toReal hlo (EReal.coe_ne_bot _) htop
  have hrh := EReal.toReal_le_toReal hhi hbot (EReal.coe_ne_top _)
  simp only [EReal.toReal_coe] at hrl hrh
  exact ⟨hbot, htop, abs_le.mpr ⟨by linarith only [hrl, abs_nonneg (U ω)],
    by linarith only [hrh, le_abs_self (U ω), hG]⟩⟩

end FPPCurvature
