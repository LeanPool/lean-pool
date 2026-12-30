/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Approach.Rate.Saving
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.API
import LeanPool.FPPFluctuations.Curvature.Approach.Renew.Walks
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.Algebra.Order.Round
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Independent consecutive trials in whole layers, with common rounding (pl:3879). -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BigOperators

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph CurvatureVariance.Infra.FPP

private theorem rate_indep_restrict {ι : Type*} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} (hP : IsIIDWeights P F)
    (S : ι → Set (Edge 1)) (hS : Pairwise fun i j => Disjoint (S i) (S j)) :
    iIndepFun (fun (i : ι) (ω : Config 1) (e : S i) => ω e.val) P := by
  let edge : (i : ι) × S i → Edge 1 := fun k => k.2
  have hinj : Function.Injective edge := by
    rintro ⟨i, e⟩ ⟨j, f⟩ heq
    have hval : e.val = f.val := heq
    have hij : i = j := by
      by_contra hne
      exact Set.disjoint_left.mp (hS hne) e.property (hval ▸ f.property)
    subst j
    exact congrArg (Sigma.mk i) (Subtype.ext hval)
  have hflat : Measurable (fun ω : Config 1 => fun k => ω (edge k)) :=
    measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have hmeas (i : ι) : Measurable (fun (ω : Config 1) (e : S i) => ω e.val) :=
    measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  rw [IsIIDWeights.eq_infinitePi hP, iIndepFun_iff_map_fun_eq_infinitePi_map hmeas]
  change (Measure.infinitePi fun _ : Edge 1 => F).map
    ((MeasurableEquiv.piCurry (fun (i : ι) (_ : S i) => ℝ≥0)) ∘ (fun ω k => ω (edge k))) =
    Measure.infinitePi (fun i => (Measure.infinitePi fun _ : Edge 1 => F).map
      (fun ω (e : S i) => ω e.val))
  rw [← Measure.map_map (MeasurableEquiv.measurable _) hflat,
    Measure.map_infinitePi_infinitePi_of_inj hinj,
    Measure.infinitePi_map_piCurry (fun (i : ι) (_ : S i) => F)]
  congr 1
  funext i
  exact (Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : Edge 1 => F) (f := fun e : S i => e.val) Subtype.val_injective).symm

private noncomputable def rate_extend (S : Set (Edge 1)) (x : S → ℝ≥0) : Config 1 := by
  classical
  exact fun e => if he : e ∈ S then x ⟨e, he⟩ else 0

private theorem rate_measurable_extend (S : Set (Edge 1)) : Measurable (rate_extend S) := by
  classical
  apply measurable_pi_iff.mpr
  intro e
  by_cases he : e ∈ S
  · simpa only [rate_extend, dite_eq_left he] using (measurable_pi_apply (⟨e, he⟩ : S))
  · simpa only [rate_extend, dite_eq_right he] using
      (measurable_const : Measurable (fun _ : S → ℝ≥0 => (0 : ℝ≥0)))

private theorem rate_reducedCost_congr {μ : PtNorm 1} {t : ℝ} {L : ℕ} {a b : ℤ}
    {ω ω' : Config 1} {x y : Vertex 1} (p : (latticeGraph 1).Walk x y)
    (hp : IsLayeredWalk L a b p) (h : ∀ e : Edge 1, a ≤ layerOf L e → layerOf L e < b → ω e =
      ω' e) :
    reducedCost μ t (deriv (slopeCost μ) t) ω p =
      reducedCost μ t (deriv (slopeCost μ) t) ω' p := by
  unfold reducedCost
  congr 2
  apply walkCost_congr
  intro e he
  rw [Walk.edges_eq_map_darts] at he
  obtain ⟨d, hd, heq⟩ := List.mem_map.mp he
  have he' : (⟨d.edge, d.edge_mem⟩ : Edge 1) = e := Subtype.ext heq
  subst e
  exact h _ (hp.1 _ hd).2.1 (hp.1 _ hd).2.2

private def rate_trial (μ : PtNorm 1) (t : ℝ) (L : ℕ) (i j : ℤ) (x y : Vertex 1)
    (R : Set (Vertex 1)) (A : ℝ) : Set (Config 1) :=
  {ω | ∃ p : (latticeGraph 1).Walk x y, IsSegmentIn L i j R p ∧
    reducedCost μ t (deriv (slopeCost μ) t) ω p ≤ -A}

private theorem rate_measurable_trial (μ : PtNorm 1) (t : ℝ) (L : ℕ) (i j : ℤ) (x y : Vertex 1)
    (R : Set (Vertex 1)) (A : ℝ) : MeasurableSet (rate_trial μ t L i j x y R A) := by
  unfold rate_trial
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun p => (MeasurableSet.const _).inter
    (measurableSet_le ((measurable_walkCost p).coe_nnreal_real.sub_const _) measurable_const)

private theorem rate_indep_trials {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} (hP : IsIIDWeights P F) (μ : PtNorm 1)
    (t : ℝ) (L q : ℕ) (c : ℕ → ℤ) (hc : Monotone c) (x : ℕ → Vertex 1)
    (R : Set (Vertex 1)) (A : ℝ) :
    let E := fun i : Fin q => rate_trial μ t L (c i) (c ((i : ℕ) + 1)) (x i) (x ((i : ℕ) + 1)) R A
    P (⋂ i, E i) = ∏ i, P (E i) := by
  dsimp only
  let S (i : Fin q) : Set (Edge 1) := {e | c i ≤ layerOf L e ∧ layerOf L e < c ((i : ℕ) + 1)}
  have hS : Pairwise fun i j => Disjoint (S i) (S j) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro e hi hj
    have hi' : c i ≤ layerOf L e ∧ layerOf L e < c ((i : ℕ) + 1) := hi
    have hj' : c j ≤ layerOf L e ∧ layerOf L e < c ((j : ℕ) + 1) := hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact (not_le_of_gt hi'.2) ((hc (show (i : ℕ) + 1 ≤ j from h)).trans hj'.1)
    · exact (not_le_of_gt hj'.2) ((hc (show (j : ℕ) + 1 ≤ i from h)).trans hi'.1)
  apply (rate_indep_restrict hP S hS).meas_iInter
  intro i
  let E := rate_trial μ t L (c i) (c ((i : ℕ) + 1)) (x i) (x ((i : ℕ) + 1)) R A
  change MeasurableSet[MeasurableSpace.comap (fun (ω : Config 1) (e : S i) => ω e.val) _] E
  refine ⟨rate_extend (S i) ⁻¹' E, (rate_measurable_trial ..).preimage (rate_measurable_extend _),
    ?_⟩
  ext ω
  have he {e : Edge 1} (hlo : c i ≤ layerOf L e) (hhi : layerOf L e < c ((i : ℕ) + 1)) :
      rate_extend (S i) (fun d => ω d.val) e = ω e := by
    classical
    exact dite_eq_left (show e ∈ S i from ⟨hlo, hhi⟩)
  change rate_extend (S i) (fun d => ω d.val) ∈ E ↔ ω ∈ E
  constructor
  · rintro ⟨p, hp, hcost⟩
    exact ⟨p, hp, rate_reducedCost_congr p hp.1 (fun _ => he) ▸ hcost⟩
  · rintro ⟨p, hp, hcost⟩
    exact ⟨p, hp, (rate_reducedCost_congr p hp.1 (fun _ => he)).symm ▸ hcost⟩

private theorem rate_glue_trials (μ : PtNorm 1) (t : ℝ) (L : ℕ) (c : ℕ → ℤ)
    (hc : Monotone c) (x : ℕ → Vertex 1) (R : Set (Vertex 1)) (A : ℝ) (ω : Config 1)
    (hx : x 0 ∈ R) {n : ℕ}
    (htr : ∀ i < n, ω ∈ rate_trial μ t L (c i) (c (i + 1)) (x i) (x (i + 1)) R A) :
    ω ∈ rate_trial μ t L (c 0) (c n) (x 0) (x n) R (n * A) := by
  induction n with
  | zero =>
    refine ⟨Walk.nil, ⟨by simp [IsLayeredWalk], ?_⟩, ?_⟩
    · intro z hz
      simpa only [Walk.support_nil, List.mem_singleton.mp hz] using hx
    · simp [reducedCost, tangentLine, walkCost]
  | succ n ih =>
    obtain ⟨p, hp, hpc⟩ := ih (fun i hi => htr i (Nat.lt_succ_of_lt hi))
    obtain ⟨q, hq, hqc⟩ := htr n (Nat.lt_succ_self n)
    refine ⟨p.append q, ⟨IsLayeredWalk.append (hc (Nat.zero_le n)) (hc (Nat.le_succ n)) hp.1 hq.1,
      ?_⟩, ?_⟩
    · intro z hz
      exact ((Walk.mem_support_append_iff _ _).mp hz).elim (hp.2 z) (hq.2 z)
    · rw [reducedCost_append, Nat.cast_add, Nat.cast_one, add_mul, one_mul, neg_add]
      exact add_le_add hpc hqc

/-- Concatenating independent trials at consecutive cut intervals yields a saving
proportional to the number of trials. -/
theorem measure_segmentSavingEvent_band_lower {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} (hP : IsIIDWeights P F) (μ : PtNorm 1)
    (t : ℝ) {L ρ m q : ℕ} (hL : 1 ≤ L) (κ y : ℤ) (C A ε : ℝ)
    (hW : C ≤ scaleW μ ((ρ : ℝ) * L) t) (hW₀ : 0 ≤ scaleW μ ((ρ : ℝ) * L) t)
    (htrial : ∀ (i : ℤ) (h : ℝ) (y₀ y₁ : ℤ), |lineOffset t h (cutSite L i y₀)| ≤ 1 →
      |lineOffset t h (cutSite L (i + m) y₁)| ≤ 1 →
      ENNReal.ofReal ε ≤ P {ω | ∃ p : (latticeGraph 1).Walk (cutSite L i y₀) (cutSite L (i + m) y₁),
        IsLayeredWalk L i (i + m) p ∧ reducedCost μ t (deriv (slopeCost μ) t) ω p ≤ -A ∧
        ∀ v ∈ p.support, |lineOffset t h v| ≤ C}) :
    (ENNReal.ofReal ε) ^ q ≤ P (segmentSavingEvent μ t L κ (κ + (q * m : ℕ))
      (bandRegion μ t L ρ (q * m) κ y 1) (q * A)) := by
  let c (i : ℕ) : ℤ := κ + i * (m : ℤ)
  let z := cutSite L κ y
  let h := lineOffset t 0 z
  let Y (i : ℕ) : ℤ := round (h + t * (c i * (L : ℤ) : ℤ))
  let x (i : ℕ) := cutSite L (c i) (Y i)
  let R := bandRegion μ t L ρ (q * m) κ y 1
  have hc : Monotone c := by
    intro i j hij
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hij) (Int.natCast_nonneg
    m))
  have hc₀ : c 0 = κ := by simp only [c, Nat.cast_zero, zero_mul, add_zero]
  have hcq : c q = κ + (q * m : ℕ) := by simp only [c, Nat.cast_mul]
  have hcStep (i : ℕ) : c (i + 1) = c i + m := by push_cast [c]; ring
  have hx₀ : x 0 = z := by
    have he : h + t * (c 0 * (L : ℤ) : ℤ) = (y : ℝ) := by
      rw [hc₀]
      change (y : ℝ) - 0 - t * ↑(κ * (L : ℤ)) + t * ↑(κ * (L : ℤ)) = y
      ring
    dsimp only [x, Y, z]
    rw [he, round_intCast, hc₀]
  have hz : x 0 ∈ R := by
    rw [hx₀]
    refine ⟨le_rfl, ?_, ?_⟩
    · change κ * (L : ℤ) ≤ (κ + ((q * m : ℕ) : ℤ)) * L
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Int.natCast_nonneg _))
        (Int.natCast_nonneg _)
    · change |lineOffset t 0 (z - z)| ≤ _
      simpa only [sub_self, lineOffset, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Int.cast_zero,
        sub_zero, mul_zero, abs_zero, one_mul] using hW₀
  have hy (i : ℕ) : |lineOffset t h (x i)| ≤ 1 := by
    have hr := abs_sub_round (h + t * ↑(c i * (L : ℤ)))
    change |(Y i : ℝ) - h - t * ↑(c i * (L : ℤ))| ≤ 1
    rw [← sub_add_eq_sub_sub, abs_sub_comm]
    exact hr.trans (by norm_num)
  let E (i : Fin q) := rate_trial μ t L (c i) (c ((i : ℕ) + 1)) (x i) (x ((i : ℕ) + 1)) R A
  have hE (i : Fin q) : ENNReal.ofReal ε ≤ P (E i) := by
    have he := htrial (c i) h (Y i) (Y ((i : ℕ) + 1)) (hy i)
      (by rw [← hcStep i]; exact hy ((i : ℕ) + 1))
    rw [← hcStep i] at he
    apply he.trans (measure_mono ?_)
    rintro ω ⟨p, hp, hpc, hr⟩
    refine ⟨p, ⟨hp, fun w hw => ?_⟩, hpc⟩
    have hcols := renew_support_columns hL p hp
      ⟨le_rfl, mul_le_mul_of_nonneg_right (hc (Nat.le_succ _)) (Int.natCast_nonneg _)⟩ w hw
    have hleft := mul_le_mul_of_nonneg_right (hc (Nat.zero_le (i : ℕ))) (Int.natCast_nonneg L)
    have hright := mul_le_mul_of_nonneg_right (hc (Nat.succ_le_of_lt i.isLt)) (Int.natCast_nonneg L)
    rw [hc₀] at hleft
    rw [hcq] at hright
    refine ⟨hleft.trans hcols.1, hcols.2.trans hright, ?_⟩
    change |lineOffset t 0 (w - z)| ≤ 1 * scaleW μ ((ρ : ℝ) * L) t
    rw [one_mul, ← lineOffset_sub t 0 z w]
    have heq : lineOffset t h w = lineOffset t 0 w - lineOffset t 0 z := by
      simp only [lineOffset, h, sub_zero]
      ring
    rw [← heq]
    exact (hr w hw).trans hW
  calc (ENNReal.ofReal ε) ^ q
    _ = ∏ _i : Fin q, ENNReal.ofReal ε := by simp only [Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
    _ ≤ ∏ i, P (E i) := Finset.prod_le_prod fun i _ => hE i
    _ = P (⋂ i, E i) := (rate_indep_trials hP μ t L q c hc x R A).symm
    _ ≤ _ := by
      apply measure_mono
      intro ω hω
      obtain ⟨p, hp, hcost⟩ := rate_glue_trials μ t L c hc x R A ω hz
        (fun i hi => mem_iInter.mp hω (⟨i, hi⟩ : Fin q))
      rw [hc₀, hcq] at hp
      exact ⟨x 0, x q, p, hp, le_neg.mpr hcost⟩

end FPPCurvature
