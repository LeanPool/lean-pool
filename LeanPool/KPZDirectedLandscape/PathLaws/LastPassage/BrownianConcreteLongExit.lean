/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianConcreteWrongExit
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianLongExitMoment
import LeanPool.KPZDirectedLandscape.PathLaws.Markov.DeterministicStop
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! # Long horizontal exits in the Brownian rectangle

Brownian tail route, Step 4, on the literal rectangle of `eq:BDPstatcoupling`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace PathLaws.DL

/-- The literal horizontal supremum over weak tuples whose first jump is at
least `p`, including ties and both time endpoints (Brownian tail route, Step 4;
`eq:BDPstatcoupling`). -/
noncomputable def rectangleHorizontalLateValue (n : ℕ+) (a : ℝ) (p T : ℝ≥0)
    (_hpT : p ≤ T) (g : Fin (n.val + 1) → C(ℝ≥0, ℝ)) : ℝ :=
  sSup (Set.range fun γ : {γ : jumpSimplex n.val (horizontalInterval T (NNReal.coe_nonneg T)) //
    (p : ℝ) ≤ γ.val 0} =>
    pathLength (rateOneHorizontalProfiles n (rectangleDriftInputs n a g))
      (horizontalInterval T (NNReal.coe_nonneg T)) γ.val)

private noncomputable def cutTuple (n : ℕ+) (p T : ℝ≥0) (hpT : p ≤ T) :
    {γ : jumpSimplex n.val (horizontalInterval T (NNReal.coe_nonneg T)) // (p : ℝ) ≤ γ.val 0} ≃
      jumpSimplex n.val (horizontalInterval (T - p : ℝ≥0) (NNReal.coe_nonneg (T - p))) where
  toFun γ := ⟨fun i => γ.val.val i - p, by
    have hp (i) : (p : ℝ) ≤ γ.val.val i :=
      γ.property.trans (γ.val.property.2 (Fin.zero_le i))
    refine ⟨⟨fun i => sub_nonneg.mpr (hp i), ?_⟩, ?_⟩
    · intro i
      change γ.val.val i - (p : ℝ) ≤ ((T - p : ℝ≥0) : ℝ)
      rw [NNReal.coe_sub hpT]
      exact sub_le_sub_right (γ.val.property.1.2 i) _
    · exact fun i j hij => sub_le_sub_right (γ.val.property.2 hij) _⟩
  invFun γ := ⟨⟨fun i => (p : ℝ) + γ.val i, by
    refine ⟨⟨fun i => add_nonneg (NNReal.coe_nonneg p) (γ.property.1.1 i), ?_⟩, ?_⟩
    · intro i
      have hi := γ.property.1.2 i
      change γ.val i ≤ ((T - p : ℝ≥0) : ℝ) at hi
      have hi' : γ.val i ≤ (T : ℝ) - p := by
        simpa only [NNReal.coe_sub hpT] using hi
      change (p : ℝ) + γ.val i ≤ (T : ℝ)
      linarith only [hi']
    · exact fun i j hij => add_le_add_right (γ.property.2 hij) _⟩,
    le_add_of_nonneg_right (γ.property.1.1 0)⟩
  left_inv γ := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    dsimp only
    ring
  right_inv γ := by
    apply Subtype.ext
    funext i
    exact add_sub_cancel_left _ _

private theorem endpoints_cut (n : ℕ+) (p T : ℝ≥0) (hpT : p ≤ T)
    (γ : {γ : jumpSimplex n.val (horizontalInterval T (NNReal.coe_nonneg T)) // (p : ℝ) ≤ γ.val 0})
    (j : Fin (n.val + 2)) (hj : j ≠ 0) :
    Simplex.withEndpoints n.val 0 (T : ℝ) γ.val.val j =
      (p : ℝ) + Simplex.withEndpoints n.val 0 ((T - p : ℝ≥0) : ℝ)
        (cutTuple n p T hpT γ).val j := by
  refine Fin.cases (fun h => (h rfl).elim) (fun i _ => ?_) j hj
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_last,
      NNReal.coe_sub hpT]
    ring
  · simp only [Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_castSucc,
      cutTuple, Equiv.coe_fn_mk]
    ring

private theorem endpoint_nonneg {k : ℕ} (T : ℝ≥0)
    (γ : jumpSimplex k (horizontalInterval T (NNReal.coe_nonneg T))) (j : Fin (k + 2)) :
    0 ≤ Simplex.withEndpoints k 0 (T : ℝ) γ.val j := by
  refine Fin.cases ?_ (fun i => ?_) j
  · exact le_rfl
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa only [Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_last] using (NNReal.coe_nonneg T)
    · simpa only [Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_castSucc,
        horizontalInterval] using γ.property.1.1 i

private theorem horizontal_profile (n : ℕ+) (a : ℝ)
    (g : Fin (n.val + 1) → C(ℝ≥0, ℝ)) (i : Fin (n.val + 1))
    (t : ℝ) (ht : 0 ≤ t) :
    rateOneHorizontalProfiles n (rectangleDriftInputs n a g) i t =
      g i (Real.toNNReal t) + if i = 0 then a * t else 0 := by
  simp only [rateOneHorizontalProfiles, rectangleDriftInputs, ContinuousMap.add_apply,
    ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  split_ifs <;> simp only [ContinuousMap.coe_mk, ContinuousMap.zero_apply,
    ContinuousMap.id_apply, Real.coe_toNNReal _ ht] <;> ring

private theorem length_cut (n : ℕ+) (a : ℝ) (p T : ℝ≥0) (hpT : p ≤ T)
    (g : Fin (n.val + 1) → C(ℝ≥0, ℝ))
    (γ : {γ : jumpSimplex n.val (horizontalInterval T (NNReal.coe_nonneg T)) // (p : ℝ) ≤ γ.val 0})
      :
    pathLength (rateOneHorizontalProfiles n (rectangleDriftInputs n a g))
        (horizontalInterval T (NNReal.coe_nonneg T)) γ.val =
      (g 0 p - g 0 0 + a * (p : ℝ)) +
        pathLength (rateOneHorizontalProfiles n (rectangleDriftInputs n a
          (fun i => brownianIncrementPath p (g i))))
          (horizontalInterval (T - p : ℝ≥0) (NNReal.coe_nonneg (T - p))) (cutTuple n p T hpT γ)
            := by
  -- All noninitial endpoints translate by p. Offsets cancel within each row.
  let δ := cutTuple n p T hpT γ
  have hp (i : Fin (n.val + 1)) (t : ℝ) (ht : 0 ≤ t) :
      rateOneHorizontalProfiles n (rectangleDriftInputs n a g) i ((p : ℝ) + t) =
        rateOneHorizontalProfiles n (rectangleDriftInputs n a
          (fun i => brownianIncrementPath p (g i))) i t +
          (g i p + if i = 0 then a * (p : ℝ) else 0) := by
    rw [horizontal_profile n a g i _ (add_nonneg (NNReal.coe_nonneg p) ht),
      horizontal_profile n a (fun i => brownianIncrementPath p (g i)) i t ht]
    have he : Real.toNNReal ((p : ℝ) + t) = p + Real.toNNReal t := by
      apply NNReal.eq
      simp only [NNReal.coe_add, Real.coe_toNNReal _ ht,
        Real.coe_toNNReal _ (add_nonneg (NNReal.coe_nonneg p) ht)]
    simp only [brownianIncrementPath, ContinuousMap.coe_mk, he]
    split_ifs <;> ring
  have hr (j : Fin (n.val + 1)) :
      (rateOneHorizontalProfiles n (rectangleDriftInputs n a g) j
        (Simplex.withEndpoints n.val 0 (T : ℝ) γ.val.val j.succ) -
      rateOneHorizontalProfiles n (rectangleDriftInputs n a g) j
        (Simplex.withEndpoints n.val 0 (T : ℝ) γ.val.val j.castSucc)) =
      (rateOneHorizontalProfiles n (rectangleDriftInputs n a
        (fun i => brownianIncrementPath p (g i))) j
        (Simplex.withEndpoints n.val 0 ((T - p : ℝ≥0) : ℝ) δ.val j.succ) -
      rateOneHorizontalProfiles n (rectangleDriftInputs n a
        (fun i => brownianIncrementPath p (g i))) j
        (Simplex.withEndpoints n.val 0 ((T - p : ℝ≥0) : ℝ) δ.val j.castSucc)) +
      if j = 0 then g 0 p - g 0 0 + a * (p : ℝ) else 0 := by
    rw [endpoints_cut n p T hpT γ j.succ (Fin.succ_ne_zero _),
      hp j _ (endpoint_nonneg (T - p) δ j.succ)]
    by_cases hj : j = 0
    · subst j
      simp only [Fin.castSucc_zero, Simplex.withEndpoints, Fin.cons_zero, ite_true]
      rw [horizontal_profile _ _ _ _ _ le_rfl,
        horizontal_profile _ _ _ _ _ le_rfl]
      simp only [Real.toNNReal_zero, brownianIncrementPath, ContinuousMap.coe_mk,
        add_zero, sub_self, mul_zero, ite_true]
      ring
    · rw [endpoints_cut n p T hpT γ j.castSucc (by
        intro h; exact hj (Fin.ext (show j.val = 0 from congrArg Fin.val h))),
        hp j _ (endpoint_nonneg (T - p) δ j.castSucc)]
      simp only [hj, ite_false]
      ring
  -- Only row zero contributes the prefix.
  have hs := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
    (fun j _ => hr j)
  dsimp only [δ] at hs
  simpa only [pathLength, horizontalInterval, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, add_comm] using hs

/-- Cutting the restricted literal maximum at `p` gives its prefix plus the
accepted rectangle horizontal maximum on the increment paths (Brownian tail
route, Step 4; `eq:BDPstatcoupling`). -/
theorem rectangleHorizontalLateValue_cut (n : ℕ+) (a : ℝ) (p T : ℝ≥0) (hpT : p ≤ T)
    (g : Fin (n.val + 1) → C(ℝ≥0, ℝ)) :
    rectangleHorizontalLateValue n a p T hpT g =
      (g 0 p - g 0 0 + a * (p : ℝ)) +
        rectangleHorizontalValue n a (T - p) (fun i => brownianIncrementPath p (g i)) := by
  -- Transport both directions, retaining repeated jumps and equality at p.
  let f := rateOneHorizontalProfiles n (rectangleDriftInputs n a
    (fun i => brownianIncrementPath p (g i)))
  obtain ⟨δ, hδ, hmax⟩ := lastPassage_attained_ordinary f
    (horizontalInterval (T - p : ℝ≥0) (NNReal.coe_nonneg (T - p)))
  have he := length_cut n a p T hpT g ((cutTuple n p T hpT).symm δ)
  rw [Equiv.apply_symm_apply, hδ] at he
  have hne : (Set.range fun γ : {γ : jumpSimplex n.val (horizontalInterval T (NNReal.coe_nonneg T))
    //
      (p : ℝ) ≤ γ.val 0} => pathLength
      (rateOneHorizontalProfiles n (rectangleDriftInputs n a g))
      (horizontalInterval T (NNReal.coe_nonneg T)) γ.val).Nonempty := ⟨_, ⟨_, he⟩⟩
  have hb : BddAbove (Set.range fun γ : {γ : jumpSimplex n.val (horizontalInterval T
    (NNReal.coe_nonneg T)) //
      (p : ℝ) ≤ γ.val 0} => pathLength
      (rateOneHorizontalProfiles n (rectangleDriftInputs n a g))
      (horizontalInterval T (NNReal.coe_nonneg T)) γ.val) := by
    refine ⟨(g 0 p - g 0 0 + a * (p : ℝ)) + lastPassage f
      (horizontalInterval (T - p : ℝ≥0) (NNReal.coe_nonneg (T - p))), ?_⟩
    rintro _ ⟨γ, rfl⟩
    calc
      _ = _ := length_cut n a p T hpT g γ
      _ ≤ _ := add_le_add_right ((hmax _).trans_eq hδ) _
  apply le_antisymm
  · apply csSup_le hne
    rintro _ ⟨γ, rfl⟩
    change _ ≤ (g 0 p - g 0 0 + a * (p : ℝ)) + lastPassage f
      (horizontalInterval (T - p : ℝ≥0) (NNReal.coe_nonneg (T - p)))
    calc
      _ = _ := length_cut n a p T hpT g γ
      _ ≤ _ := add_le_add_right ((hmax _).trans_eq hδ) _
  · exact he ▸ le_csSup hb (Set.mem_range_self _)

private theorem measurable_increment (p : ℝ≥0) : Measurable (brownianIncrementPath p) :=
  ContinuousMap.measurable_iff_eval.mpr fun t =>
    (ContinuousMap.measurable_eval (p + t)).sub (ContinuousMap.measurable_eval p)

private theorem measurable_increments (n : ℕ+) (p : ℝ≥0) :
    Measurable (fun g : Fin (n.val + 1) → C(ℝ≥0, ℝ) =>
      fun i => brownianIncrementPath p (g i)) :=
  measurable_pi_iff.mpr fun i => (measurable_increment p).comp (measurable_pi_apply i)

private theorem measurable_prefix (n : ℕ+) (a : ℝ) (p : ℝ≥0) :
    Measurable (fun g : Fin (n.val + 1) → C(ℝ≥0, ℝ) =>
      g 0 p - g 0 0 + a * (p : ℝ)) := by
  have ht (t : ℝ≥0) : Measurable (fun g : Fin (n.val + 1) → C(ℝ≥0, ℝ) => g 0 t) :=
    (ContinuousMap.measurable_eval t).comp (measurable_pi_apply 0)
  exact ((ht p).sub (ht 0)).add_const _

/-- The time-cut identity makes the restricted maximum measurable without
selecting a maximizing tuple (Brownian tail route, Step 4). -/
theorem measurable_rectangleHorizontalLateValue (n : ℕ+) (a : ℝ) (p T : ℝ≥0)
    (hpT : p ≤ T) : Measurable (rectangleHorizontalLateValue n a p T hpT) := by
  have he : rectangleHorizontalLateValue n a p T hpT = fun g =>
      (g 0 p - g 0 0 + a * (p : ℝ)) +
      rectangleHorizontalValue n a (T - p) (fun i => brownianIncrementPath p (g i)) :=
    funext (rectangleHorizontalLateValue_cut n a p T hpT)
  rw [he]
  exact (measurable_prefix n a p).add
    ((measurable_rectangleHorizontalValue n a (T - p)).comp (measurable_increments n p))

private theorem input_family_law (n : ℕ+)
    (P : Measure (StationaryOCY.LastPassageModel n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P) :
    HasLaw (fun M i => rectangleBrownianInput M i) (rectangleBrownianInputLaw n P) P := by
  obtain ⟨_, _, hG, hj⟩ := rectangle_input_law n P hB hind
  have hm := AEMeasurable.of_eval fun i => brownian_continuousPath_aemeasurable P _ (hG i)
  have hEm := AEMeasurable.of_eval fun i =>
    ((boundaryIncrement_independent_hasLaw n P hB hind).2 i).aemeasurable
  have := isProbabilityMeasure_expMeasure (show (0 : ℝ) < 1 by norm_num)
  refine ⟨hm, ?_⟩
  have hs := congrArg (fun μ => μ.map Prod.snd) hj
  rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
    (hEm.prodMk hm), Measure.map_snd_prod, measure_univ, one_smul] at hs
  exact hs

private theorem reanchored_input_law (n : ℕ+) (p : ℝ≥0)
    (P : Measure (StationaryOCY.LastPassageModel n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P) :
    (rectangleBrownianInputLaw n P).map
      (fun g i => brownianIncrementPath p (g i)) = rectangleBrownianInputLaw n P := by
  obtain ⟨_, _, hG, _⟩ := rectangle_input_law n P hB hind
  let ν := fun i : Fin (n.val + 1) => P.map (fun M => rectangleBrownianInput M i)
  have (i : Fin (n.val + 1)) : IsProbabilityMeasure (ν i) :=
    (Measure.isProbabilityMeasure_map_iff
      (brownian_continuousPath_aemeasurable P _ (hG i))).2 inferInstance
  have hi (i : Fin (n.val + 1)) : (ν i).map (brownianIncrementPath p) = ν i :=
    map_brownianIncrementPath ⟨ν i, inferInstance⟩
      (brownian_continuousPath_map P _ (hG i)) p
  have (i : Fin (n.val + 1)) : IsProbabilityMeasure ((ν i).map (brownianIncrementPath p)) :=
    hi i ▸ inferInstance
  change (Measure.pi ν).map _ = Measure.pi ν
  rw [Measure.pi_map_pi (fun _ => (measurable_increment p).aemeasurable)]
  simp_rw [hi]

private theorem indep_on_map {Ω A B C : Type*} [MeasurableSpace Ω]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {q : Ω → A}
    (hq : AEMeasurable q μ) {f : A → B} {g : A → C}
    (hf : Measurable f) (hg : Measurable g) :
    IndepFun (fun ω => f (q ω)) (fun ω => g (q ω)) μ ↔ IndepFun f g (μ.map q) := by
  have : IsProbabilityMeasure (μ.map q) :=
    (Measure.isProbabilityMeasure_map_iff hq).2 inferInstance
  change IndepFun (f ∘ q) (g ∘ q) μ ↔ _
  rw [indepFun_iff_map_prod_eq_prod_map_map
    (hf.comp_aemeasurable hq) (hg.comp_aemeasurable hq),
    indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable]
  rw [AEMeasurable.map_map_of_aemeasurable (hf.prodMk hg).aemeasurable hq,
    AEMeasurable.map_map_of_aemeasurable hf.aemeasurable hq,
    AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hq]
  rfl

private theorem prefix_indep_increments (n : ℕ+) (a : ℝ) (p : ℝ≥0)
    (P : Measure (StationaryOCY.LastPassageModel n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P) :
    IndepFun (fun g => g 0 p - g 0 0 + a * (p : ℝ))
      (fun g i => brownianIncrementPath p (g i)) (rectangleBrownianInputLaw n P) := by
  -- At cut -p the prefix reads the forward half, and the suffix the reversed half.
  let S : (Fin (n.val + 1) → C(ℝ≥0, ℝ)) → (Fin (n.val + 1) → C(ℝ≥0, ℝ)) :=
    fun f i => if i = 0 then -(f i.rev) else f i.rev
  have hS : Measurable S := measurable_pi_iff.mpr fun i => by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    have hm : Measurable (fun f : Fin (n.val + 1) → C(ℝ≥0, ℝ) => f i.rev t) :=
      (ContinuousMap.measurable_eval t).comp (measurable_pi_apply i.rev)
    by_cases hi : i = 0
    · simpa only [S, hi, ite_true, ContinuousMap.neg_apply, Function.comp_def] using
        (measurable_neg.comp hm)
    · simpa only [S, hi, ite_false] using hm
  have hd : Measurable (fun f : Fin (n.val + 1) → C(ℝ≥0, ℝ) =>
      -(f (Fin.last n.val) p) + a * (p : ℝ)) := by
    have hm : Measurable (fun f : Fin (n.val + 1) → C(ℝ≥0, ℝ) => f (Fin.last n.val) p) :=
      (ContinuousMap.measurable_eval p).comp (measurable_pi_apply _)
    exact hm.neg.add_const _
  have hi := (independent_increment_half_families hB hind (-(p : ℝ))).comp hd hS
  have he (M : StationaryOCY.LastPassageModel n.val) :
      -(forwardIncrementHalfPath (-(p : ℝ)) (M.val (Fin.last n.val)) p) + a * (p : ℝ) =
        rectangleBrownianInput M 0 p - rectangleBrownianInput M 0 0 + a * (p : ℝ) := by
    simp only [rectangleBrownianInput, ite_true, ContinuousMap.neg_apply, Fin.rev_zero,
      reversedIncrementHalfPath_apply, forwardIncrementHalfPath_apply, neg_add_cancel,
      zero_sub, NNReal.coe_zero, neg_zero]
    ring
  have hs (M : StationaryOCY.LastPassageModel n.val) :
      S (fun j => reversedIncrementHalfPath (-(p : ℝ)) (M.val j)) =
        (fun i => brownianIncrementPath p (rectangleBrownianInput M i)) := by
    funext i
    ext t
    simp only [S, rectangleBrownianInput, brownianIncrementPath, ContinuousMap.coe_mk]
    have ht : -(p : ℝ) - t = -((p : ℝ) + t) := by ring
    split_ifs <;> simp only [ContinuousMap.neg_apply, reversedIncrementHalfPath_apply,
      NNReal.coe_add, zero_sub, ht] <;> ring
  have hi' := hi.congr (Filter.Eventually.of_forall he) (Filter.Eventually.of_forall hs)
  have hl := input_family_law n P hB hind
  rw [← hl.map_eq]
  exact (indep_on_map hl.aemeasurable (measurable_prefix n a p)
    (measurable_increments n p)).mp hi'

/-- The restricted supremum has a literal maximizing weak tuple, including
the degenerate suffix at `p = T` (Brownian tail route, Step 4). -/
theorem rectangleHorizontalLateValue_attained (n : ℕ+) (a : ℝ) (p T : ℝ≥0)
    (hpT : p ≤ T) (g : Fin (n.val + 1) → C(ℝ≥0, ℝ)) :
    ∃ γ : jumpSimplex n.val (horizontalInterval T (NNReal.coe_nonneg T)),
      (p : ℝ) ≤ γ.val 0 ∧ pathLength
        (rateOneHorizontalProfiles n (rectangleDriftInputs n a g))
        (horizontalInterval T (NNReal.coe_nonneg T)) γ =
          rectangleHorizontalLateValue n a p T hpT g := by
  obtain ⟨δ, hδ, _⟩ := lastPassage_attained_ordinary
    (rateOneHorizontalProfiles n (rectangleDriftInputs n a
      (fun i => brownianIncrementPath p (g i))))
    (horizontalInterval (T - p : ℝ≥0) (NNReal.coe_nonneg (T - p)))
  let γ := (cutTuple n p T hpT).symm δ
  refine ⟨γ.val, γ.property, ?_⟩
  rw [rectangleHorizontalLateValue_cut]
  exact (length_cut n a p T hpT g γ).trans (by
    rw [Equiv.apply_symm_apply, hδ]; rfl)

/-- Equality with the coupled rectangle means an actual horizontal maximizing
tuple exits at or after `p`; all maximizing ties count (Brownian tail route,
Step 4; `eq:BDPstatcoupling`). -/
theorem coupledRectangleValue_eq_late_iff (n : ℕ+) (a b : ℝ) (hb : 0 < b)
    (p T : ℝ≥0) (hpT : p ≤ T)
    (eg : (Fin n.val → ℝ) × (Fin (n.val + 1) → C(ℝ≥0, ℝ))) :
    coupledRectangleValue n a b hb T eg = rectangleHorizontalLateValue n a p T hpT eg.2 ↔
      ∃ γ : jumpSimplex n.val (horizontalInterval T (NNReal.coe_nonneg T)),
        (p : ℝ) ≤ γ.val 0 ∧ pathLength
          (rateOneHorizontalProfiles n (rectangleDriftInputs n a eg.2))
          (horizontalInterval T (NNReal.coe_nonneg T)) γ =
            coupledRectangleValue n a b hb T eg := by
  have hbound (γ : jumpSimplex n.val (horizontalInterval T (NNReal.coe_nonneg T))) :
      pathLength (rateOneHorizontalProfiles n (rectangleDriftInputs n a eg.2))
        (horizontalInterval T (NNReal.coe_nonneg T)) γ ≤ coupledRectangleValue n a b hb T eg :=
    (le_csSup (pathLength_range_compact_bounded_ordinary _ _).2.2.1
      (Set.mem_range_self γ)).trans (by rw [coupledRectangleValue_eq_max]; exact le_max_left _ _)
  constructor
  · intro he
    obtain ⟨γ, hp, hγ⟩ := rectangleHorizontalLateValue_attained n a p T hpT eg.2
    exact ⟨γ, hp, hγ.trans he.symm⟩
  · rintro ⟨γ, hp, hγ⟩
    apply le_antisymm
    · rw [← hγ]
      exact le_csSup ⟨_, by rintro _ ⟨δ, rfl⟩; exact hbound δ.val⟩
        (Set.mem_range_self (⟨γ, hp⟩ : {γ : jumpSimplex n.val
          (horizontalInterval T (NNReal.coe_nonneg T)) // (p : ℝ) ≤ γ.val 0}))
    · exact csSup_le ⟨_, ⟨⟨γ, hp⟩, rfl⟩⟩ (by
        rintro _ ⟨δ, rfl⟩; exact hbound δ.val)

private theorem prefix_law (n : ℕ+) (a : ℝ) (p : ℝ≥0)
    (P : Measure (StationaryOCY.LastPassageModel n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P) :
    HasLaw (fun g => g 0 p - g 0 0 + a * (p : ℝ)) (gaussianReal (a * (p : ℝ)) p)
      (rectangleBrownianInputLaw n P) := by
  obtain ⟨_, _, hG, _⟩ := rectangle_input_law n P hB hind
  have hv : nndist (p : ℝ) ((0 : ℝ≥0) : ℝ) = p := by
    apply NNReal.eq
    rw [coe_nndist, Real.dist_eq, NNReal.coe_zero, sub_zero]
    exact abs_of_nonneg (NNReal.coe_nonneg p)
  have hi : HasLaw (fun M => rectangleBrownianInput M 0 p - rectangleBrownianInput M 0 0)
      (gaussianReal 0 p) P := by
    convert! (hG 0).hasLaw_sub p 0 using 1
    exact congrArg (gaussianReal 0) hv.symm
  have hp := gaussianReal_add_const hi (a * (p : ℝ))
  simp only [zero_add] at hp
  have hl := input_family_law n P hB hind
  refine ⟨(measurable_prefix n a p).aemeasurable, ?_⟩
  rw [← hl.map_eq, AEMeasurable.map_map_of_aemeasurable
    (measurable_prefix n a p).aemeasurable hl.aemeasurable]
  convert! hp.map_eq using 1

private theorem rate_integral (T N : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun u : ℝ => T * u + N / u) volume a b ∧
    (∫ u in a..b, T * u + N / u) =
      T / 2 * (b ^ 2 - a ^ 2) + N * Real.log (b / a) := by
  refine ⟨LastPassage.brownian_rate_intervalIntegrable T N ha hb, ?_⟩
  have hi : IntervalIntegrable (fun u : ℝ => u) volume a b :=
    continuous_id.intervalIntegrable a b
  have hj : IntervalIntegrable (fun u : ℝ => u⁻¹) volume a b :=
    (continuousOn_id.inv₀ (fun u hu => ne_of_gt
      (lt_of_lt_of_le (lt_min ha hb) hu.1))).intervalIntegrable
  change (∫ u in a..b, T * u + N * u⁻¹) = _
  rw [intervalIntegral.integral_add (hi.const_mul T) (hj.const_mul N),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_id, integral_inv_of_pos ha hb]
  ring

private theorem coupled_moment (n : ℕ+) (T : ℝ≥0) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (P : Measure (StationaryOCY.LastPassageModel n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P) :
    let μ₁ := (Measure.pi (fun _ : Fin n.val => expMeasure 1)).prod (rectangleBrownianInputLaw n P)
    IntervalIntegrable (fun u : ℝ => (T : ℝ) * u + (n.val : ℝ) / u) volume a b ∧
    Integrable (fun eg => Real.exp ((b - a) * coupledRectangleValue n a b hb T eg)) μ₁ ∧
      (∫ eg, Real.exp ((b - a) * coupledRectangleValue n a b hb T eg) ∂μ₁) =
        Real.exp (∫ u in a..b, (T : ℝ) * u + (n.val : ℝ) / u) := by
  have hm := integrable_integral_log_exp_rateRectangleValue n T a b ha hb P hB hind
  have hmap := rectangle_input_map_verticalRescaling n b hb P hB hind
  have hf : Measurable (fun eg => Real.exp ((b - a) * rateRectangleValue n a T eg)) :=
    ((measurable_rateRectangleValue n a T).const_mul (b - a)).exp
  refine ⟨(rate_integral (T : ℝ) (n.val : ℝ) ha hb).1, ?_, ?_⟩
  · apply (integrable_map_measure hf.aestronglyMeasurable
      (measurable_rectangleVerticalRescaling n b hb).aemeasurable).mp
    rw [hmap]; exact hm.1
  · unfold coupledRectangleValue
    rw [← integral_map (measurable_rectangleVerticalRescaling n b hb).aemeasurable
      hf.aestronglyMeasurable, hmap, hm.2.1, (rate_integral _ _ ha hb).2]

/-- The long horizontal winner event, with every maximizing tie included, has
probability at most `exp (-m^(3/2)/512)` on the actual common rectangle input
(Brownian tail route, Step 4; `eq:BDPstatcoupling`). -/
theorem brownian_concrete_long_exit_probability (n : ℕ+)
    (P : Measure (StationaryOCY.LastPassageModel n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P)
    (m : ℝ) (hm : 0 < m)
    (hpn : Real.sqrt m * (n.val : ℝ) ^ ((2 : ℝ) / 3) ≤ (n.val : ℝ) / 4) :
    let N := (n.val : ℝ)
    let p₀ := Real.sqrt m * N ^ ((2 : ℝ) / 3)
    let «λ» := (1 / 32 : ℝ) * (p₀ / N)
    let a := 1 + 2 * «λ»
    let b := 1 + «λ»
    let hb : 0 < b := by positivity
    let T : ℝ≥0 := n.val
    let p := Real.toNNReal p₀
    let hpT : p ≤ T := Real.toNNReal_le_iff_le_coe.mpr
      (by dsimp only [T, p₀, N]; push_cast; linarith only [hpn, Nat.cast_nonneg (α := ℝ) n.val])
    let μ₁ := (Measure.pi (fun _ : Fin n.val => expMeasure 1)).prod (rectangleBrownianInputLaw n P)
    μ₁.real {eg | coupledRectangleValue n a b hb T eg =
      rectangleHorizontalLateValue n a p T hpT eg.2} ≤ Real.exp (-m ^ ((3 : ℝ) / 2) / 512) := by
  intro N p₀ «λ» a b hb T p hpT μ₁
  have hN : 0 < N := by dsimp [N]; exact_mod_cast n.pos
  have hp₀ : 0 < p₀ := mul_pos (Real.sqrt_pos.mpr hm) (Real.rpow_pos_of_pos hN _)
  have hpcoe : (p : ℝ) = p₀ := Real.coe_toNNReal _ hp₀.le
  let α := Real.sqrt (N / (N - p₀))
  let ℓ := α - «λ» / 2
  let h := α + «λ» / 2
  obtain ⟨hlam, _, _, _, hb1, hba, hal, hlt, _, _, _⟩ :=
    LastPassage.brownian_lower_tail_rates hN hp₀ hpn (by norm_num : (0 : ℝ) < 1 / 32) le_rfl
  have hb' : 0 < b := lt_trans zero_lt_one hb1
  have ha : 0 < a := hb'.trans hba
  have hℓ : 0 < ℓ := ha.trans_le hal
  have hh : 0 < h := hℓ.trans hlt
  have hpos : h - ℓ = «λ» := by dsimp [h, ℓ]; ring
  have hneg : b - a = -«λ» := by dsimp [a, b]; ring
  have hTs : ((T - p : ℝ≥0) : ℝ) = N - p₀ := by
    rw [NNReal.coe_sub hpT, hpcoe]; rfl
  have : IsProbabilityMeasure (rectangleBrownianInputLaw n P) :=
    isProbabilityMeasure_rectangleBrownianInputLaw n P hB hind
  have := isProbabilityMeasure_expMeasure (show (0 : ℝ) < 1 by norm_num)
  let G := fun eg : (Fin n.val → ℝ) × (Fin (n.val + 1) → C(ℝ≥0, ℝ)) =>
    (eg.1, fun i => brownianIncrementPath p (eg.2 i))
  have hG : Measurable G := measurable_fst.prodMk ((measurable_increments n p).comp measurable_snd)
  have hmap : μ₁.map G = μ₁ := by
    change μ₁.map (Prod.map id (fun g i => brownianIncrementPath p (g i))) = μ₁
    rw [← Measure.map_prod_map _ _ measurable_id (measurable_increments n p),
      Measure.map_id, reanchored_input_law n p P hB hind]
  let X := fun eg : (Fin n.val → ℝ) × (Fin (n.val + 1) → C(ℝ≥0, ℝ)) =>
    eg.2 0 p - eg.2 0 0 + a * (p : ℝ)
  let Y := fun eg => rectangleHorizontalValue n a (T - p) (G eg).2
  let F := coupledRectangleValue n a b hb T
  let Z := fun eg => coupledRectangleValue n ℓ h hh (T - p) (G eg)
  let E := {eg | F eg = rectangleHorizontalLateValue n a p T hpT eg.2}
  have hYmeas : Measurable Y := (measurable_rectangleHorizontalValue n a (T - p)).comp
    (measurable_snd.comp hG)
  have hFmeas := measurable_coupledRectangleValue n a b hb T
  have hE : MeasurableSet E := measurableSet_eq_fun hFmeas
    ((measurable_rectangleHorizontalLateValue n a p T hpT).comp measurable_snd)
  -- The prefix is Gaussian and independent of the full reanchored family.
  have hX : HasLaw X (gaussianReal (a * p₀) p) μ₁ := by
    have hx := (prefix_law n a p P hB hind).comp (measurePreserving_snd (μ :=
      Measure.pi (fun _ : Fin n.val => expMeasure 1))).hasLaw
    change HasLaw X (gaussianReal (a * (p : ℝ)) p) μ₁ at hx
    simpa only [hpcoe] using hx
  have hXI : IndepFun X (fun eg => (G eg).2) μ₁ := by
    apply (indep_on_map measurable_snd.aemeasurable (measurable_prefix n a p)
      (measurable_increments n p)).mpr
    rw [Measure.map_snd_prod, measure_univ, one_smul]
    exact prefix_indep_increments n a p P hB hind
  have hXY : IndepFun X Y μ₁ := hXI.comp measurable_id
    (measurable_rectangleHorizontalValue n a (T - p))
  have hEF : (fun eg => X eg + Y eg) =ᵐ[μ₁.restrict E] F := by
    apply (ae_restrict_iff' hE).mpr
    exact Filter.Eventually.of_forall fun eg he =>
      (rectangleHorizontalLateValue_cut n a p T hpT eg.2).symm.trans he.symm
  -- Dominate the suffix on this same input, then transport its positive moment.
  have hYZ (eg) : Y eg ≤ Z eg := by
    calc
      _ ≤ rectangleHorizontalValue n ℓ (T - p) (G eg).2 :=
        rectangleHorizontalValue_mono n (T - p) (G eg).2 hal
      _ ≤ max (rectangleHorizontalValue n ℓ (T - p) (G eg).2)
          (rectangleVerticalValue n h hh (T - p) (G eg)) := le_max_left _ _
      _ = Z eg := (coupledRectangleValue_eq_max n ℓ h hh (T - p) (G eg)).symm
  have hpm := coupled_moment n (T - p) ℓ h hℓ hh P hB hind
  rw [hpos] at hpm
  have hZi : Integrable (fun eg => Real.exp («λ» * Z eg)) μ₁ := by
    apply (integrable_map_measure
      (((measurable_coupledRectangleValue n ℓ h hh (T - p)).const_mul «λ»).exp).aestronglyMeasurable
      hG.aemeasurable).mp
    rw [hmap]; exact hpm.2.1
  have hZm : (∫ eg, Real.exp («λ» * Z eg) ∂μ₁) =
      Real.exp (∫ u in ℓ..h, (N - p₀) * u + N / u) := by
    rw [← integral_map hG.aemeasurable
      (((measurable_coupledRectangleValue n ℓ h hh (T - p)).const_mul
        «λ»).exp).aestronglyMeasurable,
      hmap, hpm.2.2, hTs]
  have hdom (eg) : Real.exp («λ» * Y eg) ≤ Real.exp («λ» * Z eg) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hYZ eg) hlam.le)
  have hYi : Integrable (fun eg => Real.exp («λ» * Y eg)) μ₁ :=
    hZi.mono' (hYmeas.const_mul «λ»).exp.aestronglyMeasurable
      (Filter.Eventually.of_forall fun eg => by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)];
        exact hdom eg)
  have hYm := (integral_mono hYi hZi hdom).trans_eq hZm
  -- The full rectangle supplies the negative moment on the unchanged input.
  have hfm := coupled_moment n T a b ha hb P hB hind
  rw [hneg] at hfm
  exact (LastPassage.brownian_long_exit_probability μ₁ hE X Y F hm hN hpn hX hXY hEF
    hYi hfm.2.1 hYm hfm.2.2.le).2.2

end PathLaws.DL
