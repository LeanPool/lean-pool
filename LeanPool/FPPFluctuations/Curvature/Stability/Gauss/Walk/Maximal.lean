/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Stability.Gauss.Walk.Law
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Probability.Independence.Integration

/-! First-passage estimates and moments for the maximum of a Gaussian grid walk. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

private theorem lintegral_exp_gaussWalk {ι : Type*} [Fintype ι] {v V : ℝ≥0}
    {X : (ι → ℝ) → ℝ} (hX : HasLaw X (gaussianReal 0 V) (gaussIncrLaw ι v)) (t : ℝ) :
    ∫⁻ ξ, ENNReal.ofReal (Real.exp (t * X ξ)) ∂gaussIncrLaw ι v =
      ENNReal.ofReal (Real.exp (V * t ^ 2 / 2)) := by
  have h := mgf_gaussianReal hX t
  simp only [zero_mul, zero_add] at h
  have hi := mgf_pos_iff.mp (h ▸ Real.exp_pos _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  change ENNReal.ofReal (mgf X (gaussIncrLaw ι v) t) = _
  rw [h]

private theorem hasLaw_weighted_gridPartial {ι : Type*} [Fintype ι] (v : ℝ≥0)
    (a : Finset ι) (w : ι → ℝ) :
    ∃ V : ℝ≥0, HasLaw (fun ξ : ι → ℝ => ∑ j ∈ a, w j * ξ j)
      (gaussianReal 0 V) (gaussIncrLaw ι v) := by
  classical
  let w' j := if j ∈ a then w j else 0
  refine ⟨Real.toNNReal (∑ j, w' j ^ 2) * v, ?_⟩
  have h := hasLaw_sum_mul_gaussIncrLaw ι v w'
  simp only [w', ite_mul, zero_mul, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter] at h
  exact h

private theorem measurableSet_gridFirstPassage {Ω : Type*} [MeasurableSpace Ω]
    {k : ℕ} {S : ℕ → Ω → ℝ} (hS : ∀ l, Measurable (S l)) (x : ℝ) (i : Fin (k + 1)) :
    MeasurableSet {ξ | x ≤ S i ξ ∧ ∀ l : Fin (k + 1), l < i → S l ξ < x} := by
  rw [show {ξ | x ≤ S i ξ ∧ ∀ l : Fin (k + 1), l < i → S l ξ < x} =
      {ξ | x ≤ S i ξ} ∩ ⋂ l : Fin (k + 1), ⋂ (_ : l < i), {ξ | S l ξ < x} by
    ext ξ
    simp]
  exact (measurableSet_le measurable_const (hS i)).inter
    (MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ =>
      measurableSet_lt (hS l) measurable_const)

private theorem gridFirstPassage_lintegral {ι : Type*} [Fintype ι] {v : ℝ≥0}
    (a : ℕ → Finset ι) (ha : Monotone a) (w : ι → ℝ) {k : ℕ}
    (i : Fin (k + 1)) (x t : ℝ) (ht : 0 ≤ t) :
    let S (l : ℕ) (ξ : ι → ℝ) := ∑ j ∈ a l, w j * ξ j
    let A := {ξ | x ≤ S i ξ ∧ ∀ l : Fin (k + 1), l < i → S l ξ < x}
    ENNReal.ofReal (Real.exp (t * x)) * gaussIncrLaw ι v A ≤
      ∫⁻ ξ in A, ENNReal.ofReal (Real.exp (t * S k ξ)) ∂gaussIncrLaw ι v := by
  classical
  intro S A
  let P := gaussIncrLaw ι v
  let b := a k \ a i
  let T (ξ : ι → ℝ) := ∑ j ∈ b, w j * ξ j
  have hik : (i : ℕ) ≤ k := by omega
  have hadd (ξ : ι → ℝ) : S i ξ + T ξ = S k ξ := by
    exact (add_comm _ _).trans (Finset.sum_sdiff (ha hik))
  have hS (l : ℕ) : Measurable (S l) := by unfold S; fun_prop
  have hA : MeasurableSet A := measurableSet_gridFirstPassage hS x i
  let E (y : ℝ) := ENNReal.ofReal (Real.exp (t * y))
  have hE : Measurable E := by unfold E; fun_prop
  have hT : Measurable T := by unfold T; fun_prop
  let F := A.indicator (fun ξ => E (S i ξ))
  have hF : Measurable F := (hE.comp (hS i)).indicator hA
  let extend (s : Finset ι) (z : s → ℝ) (j : ι) : ℝ :=
    if h : j ∈ s then z ⟨j, h⟩ else 0
  have hExt (s : Finset ι) : Measurable (extend s) := by
    apply Measurable.of_eval
    intro j
    by_cases hj : j ∈ s
    · simpa only [extend, dite_eq_left hj] using
        (measurable_pi_apply (⟨j, hj⟩ : s) : Measurable (fun z : s → ℝ => z ⟨j, hj⟩))
    · simpa only [extend, dite_eq_right hj] using
        (measurable_const : Measurable (fun _ : s → ℝ => (0 : ℝ)))
  have hind :
      IndepFun (fun (ξ : ι → ℝ) (j : a i) => ξ j)
        (fun (ξ : ι → ℝ) (j : b) => ξ j) P := by
    have hc : iIndepFun (fun j (ξ : ι → ℝ) => ξ j) P :=
      iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
    exact iIndepFun.indepFun_finset _ _ Finset.disjoint_sdiff hc measurable_pi_apply
  have hS_ext (ξ : ι → ℝ) {l : ℕ} (hl : l ≤ (i : ℕ)) :
      S l (extend (a i) (fun j => ξ j)) = S l ξ :=
    Finset.sum_congr rfl fun j hj => by simp only [extend, dite_eq_left (ha hl hj)]
  have hF_ext (ξ : ι → ℝ) : F (extend (a i) (fun j => ξ j)) = F ξ := by
    have hmem : extend (a i) (fun j => ξ j) ∈ A ↔ ξ ∈ A := by
      change (_ ≤ S i _ ∧ _) ↔ (_ ≤ S i _ ∧ _)
      rw [hS_ext ξ le_rfl]
      apply and_congr_right
      intro _
      constructor <;> intro h l hl
      · rw [← hS_ext ξ (le_of_lt hl)]
        exact h l hl
      · rw [hS_ext ξ (le_of_lt hl)]
        exact h l hl
    dsimp only [F]
    by_cases h : ξ ∈ A
    · rw [ indicator_of_mem (hmem.mpr h), indicator_of_mem h, hS_ext ξ le_rfl]
    · rw [ indicator_of_notMem (fun he => h (hmem.mp he)), indicator_of_notMem h]
  have hT_ext (ξ : ι → ℝ) : T (extend b (fun j => ξ j)) = T ξ :=
    Finset.sum_congr rfl fun j hj => by simp only [extend, dite_eq_left hj]
  have hind' : IndepFun F (E ∘ T) P := by
    have h := hind.comp (hF.comp (hExt (a i))) (hE.comp (hT.comp (hExt b)))
    simpa only [Function.comp_def, hF_ext, hT_ext] using h
  have htail : 1 ≤ ∫⁻ ξ, E (T ξ) ∂P := by
    obtain ⟨V, hV⟩ := hasLaw_weighted_gridPartial v b w
    change 1 ≤ ∫⁻ ξ, ENNReal.ofReal (Real.exp (t * T ξ)) ∂gaussIncrLaw ι v
    rw [lintegral_exp_gaussWalk (X := T) hV, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity))
  change E x * P A ≤ ∫⁻ ξ in A, E (S k ξ) ∂P
  calc
    _ = ∫⁻ _ in A, E x ∂P := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ ξ in A, E (S i ξ) ∂P := by
      apply lintegral_mono_ae
      filter_upwards [self_mem_ae_restrict hA] with ξ hξ
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hξ.1 ht))
    _ = ∫⁻ ξ, F ξ ∂P := (lintegral_indicator hA _).symm
    _ ≤ (∫⁻ ξ, F ξ ∂P) * ∫⁻ ξ, E (T ξ) ∂P := le_mul_of_one_le_right' htail
    _ = ∫⁻ ξ, (F * (E ∘ T)) ξ ∂P :=
      (lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun hF (hE.comp hT) hind').symm
    _ = ∫⁻ ξ in A, E (S k ξ) ∂P := by
      rw [← lintegral_indicator hA]
      congr 1
      funext ξ
      change A.indicator (fun ξ => E (S i ξ)) ξ * E (T ξ) =
        A.indicator (fun ξ => E (S k ξ)) ξ
      by_cases hξ : ξ ∈ A
      · simp only [indicator_of_mem hξ, E, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← Real.exp_add, ← mul_add, hadd]
      · simp only [indicator_of_notMem hξ, zero_mul]

private theorem gaussIncrLaw_gridPartial_crossing {ι : Type*} [Fintype ι]
    (v : ℝ≥0) (a : ℕ → Finset ι) (ha : Monotone a) (w : ι → ℝ) (k : ℕ) (V : ℝ≥0)
    (hV : HasLaw (fun ξ : ι → ℝ => ∑ j ∈ a k, w j * ξ j)
      (gaussianReal 0 V) (gaussIncrLaw ι v)) (hV0 : 0 < V) (x : ℝ) (hx : 0 ≤ x) :
    gaussIncrLaw ι v {ξ | ∃ i ≤ k, x ≤ ∑ j ∈ a i, w j * ξ j} ≤
      ENNReal.ofReal (Real.exp (-x ^ 2 / (2 * V))) := by
  classical
  let P := gaussIncrLaw ι v
  let S (l : ℕ) (ξ : ι → ℝ) := ∑ j ∈ a l, w j * ξ j
  let A (i : Fin (k + 1)) : Set (ι → ℝ) :=
    {ξ | x ≤ S i ξ ∧ ∀ l : Fin (k + 1), l < i → S l ξ < x}
  have hS (l : ℕ) : Measurable (S l) := by unfold S; fun_prop
  have hm (i : Fin (k + 1)) : MeasurableSet (A i) := measurableSet_gridFirstPassage hS x i
  have hd : Pairwise (fun i j => Disjoint (A i) (A j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro ξ hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact (hj.2 i h).not_ge hi.1
    · exact (hi.2 j h).not_ge hj.1
  have hset : {ξ | ∃ i ≤ k, x ≤ S i ξ} = ⋃ i, A i := by
    ext ξ
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨i, hik, hi⟩
      have hex : ∃ n, x ≤ S n ξ := ⟨i, hi⟩
      have hmin := Nat.find_min' hex hi
      refine ⟨⟨Nat.find hex, by omega⟩, Nat.find_spec hex, ?_⟩
      intro l hl
      exact lt_of_not_ge (Nat.find_min hex hl)
    · rintro ⟨i, hi, _⟩
      exact ⟨i, by omega, hi⟩
  let t : ℝ := x / V
  have ht : 0 ≤ t := div_nonneg hx (NNReal.coe_nonneg _)
  let c := ENNReal.ofReal (Real.exp (t * x))
  have hsum : c * P (⋃ i, A i) ≤ ENNReal.ofReal (Real.exp (V * t ^ 2 / 2)) := by
    calc
      _ = ∫⁻ _ in ⋃ i, A i, c ∂P := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ ξ in ⋃ i, A i, ENNReal.ofReal (Real.exp (t * S k ξ)) ∂P := by
        rw [lintegral_iUnion hm hd, lintegral_iUnion hm hd]
        apply tsum_le_tsum
        intro i
        dsimp only
        rw [setLIntegral_const]
        exact gridFirstPassage_lintegral a ha w i x t ht
      _ ≤ ∫⁻ ξ, ENNReal.ofReal (Real.exp (t * S k ξ)) ∂P :=
        lintegral_mono' Measure.restrict_le_self le_rfl
      _ = _ := lintegral_exp_gaussWalk hV t
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_ofReal (Real.exp_pos _).le] at hr
  have hr' : (P (⋃ i, A i)).toReal ≤ Real.exp (V * t ^ 2 / 2) / Real.exp (t * x) :=
    (le_div_iff₀ (Real.exp_pos (t * x))).2 ((mul_comm _ _).le.trans hr)
  have heq : V * t ^ 2 / 2 - t * x = -x ^ 2 / (2 * V) := by
    have hne : (V : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hV0.ne'
    dsimp [t]
    field_simp
    ring
  change P {ξ | ∃ i ≤ k, x ≤ S i ξ} ≤ _
  rw [hset, ← ENNReal.ofReal_toReal (measure_ne_top P _)]
  apply ENNReal.ofReal_le_ofReal
  rwa [← Real.exp_sub, heq] at hr'

private def gridSideEdges (K : ℕ) (d : Bool) (n : ℕ) : Finset (GridEdge K) :=
  Finset.univ.filter fun j =>
    if d then 0 ≤ (j : ℤ) ∧ (j : ℤ) < n else -(n : ℤ) ≤ (j : ℤ) ∧ (j : ℤ) < 0

private theorem gridSideEdges_mono (K : ℕ) (d : Bool) : Monotone (gridSideEdges K d) := by
  intro i j hij l hl
  cases d <;> simp [gridSideEdges] at hl ⊢ <;> omega

private def gridSideSite (d : Bool) (n : ℕ) : ℤ := if d then n else -(n : ℤ)

private def gridSideSign (s : Bool) : ℝ := if s then 1 else -1

private theorem gridSide_sum {K : ℕ} (d : Bool) (u : ℝ) (n : ℕ) (ξ : GridEdge K → ℝ) :
    (∑ j ∈ gridSideEdges K d n, (if d then u else -u) * ξ j) =
      u * gridWalk ξ (gridSideSite d n) := by
  have hp (j : GridEdge K) :
      ((if (if d then 0 ≤ (j : ℤ) ∧ (j : ℤ) < n else -(n : ℤ) ≤ (j : ℤ) ∧ (j : ℤ) < 0)
          then (if d then u else -u) * ξ j else 0) : ℝ) =
        u * (gridCoeff (gridSideSite d n) j * ξ j) := by
    cases d
    · simp only [gridSideSite, gridCoeff, Bool.false_eq_true, ite_false]
      split_ifs <;> first | omega | ring
    · simp only [gridSideSite, gridCoeff, ↓reduceIte]
      split_ifs <;> first | omega | ring
  simp only [gridSideEdges, Finset.sum_filter, gridWalk, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => hp j

private theorem gridSide_hasLaw (K k : ℕ) (hkK : k ≤ K) (v : ℝ≥0) (d s : Bool) :
    HasLaw (fun ξ : GridEdge K → ℝ => ∑ j ∈ gridSideEdges K d k,
      (if d then gridSideSign s else -gridSideSign s) * ξ j)
      (gaussianReal 0 ((k : ℝ≥0) * v)) (gaussIncrLaw (GridEdge K) v) := by
  have hsite : |gridSideSite d k| ≤ (K : ℤ) := by
    cases d <;> simpa [gridSideSite] using (show (k : ℤ) ≤ (K : ℤ) by exact_mod_cast hkK)
  have hnat : (gridSideSite d k).natAbs = k := by cases d <;> simp [gridSideSite]
  have hsign : (gridSideSign s) ^ 2 = 1 := by cases s <;> norm_num [gridSideSign]
  have hu : HasLaw (fun y : ℝ => gridSideSign s * y)
      (gaussianReal 0 ((k : ℝ≥0) * v)) (gaussianReal 0 ((k : ℝ≥0) * v)) := by
    refine ⟨Measurable.aemeasurable (by fun_prop), ?_⟩
    rw [gaussianReal_map_const_mul, mul_zero]
    have hvar : NNReal.mk (gridSideSign s ^ 2) (sq_nonneg _) = 1 := NNReal.eq hsign
    rw [hvar, one_mul]
  simp_rw [gridSide_sum]
  exact hu.fun_comp (by simpa only [hnat] using hasLaw_gridWalk K v (gridSideSite d k) hsite)

private theorem gridWalkMax_greatest {K : ℕ} (k : ℕ) (ξ : GridEdge K → ℝ) :
    IsGreatest (range fun i : ↥(Finset.Icc (-(k : ℤ)) (k : ℤ)) => |gridWalk ξ (i : ℤ)|)
      (gridWalkMax k ξ) := by
  have hzero : (0 : ℤ) ∈ Finset.Icc (-(k : ℤ)) (k : ℤ) := Finset.mem_Icc.mpr
    ⟨by omega, by omega⟩
  let : Nonempty ↥(Finset.Icc (-(k : ℤ)) (k : ℤ)) := ⟨⟨0, hzero⟩⟩
  exact Finite.isGreatest_ciSup _

@[fun_prop]
theorem measurable_gridWalkMax (K k : ℕ) :
    Measurable (fun ξ : GridEdge K → ℝ => gridWalkMax k ξ) := by
  unfold gridWalkMax
  exact Measurable.iSup fun i => continuous_abs.measurable.comp (measurable_gridWalk i)

theorem gaussIncrLaw_gridWalkMax_ge_le (K k : ℕ) (hk : 1 ≤ k) (hkK : k ≤ K) (v : ℝ≥0)
    (hv : v ≠ 0) (x : ℝ) (hx : 0 ≤ x) :
    gaussIncrLaw (GridEdge K) v {ξ | x ≤ gridWalkMax k ξ} ≤
      ENNReal.ofReal (4 * Real.exp (-x ^ 2 / (2 * k * v))) := by
  let P := gaussIncrLaw (GridEdge K) v
  let A (b : Bool × Bool) : Set (GridEdge K → ℝ) :=
    {ξ | ∃ n ≤ k, x ≤ gridSideSign b.2 * gridWalk ξ (gridSideSite b.1 n)}
  have hA (b : Bool × Bool) : P (A b) ≤ ENNReal.ofReal (Real.exp (-x ^ 2 / (2 * k * v))) := by
    have hv' : 0 < (k : ℝ≥0) * v := mul_pos (by exact_mod_cast (show 0 < k by omega))
      (pos_iff_ne_zero.mpr hv)
    simpa only [gridSide_sum, NNReal.coe_mul, NNReal.coe_natCast, ← mul_assoc] using
      gaussIncrLaw_gridPartial_crossing v (gridSideEdges K b.1) (gridSideEdges_mono K b.1)
        (fun _ => if b.1 then gridSideSign b.2 else -gridSideSign b.2) k ((k : ℝ≥0) * v)
        (gridSide_hasLaw K k hkK v b.1 b.2) hv' x hx
  have hsub : {ξ | x ≤ gridWalkMax k ξ} ⊆ ⋃ b, A b := by
    intro ξ hξ
    obtain ⟨i, hi⟩ := (gridWalkMax_greatest k ξ).1
    change |gridWalk ξ (i : ℤ)| = gridWalkMax k ξ at hi
    have hib := Finset.mem_Icc.mp i.property
    have hn : (i : ℤ).natAbs ≤ k := by omega
    let d := decide (0 ≤ (i : ℤ))
    let s := decide (0 ≤ gridWalk ξ (i : ℤ))
    have hd : gridSideSite d (i : ℤ).natAbs = i := by
      by_cases h : 0 ≤ (i : ℤ)
      · simp [gridSideSite, d, h, abs_of_nonneg h]
      · simp [gridSideSite, d, h, abs_of_neg (lt_of_not_ge h)]
    have hs : gridSideSign s * gridWalk ξ (i : ℤ) = |gridWalk ξ (i : ℤ)| := by
      by_cases h : 0 ≤ gridWalk ξ (i : ℤ)
      · simp [gridSideSign, s, h, abs_of_nonneg h]
      · simp [gridSideSign, s, h, abs_of_neg (lt_of_not_ge h)]
    refine Set.mem_iUnion.mpr ⟨(d, s), (i : ℤ).natAbs, hn, ?_⟩
    change x ≤ gridSideSign s * gridWalk ξ (gridSideSite d (i : ℤ).natAbs)
    rw [hd, hs, hi]
    exact hξ
  calc
    _ ≤ P (⋃ b, A b) := measure_mono hsub
    _ ≤ ∑' b, P (A b) := measure_iUnion_le _
    _ ≤ ∑' _ : Bool × Bool, ENNReal.ofReal (Real.exp (-x ^ 2 / (2 * k * v))) :=
      tsum_le_tsum hA
    _ = _ := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_prod]
      norm_num [← ENNReal.ofReal_nsmul]

private theorem gridWalkMax_nonneg {K : ℕ} (k : ℕ) (ξ : GridEdge K → ℝ) :
    0 ≤ gridWalkMax k ξ := by
  obtain ⟨i, hi⟩ := (gridWalkMax_greatest k ξ).1
  exact hi ▸ abs_nonneg (gridWalk ξ (i : ℤ))

private theorem gridWalkMax_zero {K : ℕ} (ξ : GridEdge K → ℝ) : gridWalkMax 0 ξ = 0 := by
  obtain ⟨i, hi⟩ := (gridWalkMax_greatest 0 ξ).1
  have hb := Finset.mem_Icc.mp i.property
  have h : (i : ℤ) = 0 := by omega
  change |gridWalk ξ (i : ℤ)| = gridWalkMax 0 ξ at hi
  rw [h] at hi
  simpa only [gridWalk, gridCoeff, show ∀ j : ℤ, ¬(0 ≤ j ∧ j < 0) by omega,
    ite_false, zero_mul, Finset.sum_const_zero, abs_zero] using hi.symm

private theorem gridWalkMax_smul_nonneg {K : ℕ} (k : ℕ) (c : ℝ) (hc : 0 ≤ c)
    (ξ : GridEdge K → ℝ) : gridWalkMax k (c • ξ) = c * gridWalkMax k ξ := by
  have h₁ := gridWalkMax_greatest k (c • ξ)
  have h₂ := gridWalkMax_greatest k ξ
  have he (i : ℤ) : |gridWalk (c • ξ) i| = c * |gridWalk ξ i| := by
    rw [gridWalk_smul, abs_mul, abs_of_nonneg hc]
  obtain ⟨i, hi⟩ := h₁.1
  obtain ⟨j, hj⟩ := h₂.1
  change |gridWalk (c • ξ) (i : ℤ)| = _ at hi
  change |gridWalk ξ (j : ℤ)| = _ at hj
  apply le_antisymm
  · rw [← hi, he]
    exact mul_le_mul_of_nonneg_left (h₂.2 ⟨i, rfl⟩) hc
  · rw [← hj, ← he]
    exact h₁.2 ⟨j, rfl⟩

private theorem exists_integral_gridWalkMax_rpow_normalized (p : ℝ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K k : ℕ), 1 ≤ k → k ≤ K → ∀ v : ℝ≥0,
      (k : ℝ) * v = 1 →
      Integrable (fun ξ => gridWalkMax k ξ ^ p) (gaussIncrLaw (GridEdge K) v) ∧
      ∫ ξ, gridWalkMax k ξ ^ p ∂gaussIncrLaw (GridEdge K) v ≤ C := by
  let G (t : ℝ) := 4 * (t ^ (p - 1) * Real.exp (-(1 / 2 : ℝ) * t ^ 2))
  have hG : IntegrableOn G (Ioi 0) := by
    apply Integrable.const_mul
    exact integrableOn_rpow_mul_exp_neg_mul_sq (by norm_num) (by linarith)
  have hGn : 0 ≤ᵐ[volume.restrict (Ioi 0)] G := by
    filter_upwards [self_mem_ae_restrict (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))]
      with t ht
    have ht' : 0 < t := ht
    dsimp [G]
    positivity
  let C := p * ∫ t in Ioi 0, G t
  have hp0 : 0 < p := by linarith
  have hC : 0 ≤ C := mul_nonneg hp0.le (integral_nonneg_of_ae hGn)
  refine ⟨C + 1, by linarith, ?_⟩
  intro K k hk hkK v hn
  let P := gaussIncrLaw (GridEdge K) v
  let X (ξ : GridEdge K → ℝ) := gridWalkMax k ξ
  have hv : v ≠ 0 := by
    intro hv
    simp [hv] at hn
  have hX : Measurable X := measurable_gridWalkMax K k
  have hXn (ξ) : 0 ≤ X ξ := gridWalkMax_nonneg k ξ
  have hpn : 0 ≤ᵐ[P] fun ξ => X ξ ^ p :=
    Eventually.of_forall fun ξ => Real.rpow_nonneg (hXn ξ) _
  have hbound : ∫⁻ ξ, ENNReal.ofReal (X ξ ^ p) ∂P ≤ ENNReal.ofReal C := by
    rw [lintegral_rpow_eq_lintegral_meas_le_mul P (Eventually.of_forall hXn) hX.aemeasurable hp0]
    change _ ≤ ENNReal.ofReal (p * ∫ t in Ioi 0, G t)
    rw [ENNReal.ofReal_mul hp0.le, ofReal_integral_eq_lintegral_ofReal hG hGn]
    refine mul_le_mul' le_rfl (lintegral_mono_ae ?_)
    filter_upwards [self_mem_ae_restrict (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))]
      with t ht
    have ht' : 0 < t := ht
    have htail := gaussIncrLaw_gridWalkMax_ge_le K k hk hkK v hv t ht'.le
    rw [mul_assoc, hn, mul_one] at htail
    calc
      _ ≤ ENNReal.ofReal (4 * Real.exp (-t ^ 2 / 2)) * ENNReal.ofReal (t ^ (p - 1)) :=
        mul_le_mul' htail le_rfl
      _ = ENNReal.ofReal (G t) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        dsimp [G]
        rw [show -(1 / 2 : ℝ) * t ^ 2 = -t ^ 2 / 2 by ring]
        ring
  have hm : Measurable (fun ξ => X ξ ^ p) := hX.pow_const p
  have hi : Integrable (fun ξ => X ξ ^ p) P :=
    ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hpn).mpr
      (hbound.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hpn] at hbound
  have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae hpn), ENNReal.toReal_ofReal hC] at hb
  exact hb.trans (le_add_of_nonneg_right zero_le_one)

theorem exists_integral_gridWalkMax_rpow_le (p : ℝ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K k : ℕ), k ≤ K → ∀ v : ℝ≥0,
      Integrable (fun ξ => gridWalkMax k ξ ^ p) (gaussIncrLaw (GridEdge K) v) ∧
      ∫ ξ, gridWalkMax k ξ ^ p ∂gaussIncrLaw (GridEdge K) v ≤ C * ((k : ℝ) * v) ^ (p / 2) := by
  obtain ⟨C, hC, hnorm⟩ := exists_integral_gridWalkMax_rpow_normalized p hp
  refine ⟨C, hC, ?_⟩
  intro K k hkK v
  by_cases hk : k = 0
  · subst k
    simp [gridWalkMax_zero, Real.zero_rpow (by linarith : p ≠ 0),
      Real.zero_rpow (by linarith : p / 2 ≠ 0)]
  have hkpos : 1 ≤ k := by omega
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hkpos
  let v₀ : ℝ≥0 := (k : ℝ≥0)⁻¹
  have hv₀ : (k : ℝ) * v₀ = 1 := by
    simp [v₀, mul_inv_cancel₀ hkR.ne']
  obtain ⟨hi, hb⟩ := hnorm K k hkpos hkK v₀ hv₀
  let c := Real.sqrt ((k : ℝ) * v)
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hcv : Real.toNNReal (c ^ 2) * v₀ = v := by
    apply NNReal.eq
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg _)]
    calc
      c ^ 2 * (v₀ : ℝ) = ((k : ℝ) * v) * v₀ := by
        rw [show c ^ 2 = (k : ℝ) * v from Real.sq_sqrt (by positivity)]
      _ = ((k : ℝ) * v₀) * v := by ring
      _ = v := by rw [hv₀, one_mul]
  let scale (ξ : GridEdge K → ℝ) := c • ξ
  have hscale : Measurable scale := by unfold scale; fun_prop
  have hmap : (gaussIncrLaw (GridEdge K) v₀).map scale = gaussIncrLaw (GridEdge K) v := by
    rw [show scale = (fun ξ : GridEdge K → ℝ => c • ξ) by rfl, gaussIncrLaw_map_smul, hcv]
  let f (ξ : GridEdge K → ℝ) := gridWalkMax k ξ ^ p
  have hf : Measurable f := (measurable_gridWalkMax K k).pow_const p
  have hcomp (ξ : GridEdge K → ℝ) : f (scale ξ) = c ^ p * f ξ := by
    simp only [f, scale, gridWalkMax_smul_nonneg k c hc, Real.mul_rpow hc (gridWalkMax_nonneg k ξ)]
  change Integrable f (gaussIncrLaw (GridEdge K) v) ∧
    ∫ ξ, f ξ ∂gaussIncrLaw (GridEdge K) v ≤ _
  rw [← hmap]
  have hcPow : c ^ p = ((k : ℝ) * v) ^ (p / 2) := by
    rw [show c = Real.sqrt ((k : ℝ) * v) by rfl, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (by positivity), show (1 / (2 : ℝ)) * p = p / 2 by ring]
  constructor
  · rw [integrable_map_measure hf.aestronglyMeasurable hscale.aemeasurable]
    simpa only [Function.comp_def, hcomp] using Integrable.const_mul hi (c ^ p)
  · rw [integral_map hscale.aemeasurable hf.aestronglyMeasurable]
    simp_rw [hcomp, integral_const_mul, ← hcPow]
    exact (mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hc _)).trans_eq (mul_comm _ _)

end FPPCurvature
