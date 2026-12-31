/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.XDefs.Basic
import LeanPool.FPPFluctuations.Curvature.Exchange.Freq.Statistic
import LeanPool.FPPFluctuations.Curvature.Marks.Defs.ApiRadii
import LeanPool.FPPFluctuations.Curvature.Found.Sample.Laws
import Mathlib.Probability.Moments.Basic

/-! Frequency of input and guard test failures on disjoint annuli (pl:5046–5047, AUD-P4c P14). -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem typA_annulus_disjoint (μ : PtNorm 1) (t : ℝ) (k : ℕ) (o ō : Site)
    {i j : ℕ} (hk : 0 < k) (hij : i % 3 = j % 3) (hne : i ≠ j) :
    Disjoint (annulusRegion μ t k o ō (2 ^ i * k ^ 19))
      (annulusRegion μ t k o ō (2 ^ j * k ^ 19)) := by
  suffices h : ∀ a b : ℕ, a + 3 ≤ b →
      Disjoint (annulusRegion μ t k o ō (2 ^ a * k ^ 19))
        (annulusRegion μ t k o ō (2 ^ b * k ^ 19)) by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h i j (by omega)
    · exact (h j i (by omega)).symm
  intro a b hab
  apply Set.disjoint_left.mpr
  intro c hc hd
  have hp : (2 : ℝ) ^ (a + 3) ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) hab
  simp only [pow_add] at hp
  have hL : 0 < (k : ℝ) ^ 19 := by positivity
  have hA : 0 < (2 : ℝ) ^ a * (k : ℝ) ^ 19 := by positivity
  have hbad {s : ℝ} (hu : s ≤ 2 * ((2 : ℝ) ^ a * (k : ℝ) ^ 19))
      (hl : 1 / 2 * ((2 : ℝ) ^ b * (k : ℝ) ^ 19) ≤ s) : False := by
    have hh := mul_le_mul_of_nonneg_right hp hL.le
    norm_num at hh
    linarith only [hu, hl, hh, hA]
  cases e : c.1
  · have hc' := hc
    have hd' := hd
    simp only [annulusRegion, pairRegion, e, Bool.false_eq_true, true_and, false_and, or_false,
      mem_ofPred_eq,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hc' hd'
    exact hbad hc'.2 hd'.1
  · have hc' := hc
    have hd' := hd
    simp only [annulusRegion, pairRegion, e, Bool.true_eq_false, true_and, false_and, false_or,
      mem_ofPred_eq,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hc' hd'
    exact hbad hc'.2 hd'.1

open Classical in
private theorem typA_annulus_class_bound (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (μ : PtNorm 1) (t : ℝ) (k : ℕ) (hk : 0 < k) (o ō : Site)
    (J : Finset ℕ) (m : ℕ) (hJ : ∀ i ∈ J, i % 3 = m)
    (A : ℕ → Set PairSample) (hA : ∀ i ∈ J, MeasurableSet (A i))
    (hLocal : ∀ i ∈ J, IsDeterminedOutside (annulusRegion μ t k o ō (2 ^ i * k ^ 19))ᶜ (A i))
    (a u : ℝ) (ha : 0 < a) (hu : ∀ i ∈ J, pairLaw F (A i) ≤ ENNReal.ofReal (Real.exp (-a))) :
    pairLaw F {z | u ≤ ((J.filter fun i => z ∈ A i).card : ℝ)} ≤
      ENNReal.ofReal (Real.exp (-a * u) * (2 : ℝ) ^ J.card) := by
  classical
  let : IsProbabilityMeasure (pairLaw F) := by unfold pairLaw; infer_instance
  let V (i : J) : PairSample → ℝ := (A i).indicator (fun _ => 1)
  have hm (i : J) : Measurable (V i) := measurable_const.indicator (hA i i.property)
  have hi : iIndepFun V (pairLaw F) := by
    apply cxFreq_iIndepFun_of_local _ (fun i : J => annulusRegion μ t k o ō (2 ^ (i : ℕ) * k ^ 19))
      ?_ V hm ?_
    · intro i j c hc hd
      by_contra hn
      have hne : (i : ℕ) ≠ j := fun h => hn (Subtype.ext h)
      have hdj := typA_annulus_disjoint μ t k o ō hk ((hJ i i.property).trans
          (hJ j j.property).symm) hne
      exact Set.disjoint_left.mp hdj hc hd
    · intro i x y hxy
      have he := hLocal i i.property x y (fun c hc => hxy (not_not.mp hc))
      by_cases h : x ∈ A i
      · simp only [V, indicator_of_mem h, indicator_of_mem (he.mp h)]
      · simp only [V, indicator_of_notMem h, indicator_of_notMem (he.not.mp h)]
  have he (i : J) : Integrable (fun z => Real.exp (a * V i z)) (pairLaw F) := by
    have hsplit : (fun z => Real.exp (a * V i z)) =
        (A i).piecewise (fun _ => Real.exp a) (fun _ => 1) := by
      funext z
      by_cases hz : z ∈ A i
      · simp [V, hz]
      · simp [V, hz]
    rw [hsplit]
    exact
      Integrable.piecewise (hA i i.property).nullMeasurableSet (integrable_const _)
          (integrable_const _)
  have hmgf (i : J) : mgf (V i) (pairLaw F) a ≤ 2 := by
    have hsplit : (fun z => Real.exp (a * V i z)) =
        (A i).indicator (fun _ => Real.exp a) + (A i)ᶜ.indicator (fun _ => 1) := by
      funext z
      by_cases hz : z ∈ A i <;> simp [V, hz]
    unfold mgf
    rw [hsplit]
    change (∫ z, (A i).indicator (fun _ => Real.exp a) z + (A i)ᶜ.indicator (fun _ => 1) z ∂pairLaw
      F) ≤ 2
    rw [integral_add ((integrable_const _).indicator (hA i i.property))
      ((integrable_const _).indicator (hA i i.property).compl),
      integral_indicator (hA i i.property), integral_indicator (hA i i.property).compl,
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one]
    have h₁ : (pairLaw F).real (A i) ≤ Real.exp (-a) :=
      (ENNReal.toReal_le_toReal (measure_ne_top (pairLaw F) (A i)) ENNReal.ofReal_ne_top).2
        (hu i i.property) |>.trans_eq (ENNReal.toReal_ofReal (Real.exp_pos _).le)
    have h₂ : (pairLaw F).real (A i)ᶜ ≤ 1 := measureReal_le_one
    calc
      _ ≤ Real.exp (-a) * Real.exp a + 1 := by
        gcongr
      _ = 2 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]; norm_num
  let X : PairSample → ℝ := ∑ i : J, V i
  have hcount (z : PairSample) : X z = ((J.filter fun i => z ∈ A i).card : ℝ) := by
    classical
    rw [show X z = ∑ i ∈ J.attach, (A (i : ℕ)).indicator (fun _ => (1 : ℝ)) z by
      simp only [X, Finset.sum_apply, V, Finset.univ_eq_attach]]
    rw [Finset.sum_attach J (fun i => (A i).indicator (fun _ => (1 : ℝ)) z)]
    simp [Set.indicator]
  have hbound : mgf X (pairLaw F) a ≤ (2 : ℝ) ^ J.card := by
    rw [show X = ∑ i : J, V i from rfl, hi.mgf_sum hm, ← Fintype.card_coe J, ← Finset.card_univ,
      ← Finset.prod_const]
    apply Finset.prod_le_prod₀ (fun _ _ => mgf_nonneg) (fun i _ => hmgf i)
  have ht := measure_ge_le_exp_mul_mgf (X := X) (μ := pairLaw F) (t := a)
    u ha.le (hi.integrable_exp_mul_sum hm fun i _ => he i)
  simp_rw [← hcount]
  rw [← MeasureTheory.ofReal_measureReal (measure_ne_top (pairLaw F) _)]
  exact ENNReal.ofReal_le_ofReal (ht.trans (mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le))

open Classical in
/-- Uniform failure-frequency estimate for events determined by the closed exchange annuli.
Splitting the dyadic exponents modulo three keeps the annuli disjoint within each class. -/
theorem typA_annulus_failures_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (μ : PtNorm 1) (h₀ δ P : ℝ) (hh₀ : 0 < h₀) (hh₀' : h₀ < 1 / 10000)
    (hδ : 0 < δ) (hP : 0 < P) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ (t : ℝ) (o ō : Site)
      (A : ℕ → Set PairSample),
      (∀ r ∈ markRadii h₀ k, MeasurableSet (A r) ∧
        IsDeterminedOutside (annulusRegion μ t k o ō r)ᶜ (A r) ∧
        pairLaw F (A r) ≤ ENNReal.ofReal η) →
      pairLaw F {z | δ * (markRadii h₀ k).card <
        (((markRadii h₀ k).filter fun r => z ∈ A r).card : ℝ)} ≤
        ENNReal.ofReal (3 * ((k : ℝ) ^ 20) ^ (-P)) := by
  obtain ⟨c, hc, k₀, hcard⟩ := markRadii_card_ge h₀ hh₀ hh₀'
  let a := 3 * (Real.log 2 + 20 * P / c) / δ
  have ha : 0 < a := by
    dsimp [a]
    have := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
    positivity
  refine ⟨Real.exp (-a), Real.exp_pos _, ?_, max 2 k₀, ?_⟩
  · exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha)
  intro k hk t o ō A hA
  have hkpos : 0 < k := lt_of_lt_of_le (by decide : 0 < 2) ((le_max_left ..).trans hk)
  let R := markRadii h₀ k
  let f (i : ℕ) := 2 ^ i * k ^ 19
  let I := (Finset.range (k + 1)).filter (fun i => f i ∈ R)
  have hf : Function.Injective f := by
    intro x y he
    have hh : (2 : ℕ) ^ x = 2 ^ y := Nat.eq_of_mul_eq_mul_right (by positivity) he
    exact (pow_right_strictMono₀ (by decide : (1 : ℕ) < 2)).injective hh
  have hIR : I.image f = R := by
    ext r
    constructor
    · rintro hr
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
      exact (Finset.mem_filter.mp hi).2
    · intro hr
      obtain ⟨i, hi, rfl, _, _⟩ := (mem_markRadii_iff h₀ k r).mp hr
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hi), hr⟩, rfl⟩
  let J (m : ℕ) := I.filter fun i => i % 3 = m
  let u := δ * R.card / 3
  let G (m : ℕ) : Set PairSample := {z | u ≤ (((J m).filter fun i => z ∈ A (f i)).card : ℝ)}
  have hsub : {z | δ * R.card < ((R.filter fun r => z ∈ A r).card : ℝ)} ⊆
      ⋃ m ∈ Finset.range 3, G m := by
    intro z hz
    by_contra hn
    have hlt : ∀ m ∈ Finset.range 3, (((J m).filter fun i => z ∈ A (f i)).card : ℝ) < u := by
      intro m hm
      exact lt_of_not_ge (fun h => hn (Set.mem_iUnion₂.mpr ⟨m, hm, h⟩))
    let S := I.filter fun i => z ∈ A (f i)
    have hS : S.image f = R.filter fun r => z ∈ A r := by
      rw [← hIR, Finset.filter_image]
    have hsum : ∑ m ∈ Finset.range 3, ((J m).filter fun i => z ∈ A (f i)).card = S.card := by
      calc
        _ = ∑ m ∈ Finset.range 3, (S.filter fun i => i % 3 = m).card := by
          apply Finset.sum_congr rfl
          intro m _
          simp only [S, J, Finset.filter_filter, and_comm]
        _ = _ := (Finset.card_eq_sum_card_fiberwise (s := S) (t := Finset.range 3)
          (f := fun i : ℕ => i % 3)
          (fun i _ => Finset.mem_range.mpr (Nat.mod_lt i (by decide)))).symm
    have hcast : ∑ m ∈ Finset.range 3, (((J m).filter fun i => z ∈ A (f i)).card : ℝ) =
        ((R.filter fun r => z ∈ A r).card : ℝ) := by
      rw [← hS, Finset.card_image_of_injective _ hf, ← Nat.cast_sum, hsum]
    have hle := Finset.sum_le_sum (fun m hm => (hlt m hm).le)
    rw [hcast, Finset.sum_const, nsmul_eq_mul, Finset.card_range] at hle
    change δ * R.card < ((R.filter fun r => z ∈ A r).card : ℝ) at hz
    norm_num at hle
    linarith only [hle, hz, show 3 * u = δ * R.card by dsimp [u]; ring]
  have hi : I.card = R.card := by rw [← hIR, Finset.card_image_of_injective _ hf]
  have hb (m : ℕ) : pairLaw F (G m) ≤ ENNReal.ofReal (((k : ℝ) ^ 20) ^ (-P)) := by
    have hm (i : ℕ) (hi : i ∈ J m) := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
    refine (typA_annulus_class_bound F μ t k hkpos o ō (J m) m
      (fun i hi => (Finset.mem_filter.mp hi).2) (A ∘ f)
      (fun i hi => (hA _ (hm i hi)).1)
      (fun i hi => (hA _ (hm i hi)).2.1) a u ha (fun i hi => (hA _ (hm i hi)).2.2)).trans ?_
    have hJ : (J m).card ≤ R.card := (Finset.card_filter_le _ _).trans_eq hi
    have hkR : 0 < (k : ℝ) := Nat.cast_pos.mpr hkpos
    have hcR := hcard k ((le_max_right ..).trans hk)
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ Real.exp (-a * u) * (2 : ℝ) ^ R.card := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hJ) (Real.exp_pos _).le
      _ = Real.exp (-(20 * P / c) * R.card) := by
        rw [show (2 : ℝ) ^ R.card = Real.exp (R.card * Real.log 2) by
          rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)], ← Real.exp_add]
        congr 1
        dsimp [u, a]
        field_simp
        ring
      _ ≤ Real.exp (-(20 * P) * Real.log (k : ℝ)) := by
        apply Real.exp_le_exp.mpr
        calc
          _ ≤ -(20 * P / c) * (c * Real.log (k : ℝ)) :=
            mul_le_mul_of_nonpos_left hcR (neg_nonpos.mpr (by positivity))
          _ = _ := by field_simp
      _ = _ := by rw [Real.rpow_def_of_pos (pow_pos hkR _), Real.log_pow]; congr 1; ring
  calc
    _ ≤ pairLaw F (⋃ m ∈ Finset.range 3, G m) := measure_mono hsub
    _ ≤ ∑ m ∈ Finset.range 3, pairLaw F (G m) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _m ∈ Finset.range 3, ENNReal.ofReal (((k : ℝ) ^ 20) ^ (-P)) :=
      Finset.sum_le_sum fun m _ => hb m
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range, ENNReal.ofReal_mul (by
    norm_num)]; norm_num

/-- The probability and locality bounds of a passing annular test give the corresponding bounds
for its failure event. -/
theorem typA_annulus_compl (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    {A : Set PairSample} {S : Set (Bool × RCoord)} {η : ℝ} (_hη : 0 ≤ η) (hη' : η ≤ 1)
    (hA : MeasurableSet A) (hS : IsDeterminedOutside Sᶜ A)
    (hP : ENNReal.ofReal (1 - η) ≤ pairLaw F A) :
    MeasurableSet Aᶜ ∧ IsDeterminedOutside Sᶜ Aᶜ ∧ pairLaw F Aᶜ ≤ ENNReal.ofReal η := by
  let : IsProbabilityMeasure (pairLaw F) := by unfold pairLaw; infer_instance
  refine ⟨hA.compl, fun x y hxy => (hS x y hxy).not, ?_⟩
  rw [measure_compl hA (measure_ne_top (pairLaw F) A), measure_univ]
  calc
    _ ≤ 1 - ENNReal.ofReal (1 - η) := tsub_le_tsub_left hP 1
    _ = _ := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (sub_nonneg.mpr hη'),
        sub_sub_cancel]

end FPPCurvature
