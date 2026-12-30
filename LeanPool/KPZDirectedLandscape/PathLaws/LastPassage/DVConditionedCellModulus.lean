/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.PitmanGreeneEndpoint
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.PitmanExtremalDisjointness
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianMelonEntranceLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianConcreteUpperTail
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVConditionedIncrementScaling
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryBridgeRepresentationLaw
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryPassageBrownianError

/-! # DV conditioned cell modulus -/

@[expose] public section

open scoped BigOperators NNReal ENNReal
open MeasureTheory ProbabilityTheory Set

namespace PathLaws.DL

open PathLaws.LastPassage.AiryBridgeRepresentationLaw

/-- The reversed non-boundary rectangle rows have the Wiener product law,
by `rectangle_input_law` and `Provider.brownian_coordinate_law_eq`. -/
theorem rectangle_reversed_bulk_row_law (n : ℕ)
    (P : Measure (StationaryOCY.LastPassageModel (n + 1))) [hprob : IsProbabilityMeasure P]
    (hP : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hPi : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel (n + 1) => M.val i) P) :
    P.map (fun M (i : Fin (n + 1)) =>
      rectangleBrownianInput (n := ⟨n + 1, Nat.succ_pos n⟩) M i.rev.succ) =
      brownianRowLaw (n + 1) := by
  -- Every selected coordinate is a standard Wiener path.
  obtain ⟨_, hgi, hG, _⟩ := @rectangle_input_law ⟨n + 1, Nat.succ_pos n⟩ P hprob hP hPi
  have hm (i : Fin (n + 1)) : AEMeasurable
      (fun M => rectangleBrownianInput (n := ⟨n + 1, Nat.succ_pos n⟩) M i.rev.succ) P :=
    brownian_continuousPath_aemeasurable P _ (hG i.rev.succ)
  have hlaw (i : Fin (n + 1)) :
      P.map (fun M => rectangleBrownianInput (n := ⟨n + 1, Nat.succ_pos n⟩) M i.rev.succ) =
        (standardWienerPathLaw : Measure NonnegativePath) := by
    let V : ProbabilityMeasure NonnegativePath := ⟨_,
      (Measure.isProbabilityMeasure_map_iff (hm i)).2 hprob⟩
    have hv : V = standardWienerPathLaw := Provider.brownian_coordinate_law_eq V _
      (brownian_continuousPath_map P _ (hG i.rev.succ)) standardWienerPathLaw_isBrownian
    exact congrArg (fun ν : ProbabilityMeasure NonnegativePath => (ν : Measure NonnegativePath)) hv
  -- Independence survives the injective successor and reversal reindexing.
  rw [(hgi.precomp ((Fin.succ_injective _).comp Fin.rev_injective)).map_fun_eq_pi_map hm]
  change Measure.pi _ = Measure.pi _
  congr 1
  funext i
  exact hlaw i

/-- The top canonical melon readout is the last-passage value of the reversed
input rows, by `pitman_greene_endpoint_sum` and `singleton_family_lastPassage`
(DOV E:sWf-melon). -/
theorem pitman_top_eq_reversed_lastPassage (n : ℕ) (T : ℝ≥0)
    (f : Fin (n + 1) → NonnegativePath) (hzero : ∀ i, f i 0 = 0) :
    pitmanCanonicalAction f 0 T =
      lastPassage (fun j => ⟨fun s => f j.rev (Real.toNNReal s),
        (f j.rev).continuous.comp continuous_real_toNNReal⟩)
        ⟨(0, (T : ℝ)), T.coe_nonneg⟩ := by
  -- The singleton family has the ordinary last-passage value.
  obtain ⟨h, hs⟩ := singleton_family_lastPassage 0
    (fun j => ⟨fun s => f j.rev (Real.toNNReal s),
      (f j.rev).continuous.comp continuous_real_toNNReal⟩)
    ⟨(0, (T : ℝ)), T.coe_nonneg⟩
  -- Greene's endpoint identity identifies that value with the top readout.
  have hg := pitman_greene_endpoint_sum n 1 (by omega) 0 T f hzero
  rw [Fin.sum_univ_one] at hg
  exact hg.symm.trans hs

/-- The reversed melon at unit time has the unit chamber entrance marginal,
by `brownianMelonLaw_reversed_entranceWindow` and
`brownianChamberEntranceWindow_endpoint` (DOV SS:brownian). -/
theorem brownianMelonLaw_unit_chamber_marginal (n : ℕ) :
    (brownianMelonLaw n : Measure (Fin n → NonnegativePath)).map
      (fun w i => w i.rev 1) =
    (brownianChamberEntranceMeasure n 1).map
      (Subtype.val : BrownianChamber n → Fin n → ℝ) := by
  let R := fun w : Fin n → NonnegativePath =>
    brownianChamberEntranceGlobalRestrict 1 0 (by norm_num)
      (brownianChamberEntrancePositiveRestrict (fun i => w i.rev))
  have hR : Measurable R :=
    ((measurable_brownianChamberEntranceGlobalRestrict 1 0 (by norm_num)).comp
      (measurable_brownianChamberEntrancePositiveRestrict n)).comp
        (Measurable.of_eval fun i => measurable_pi_apply i.rev)
  have hE : Measurable (brownianChamberEndpoint (n := n) 0) :=
    Measurable.of_eval fun i =>
      (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
  have h := congrArg (fun μ => μ.map (brownianChamberEndpoint (n := n) 0))
    (brownianMelonLaw_reversed_entranceWindow n 1 0 (by norm_num))
  rw [Measure.map_map hE hR, brownianChamberEntranceWindow_endpoint n 1 0 (by norm_num)] at h
  have hread : brownianChamberEndpoint (n := n) 0 ∘ R = fun w i => w i.rev 1 := by
    funext w i
    change (w i.rev) ⟨(1 : ℝ) + 0, by positivity⟩ = (w i.rev) 1
    congr 1
    apply NNReal.eq
    exact add_zero (1 : ℝ)
  rw [hread] at h
  simpa only [add_zero] using h

/-- The highest coordinate of the unit chamber marginal has the law of the
Pitman top at time one, by `brownianMelonLaw_unit_chamber_marginal`. -/
theorem brownianChamber_unit_top_law (n : ℕ) :
    (brownianChamberEntranceMeasure (n + 1) 1).map
      (fun x => x.val (Fin.last n)) =
    (brownianRowLaw (n + 1) : Measure (Fin (n + 1) → NonnegativePath)).map
      (fun f => pitmanCanonicalAction f 0 1) := by
  -- Project the reversed entrance vector to its last coordinate.
  have h := congrArg (fun μ : Measure (Fin (n + 1) → ℝ) =>
    μ.map (fun x => x (Fin.last n))) (brownianMelonLaw_unit_chamber_marginal (n + 1))
  have hm : Measurable (fun w : Fin (n + 1) → NonnegativePath => fun i : Fin (n + 1) => w i.rev 1)
    :=
    Measurable.of_eval fun i => (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i.rev)
  rw [Measure.map_map (measurable_pi_apply _) hm,
    Measure.map_map (measurable_pi_apply _) measurable_subtypeVal] at h
  -- The melon is the pushforward of independent Wiener rows.
  rw [brownianMelonLaw, ProbabilityMeasure.toMeasure_map] at h
  simp only [Function.comp_def, Fin.rev_last] at h
  have ht : Measurable (fun w : Fin (n + 1) → NonnegativePath => w 0 1) :=
    (ContinuousMap.measurable_eval _).comp (measurable_pi_apply 0)
  rw [Measure.map_map ht
      continuous_pitmanCanonicalAction.measurable] at h
  exact h.symm

/-- The rectangle bulk passage has the unit chamber top law, by
`rectangle_reversed_bulk_row_law` and `pitman_top_eq_reversed_lastPassage`. -/
theorem rectangle_bulk_unit_chamber_top_law (n : ℕ)
    (P : Measure (StationaryOCY.LastPassageModel (n + 1))) [hprob : IsProbabilityMeasure P]
    (hP : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hPi : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel (n + 1) => M.val i) P) :
    (rectangleBrownianInputLaw ⟨n + 1, Nat.succ_pos n⟩ P).map
      (shortExitBulkValue ⟨n + 1, Nat.succ_pos n⟩ 0 1 zero_le) =
    (brownianChamberEntranceMeasure (n + 1) 1).map
      (fun x => x.val (Fin.last n)) := by
  let N : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
  let G := fun M i => rectangleBrownianInput (n := N) M i
  let F := fun M (i : Fin (n + 1)) => G M i.rev.succ
  obtain ⟨_, hi, hG, _⟩ := @rectangle_input_law N P hprob hP hPi
  have hm : AEMeasurable G P := AEMeasurable.of_eval fun i =>
    brownian_continuousPath_aemeasurable P _ (hG i)
  have hf : AEMeasurable F P := AEMeasurable.of_eval fun i =>
    brownian_continuousPath_aemeasurable P _ (hG i.rev.succ)
  have hmap : P.map G = rectangleBrownianInputLaw N P :=
    hi.map_fun_eq_pi_map (fun i => brownian_continuousPath_aemeasurable P _ (hG i))
  have hz : ∀ᵐ M ∂P, ∀ i, F M i 0 = 0 :=
    ae_all_iff.mpr fun i => (hG i.rev.succ).eval_zero_ae_eq_zero
  have he : (fun M => shortExitBulkValue N 0 1 zero_le (G M)) =ᵐ[P]
      (fun M => pitmanCanonicalAction (F M) 0 1) := by
    filter_upwards [hz] with M hzero
    rw [pitman_top_eq_reversed_lastPassage n 1 (F M) hzero]
    rw [← forwardRowsPassage_eq_rectangle_bulk n 1 (G M)]
    unfold forwardRowsPassage
    congr 1
    funext i
    apply ContinuousMap.ext
    intro t
    simp only [F, Fin.rev_rev, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  have ht' : Measurable (fun w : Fin (n + 1) → NonnegativePath => w 0 1) :=
    (ContinuousMap.measurable_eval _).comp (measurable_pi_apply 0)
  have ht : Measurable (fun f : Fin (n + 1) → NonnegativePath =>
      pitmanCanonicalAction f 0 1) :=
    ht'.comp continuous_pitmanCanonicalAction.measurable
  calc
    _ = P.map (fun M => shortExitBulkValue N 0 1 zero_le (G M)) := by
      rw [← hmap, AEMeasurable.map_map_of_aemeasurable
        (measurable_shortExitBulkValue N 0 1 zero_le).aemeasurable hm]
      rfl
    _ = P.map (fun M => pitmanCanonicalAction (F M) 0 1) := Measure.map_congr he
    _ = (P.map F).map (fun f => pitmanCanonicalAction f 0 1) := by
      rw [AEMeasurable.map_map_of_aemeasurable
        ht.aemeasurable hf]
      rfl
    _ = _ := by rw [rectangle_reversed_bulk_row_law n P hP hPi, ← brownianChamber_unit_top_law]

/-- The rectangle-to-chamber transfer supplies the unit-time top-line tail input
for the split in Dauvergne–Virág (21)–(23), from
`brownian_bulk_upper_tail_quadratic` (`cor:BDPfinitenbound`). -/
theorem brownianChamber_unit_top_upper_tail (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    (brownianChamberEntranceMeasure (n + 1) 1).real
      {z | 2 * Real.sqrt (n + 1 : ℝ) + x ≤ z.val (Fin.last n)} ≤
      Real.exp (-(x ^ 2 / 2)) := by
  -- Construct independent two-sided coordinates and lift them to the stationary model.
  obtain ⟨Q, hQ, hIndep, hBrownian⟩ := exists_independent_two_sided_brownian_coordinates_aux
  let : IsProbabilityMeasure Q := hQ
  let B : ℤ → (ℕ → C(ℝ, ℝ)) → C(ℝ, ℝ) := fun i b => b (Equiv.intEquivNat i)
  have hB (i : ℤ) : IsTwoSidedBrownianReal (B i) Q := hBrownian _
  have hBI : iIndepFun B Q := hIndep.precomp Equiv.intEquivNat.injective
  obtain ⟨P, hprob, hP, hPi⟩ := brownian_public_reference_model_law Q B hB hBI (n + 1)
  let : IsProbabilityMeasure P := hprob
  -- Transfer the upper-tail event across the checked equality of scalar laws.
  let S : Set ℝ := {y | 2 * Real.sqrt (n + 1 : ℝ) + x ≤ y}
  have hS : MeasurableSet S := measurableSet_Ici
  have he := congrArg (fun μ : Measure ℝ => μ.real S)
    (rectangle_bulk_unit_chamber_top_law n P hP hPi)
  have hc : Measurable (fun z : BrownianChamber (n + 1) => z.val (Fin.last n)) :=
    (measurable_pi_apply _).comp measurable_subtypeVal
  rw [measureReal_def, measureReal_def,
    Measure.map_apply (measurable_shortExitBulkValue ⟨n + 1, Nat.succ_pos n⟩ 0 1 zero_le) hS,
    Measure.map_apply hc hS] at he
  have ht : (rectangleBrownianInputLaw ⟨n + 1, Nat.succ_pos n⟩ P).real
    {g | 2 * Real.sqrt (n + 1 : ℝ) + x ≤
      shortExitBulkValue ⟨n + 1, Nat.succ_pos n⟩ 0 1 zero_le g} ≤
      Real.exp (-(x ^ 2 / 2)) := by
    simp only [shortExitBulkValue, shortExitBulkProfiles, shortExitInterval, NNReal.coe_zero]
    have ht0 := @brownian_bulk_upper_tail_quadratic ⟨n + 1, Nat.succ_pos n⟩ 1
      (by norm_num) x hx P hprob hP hPi
    change (rectangleBrownianInputLaw ⟨n + 1, Nat.succ_pos n⟩ P).real
      {g | 2 * Real.sqrt (((n + 1 : ℕ) : ℝ) * (1 : ℝ)) + x ≤
        lastPassage (rateOneVerticalProfiles ⟨n + 1, Nat.succ_pos n⟩ g
          ⟨n, by change n < n + 1 + 1; omega⟩) (horizontalInterval 1 (by norm_num))} ≤ _ at ht0
    change (rectangleBrownianInputLaw ⟨n + 1, Nat.succ_pos n⟩ P).real
      {g | 2 * Real.sqrt (n + 1 : ℝ) + x ≤
        lastPassage (rateOneVerticalProfiles ⟨n + 1, Nat.succ_pos n⟩ g
          ⟨n, by change n < n + 1 + 1; omega⟩) ⟨(0, 1), by norm_num⟩} ≤ _
    simpa only [mul_one, Nat.cast_add, Nat.cast_one, horizontalInterval,
      NNReal.coe_one] using ht0
  simp only [S, Set.preimage_ofPred_eq] at he
  rw [measureReal_def] at ht ⊢
  rw [← he]
  exact ht

/-- The unit chamber top has the rank-dependent Gaussian tail from the
large- and small-threshold split in Dauvergne–Virág (21)–(23), by
`brownianChamber_unit_top_upper_tail`. -/
theorem brownianChamber_unit_top_rank_tail (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    (brownianChamberEntranceMeasure (n + 1) 1).real
      {z | x ≤ z.val (Fin.last n)} ≤
      Real.exp (2 * (n + 1 : ℝ) - x ^ 2 / 4) := by
  let d : ℝ := (n + 1 : ℝ)
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hs : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  have hs2 : (Real.sqrt d) ^ 2 = d := Real.sq_sqrt hd
  by_cases h : x ≤ 2 * Real.sqrt d
  · -- Below the typical scale the probability bound is simply one.
    let : IsProbabilityMeasure (brownianChamberEntranceMeasure (n + 1) 1) :=
      brownianChamberEntranceMeasure_isProbabilityMeasure _ _ (by norm_num)
    have he : 0 ≤ 2 * d - x ^ 2 / 4 := by nlinarith [sq_nonneg (2 * Real.sqrt d - x)]
    exact le_trans measureReal_le_one (Real.one_le_exp he)
  · -- Above that scale apply the centered quadratic tail and complete the square.
    have hx' : 0 ≤ x - 2 * Real.sqrt d := by linarith
    have ht := brownianChamber_unit_top_upper_tail n (x - 2 * Real.sqrt d) hx'
    have he : -( (x - 2 * Real.sqrt d) ^ 2 / 2) ≤ 2 * d - x ^ 2 / 4 := by
      nlinarith [sq_nonneg (x - 4 * Real.sqrt d)]
    have hset : {z : BrownianChamber (n + 1) |
        2 * Real.sqrt (n + 1 : ℝ) + (x - 2 * Real.sqrt d) ≤ z.val (Fin.last n)} =
        {z | x ≤ z.val (Fin.last n)} := by
      ext z
      simp only [Set.mem_ofPred_eq, d]
      constructor <;> intro hz <;> linarith
    rw [hset] at ht
    exact le_trans ht (Real.exp_le_exp.mpr he)

/-- The two time-one entrance coordinates obey the half-threshold union bound
in the paragraph following Dauvergne–Virág (23), by
`brownianChamber_unit_top_rank_tail`. -/
theorem brownianChamber_unit_top_sum_tail (k l : ℕ) (A B h a : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hAh : A ≤ Real.sqrt h)
    (hBh : B ≤ Real.sqrt h) (ha : 0 ≤ a) :
    ((brownianChamberEntranceMeasure (k + 1) 1).prod
      (brownianChamberEntranceMeasure (l + 1) 1)).real
      {p | a * Real.sqrt h < A * p.1.val (Fin.last k) + B * p.2.val (Fin.last l)} ≤
      Real.exp (2 * (k + 1 : ℝ) - (a / 2) ^ 2 / 4) +
        Real.exp (2 * (l + 1 : ℝ) - (a / 2) ^ 2 / 4) := by
  let μ := brownianChamberEntranceMeasure (k + 1) 1
  let ν := brownianChamberEntranceMeasure (l + 1) 1
  let : IsProbabilityMeasure μ := brownianChamberEntranceMeasure_isProbabilityMeasure _ _ (by
    norm_num)
  let : IsProbabilityMeasure ν := brownianChamberEntranceMeasure_isProbabilityMeasure _ _ (by
    norm_num)
  let S : Set (BrownianChamber (k + 1)) := {z | a / 2 ≤ z.val (Fin.last k)}
  let U : Set (BrownianChamber (l + 1)) := {z | a / 2 ≤ z.val (Fin.last l)}
  have hsub : {p : BrownianChamber (k + 1) × BrownianChamber (l + 1) |
      a * Real.sqrt h < A * p.1.val (Fin.last k) + B * p.2.val (Fin.last l)} ⊆
      (S ×ˢ Set.univ) ∪ (Set.univ ×ˢ U) := by
    intro p hp
    by_contra hn
    have h₁ : p.1.val (Fin.last k) ≤ a / 2 := by
      by_contra ht
      exact hn (Or.inl ⟨le_of_lt (lt_of_not_ge ht), Set.mem_univ _⟩)
    have h₂ : p.2.val (Fin.last l) ≤ a / 2 := by
      by_contra ht
      exact hn (Or.inr ⟨Set.mem_univ _, le_of_lt (lt_of_not_ge ht)⟩)
    have h₃ := mul_le_mul_of_nonneg_left h₁ hA
    have h₄ := mul_le_mul_of_nonneg_left h₂ hB
    have h₅ := mul_le_mul_of_nonneg_right hAh (show 0 ≤ a / 2 by positivity)
    have h₆ := mul_le_mul_of_nonneg_right hBh (show 0 ≤ a / 2 by positivity)
    change a * Real.sqrt h < _ at hp
    nlinarith
  calc
    _ ≤ (μ.prod ν).real ((S ×ˢ Set.univ) ∪ (Set.univ ×ˢ U)) :=
      measureReal_mono hsub (by finiteness)
    _ ≤ (μ.prod ν).real (S ×ˢ Set.univ) + (μ.prod ν).real (Set.univ ×ˢ U) :=
      measureReal_union_le _ _
    _ = μ.real S + ν.real U := by
      rw [measureReal_prod_prod, measureReal_prod_prod]
      simp only [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one, one_mul]
    _ ≤ _ := add_le_add (brownianChamber_unit_top_rank_tail k (a / 2) (by positivity))
      (brownianChamber_unit_top_rank_tail l (a / 2) (by positivity))

/-- The two bridge scaling coefficients in Dauvergne–Virág (18) are at
most the square root of the elapsed time. -/
theorem dv_conditioned_increment_coefficients (T s h : ℝ)
    (hT : 0 < T) (hsT : s < T) (hh : 0 ≤ h)
    (hhq : h ≤ T - s) :
    (h / (T - s) * Real.sqrt (s * (T - s) / T) ≤ Real.sqrt h) ∧
    (Real.sqrt (h * ((T - s) - h) / (T - s)) ≤ Real.sqrt h) := by
  let q := T - s
  have hq : 0 < q := by dsimp [q]; linarith
  have hqbound : s * q / T ≤ q := by
    apply (div_le_iff₀ hT).2
    dsimp [q]
    nlinarith
  have hratio : 0 ≤ h / q := div_nonneg hh hq.le
  have hratioq : h / q ≤ 1 := (div_le_one₀ hq).2 (by simpa [q] using hhq)
  have hrq : h / q * q = h := div_mul_cancel₀ h (ne_of_gt hq)
  have hsqr : Real.sqrt (s * q / T) ≤ Real.sqrt q := Real.sqrt_le_sqrt hqbound
  have hrootq := Real.sq_sqrt hq.le
  have hrooth := Real.sq_sqrt hh
  have hposq := Real.sqrt_nonneg q
  have hposh := Real.sqrt_nonneg h
  have hrroot : h / q * Real.sqrt q ≤ Real.sqrt h := by
    have hsqratio : (h / q) ^ 2 ≤ h / q := by nlinarith
    have hsqmul := mul_le_mul_of_nonneg_right hsqratio hq.le
    nlinarith [sq_nonneg (h / q * Real.sqrt q - Real.sqrt h)]
  constructor
  · exact le_trans (mul_le_mul_of_nonneg_left hsqr hratio) hrroot
  · apply Real.sqrt_le_sqrt
    apply (div_le_iff₀ hq).2
    nlinarith
private theorem monotone_upper_ray_indicator (b : ℝ) :
    Monotone ((Ioi b).indicator (1 : ℝ → ℝ≥0∞)) := by
  intro x y hxy
  by_cases hx : x ∈ Ioi b
  · have hy : y ∈ Ioi b := lt_of_lt_of_le hx hxy
    rw [indicator_of_mem hx, indicator_of_mem hy]
    exact le_rfl
  · rw [indicator_of_notMem hx]
    exact zero_le
private theorem lintegral_upper_ray_eq_map {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (g : Ω → ℝ) (hg : Measurable g) (b : ℝ) :
    (∫⁻ x, (Ioi b).indicator (1 : ℝ → ℝ≥0∞) (g x) ∂μ) = (μ.map g) (Ioi b) := by
  have hf : Measurable ((Ioi b).indicator (1 : ℝ → ℝ≥0∞)) :=
    measurable_const.indicator measurableSet_Ioi
  rw [← lintegral_map hf hg, lintegral_indicator_one measurableSet_Ioi]

private theorem mass_le_of_measureReal_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (S : Set Ω) (b : ℝ)
    (hb : μ.real S ≤ b) : μ S ≤ ENNReal.ofReal b := by
  calc
    μ S = ENNReal.ofReal (μ.real S) := (ENNReal.ofReal_toReal (measure_ne_top μ S)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hb

private theorem unit_top_sum_map_tail (k l n : ℕ) (hk : k ≤ n) (hl : l ≤ n)
    (A B h a : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hAh : A ≤ Real.sqrt h)
    (hBh : B ≤ Real.sqrt h) (ha : 0 ≤ a) :
    (((brownianChamberEntranceMeasure (k + 1) 1).prod
      (brownianChamberEntranceMeasure (l + 1) 1)).map
      (fun p => A * p.1.val (Fin.last k) + B * p.2.val (Fin.last l))) (Ioi (a * Real.sqrt h)) ≤
      ENNReal.ofReal (2 * Real.exp (2 * (n + 1 : ℝ) - a ^ 2 / 16)) := by
  let : IsProbabilityMeasure (brownianChamberEntranceMeasure (k + 1) 1) :=
    brownianChamberEntranceMeasure_isProbabilityMeasure _ _ (by norm_num)
  let : IsProbabilityMeasure (brownianChamberEntranceMeasure (l + 1) 1) :=
    brownianChamberEntranceMeasure_isProbabilityMeasure _ _ (by norm_num)
  have htop (j : ℕ) : Measurable (fun z : BrownianChamber (j + 1) => z.val (Fin.last j)) :=
    (measurable_pi_apply _).comp measurable_subtypeVal
  have hm : Measurable (fun p : BrownianChamber (k + 1) × BrownianChamber (l + 1) =>
      A * p.1.val (Fin.last k) + B * p.2.val (Fin.last l)) :=
    (measurable_const.mul ((htop k).comp measurable_fst)).add
      (measurable_const.mul ((htop l).comp measurable_snd))
  rw [Measure.map_apply hm measurableSet_Ioi]
  apply mass_le_of_measureReal_le
  refine (brownianChamber_unit_top_sum_tail k l A B h a hA hB hAh hBh ha).trans ?_
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk
  have hln : (l : ℝ) ≤ n := by exact_mod_cast hl
  conv_rhs => rw [two_mul]
  exact add_le_add (Real.exp_le_exp.mpr (by nlinarith only [hkn]))
    (Real.exp_le_exp.mpr (by nlinarith only [hln]))
/-- The signed strict-pin increment tail at an interior start in
Dauvergne–Virág Lemma 3.2, using the independent sum in (18)–(19). -/
theorem dv_conditioned_signed_increment_tail {n : ℕ} (T s : ℝ≥0) (hT : (0 : ℝ) < T)
    (hs : (0 : ℝ) < s) (hsT : s < T) (h : ℝ) (hh : 0 < h) (ht : (s : ℝ) + h ≤ T)
    (x y : Fin (n + 1) → ℝ) (hx : StrictMono x) (hy : StrictMono y)
    (r : Fin (n + 1)) (upper : Bool) (a : ℝ) (ha : 0 ≤ a) :
    let u : Icc (0 : ℝ) (T : ℝ) := ⟨s, s.coe_nonneg, hsT.le⟩
    let v : Icc (0 : ℝ) (T : ℝ) := ⟨(s : ℝ) + h, by positivity, ht⟩
    let σ : ℝ := if upper then 1 else -1
    (orderedBrownianBridgeKernel T hT x ⟨y, hy⟩)
      {X | a * Real.sqrt h < σ * (X r v - X r u - (y r - x r) * h / T)} ≤
      ENNReal.ofReal (2 * Real.exp (2 * (n + 1 : ℝ) - a ^ 2 / 16)) := by
  intro u v σ
  let q := T - s
  have hq : (0 : ℝ) < q := by exact_mod_cast tsub_pos_iff_lt.mpr hsT
  have hqval : (q : ℝ) = (T : ℝ) - s := NNReal.coe_sub hsT.le
  let w : Icc (0 : ℝ) (q : ℝ) := ⟨h, hh.le, by rw [hqval]; linarith⟩
  let b := a * Real.sqrt h
  let g := fun X : Fin (n + 1) → C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
    σ * (X r v - X r u - (y r - x r) * h / T)
  let F := fun p : ℝ × ℝ => h / (q : ℝ) * p.1 + p.2
  have he (t : Icc (0 : ℝ) (T : ℝ)) :
      Measurable (fun X : Fin (n + 1) → C(Icc (0 : ℝ) (T : ℝ), ℝ) => X r t) :=
    (ContinuousMap.measurable_eval t).comp (measurable_pi_apply r)
  have hg : Measurable g :=
    measurable_const.mul (((he v).sub (he u)).sub measurable_const)
  have hF : Measurable F := (measurable_const.mul measurable_fst).add measurable_snd
  -- Test stochastic comparison with the increasing indicator of the upper ray.
  have hc := dv_conditioned_signed_increment_le T s hT hs hsT h hh ht x y hx hy r upper
    ((Ioi b).indicator 1) (measurable_const.indicator measurableSet_Ioi)
    (monotone_upper_ray_indicator b)
  dsimp only at hc
  change (∫⁻ X, (Ioi b).indicator 1 (g X) ∂orderedBrownianBridgeKernel T hT x ⟨y, hy⟩) ≤
    ∫⁻ p, (Ioi b).indicator 1 (F p) ∂_ at hc
  rw [lintegral_upper_ray_eq_map _ _ hg, lintegral_upper_ray_eq_map _ _ hF] at hc
  rw [Measure.map_apply hg measurableSet_Ioi] at hc
  refine hc.trans ?_
  -- Both elapsed-time coefficients are nonnegative and at most the square root of h.
  let A := h / (q : ℝ) * Real.sqrt ((s : ℝ) * q / T)
  let B := Real.sqrt (h * ((q : ℝ) - h) / q)
  have hA : 0 ≤ A := mul_nonneg (div_nonneg hh.le hq.le) (Real.sqrt_nonneg _)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hsT' : (s : ℝ) < T := hsT
  have hcoeff : A ≤ Real.sqrt h ∧ B ≤ Real.sqrt h := by
    simpa only [A, B, hqval] using
      dv_conditioned_increment_coefficients T s h hT hsT' hh.le (by linarith)
  have hr : r.val ≤ n := Nat.le_of_lt_succ r.isLt
  have hrev : r.rev.val ≤ n := Nat.le_of_lt_succ r.rev.isLt
  -- The two signs exchange the ranks of the entrance factors.
  cases upper
  · simp only [Bool.false_eq_true, ite_false]
    dsimp only [F]
    rw [dv_conditioned_lower_comparator_map r T q hT hq u w]
    simpa only [b, A, B, u, w, Subtype.coe_mk, hqval] using
      unit_top_sum_map_tail _ _ n hr hrev A B h a hA hB hcoeff.1 hcoeff.2 ha
  · simp only [ite_true]
    dsimp only [F]
    rw [dv_conditioned_upper_comparator_map r T q hT hq u w]
    simpa only [b, A, B, u, w, Subtype.coe_mk, hqval] using
      unit_top_sum_map_tail _ _ n hrev hr A B h a hA hB hcoeff.1 hcoeff.2 ha

private theorem initial_comparator_map_tail (k n : ℕ) (hk : k ≤ n) (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (t : Icc (0 : ℝ) (T : ℝ)) (upper : Bool)
    (a : ℝ) (ha : 0 ≤ a) :
    let C : ProbabilityMeasure ℝ := if upper then
      (dvCoalescedBridge (k + 1) T hT).map (fun X => X (Fin.last k) t)
      else (dvCoalescedBridge (k + 1) T hT).map (fun X => -X 0 t)
    (C : Measure ℝ) (Ioi (a * Real.sqrt t)) ≤
      ENNReal.ofReal (2 * Real.exp (2 * (n + 1 : ℝ) - a ^ 2 / 16)) := by
  intro C
  let μ := brownianChamberEntranceMeasure (k + 1) 1
  let : IsProbabilityMeasure μ := brownianChamberEntranceMeasure_isProbabilityMeasure _ _ (by
    norm_num)
  let B := Real.sqrt ((t : ℝ) * (T - t) / T)
  have hmap : (C : Measure ℝ) = μ.map (fun z => B * z.val (Fin.last k)) :=
    dvCoalescedBridge_signed_eval_map_all k T hT t upper
  have hm : Measurable (fun z : BrownianChamber (k + 1) => B * z.val (Fin.last k)) :=
    measurable_const.mul ((measurable_pi_apply _).comp measurable_subtypeVal)
  rw [hmap, Measure.map_apply hm measurableSet_Ioi]
  -- The single bridge coefficient is bounded by the elapsed-time scale, including at the pins.
  have hB : B ≤ Real.sqrt t := by
    apply Real.sqrt_le_sqrt
    apply (div_le_iff₀ hT).2
    nlinarith [sq_nonneg (t : ℝ)]
  have hsub : (fun z : BrownianChamber (k + 1) => B * z.val (Fin.last k)) ⁻¹'
      Ioi (a * Real.sqrt t) ⊆ {z | a ≤ z.val (Fin.last k)} := by
    intro z hz
    change a * Real.sqrt t < B * z.val (Fin.last k) at hz
    exact le_of_lt (lt_of_not_ge fun hle =>
      (not_lt_of_ge ((mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hB ha))) (by simpa only [mul_comm a] using hz))
  refine (measure_mono hsub).trans (mass_le_of_measureReal_le μ _ _ ?_)
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk
  refine (brownianChamber_unit_top_rank_tail k a ha).trans ?_
  calc
    _ ≤ Real.exp (2 * (n + 1 : ℝ) - a ^ 2 / 16) :=
      Real.exp_le_exp.mpr (by nlinarith only [hkn, sq_nonneg a])
    _ ≤ _ := by linarith only [Real.exp_pos (2 * (n + 1 : ℝ) - a ^ 2 / 16)]

/-- At the initial pin, the signed increment tail in Dauvergne–Virág
Lemma 3.2 follows from a single coalesced bridge readout. -/
theorem dv_conditioned_initial_increment_tail {n : ℕ} (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (x y : Fin (n + 1) → ℝ) (hx : StrictMono x) (hy : StrictMono y)
    (r : Fin (n + 1)) (t : Icc (0 : ℝ) (T : ℝ)) (upper : Bool) (a : ℝ) (ha : 0 ≤ a) :
    let σ : ℝ := if upper then 1 else -1
    (orderedBrownianBridgeKernel T hT x ⟨y, hy⟩)
      {X | a * Real.sqrt t < σ * (X r t - x r - (y r - x r) * (t : ℝ) / T)} ≤
      ENNReal.ofReal (2 * Real.exp (2 * (n + 1 : ℝ) - a ^ 2 / 16)) := by
  intro σ
  let b := a * Real.sqrt t
  let g := fun X : Fin (n + 1) → C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
    σ * (X r t - x r - (y r - x r) * (t : ℝ) / T)
  have hg : Measurable g := measurable_const.mul
    ((((ContinuousMap.measurable_eval t).comp (measurable_pi_apply r)).sub
      measurable_const).sub measurable_const)
  -- At time zero the centered value vanishes, leaving a single signed comparison.
  have hc := dv_conditioned_initial_increment_le T hT x y hx hy r t upper
    ((Ioi b).indicator 1) (measurable_const.indicator measurableSet_Ioi)
    (monotone_upper_ray_indicator b)
  dsimp only at hc
  change (∫⁻ X, (Ioi b).indicator 1 (g X) ∂orderedBrownianBridgeKernel T hT x ⟨y, hy⟩) ≤ _ at hc
  rw [lintegral_upper_ray_eq_map _ _ hg, lintegral_indicator_one measurableSet_Ioi,
    Measure.map_apply hg measurableSet_Ioi] at hc
  refine hc.trans ?_
  cases upper
  · exact initial_comparator_map_tail _ n (Nat.le_of_lt_succ r.rev.isLt) T hT t false a ha
  · exact initial_comparator_map_tail _ n (Nat.le_of_lt_succ r.isLt) T hT t true a ha
/-- On the ordered variance-two bridge law, either signed chord-centered
increment has the Gaussian tail of Dauvergne–Virág Lemma 3.2 after spatial scaling. -/
theorem dv_varianceTwo_signed_increment_tail {n : ℕ} (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (x y : {z : Fin (n + 1) → ℝ // StrictMono z})
    (u v : Icc (0 : ℝ) (T : ℝ)) (huv : (u : ℝ) < v)
    (r : Fin (n + 1)) (upper : Bool) (a : ℝ) (ha : 0 ≤ a) :
    let h : ℝ := (v : ℝ) - u
    let σ : ℝ := if upper then 1 else -1
    varianceTwoBridgeLaw T hT x y
      {X | a * Real.sqrt h < σ * (X r v - X r u - (y.val r - x.val r) * h / T)} ≤
      ENNReal.ofReal (2 * Real.exp (2 * (n + 1 : ℝ) - a ^ 2 / 32)) := by
  intro h σ
  let c := Real.sqrt 2
  have hc : 0 < c := Real.sqrt_pos.2 (by norm_num)
  let x' := fun i => x.val i / c
  let y' := fun i => y.val i / c
  have hx' : StrictMono x' := fun _ _ hij => div_lt_div_of_pos_right (x.property hij) hc
  have hy' : StrictMono y' := fun _ _ hij => div_lt_div_of_pos_right (y.property hij) hc
  let μ := orderedBrownianBridgeKernel T hT x' ⟨y', hy'⟩
  have hm : Measurable (fun X : Fin (n + 1) → C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
      fun i => c • X i) :=
    Measurable.of_eval fun i => (measurable_const_smul c).comp (measurable_pi_apply i)
  have he (t : Icc (0 : ℝ) (T : ℝ)) :
      Measurable (fun X : Fin (n + 1) → C(Icc (0 : ℝ) (T : ℝ), ℝ) => X r t) :=
    (ContinuousMap.measurable_eval t).comp (measurable_pi_apply r)
  -- Push back the event by the actual scaling map, scaling both path and chord.
  have hmap : varianceTwoBridgeLaw T hT x y = μ.map (fun X i => c • X i) :=
    varianceTwoBridgeLaw_eq_map_orderedBrownianBridgeKernel T hT x y
  have hE : MeasurableSet
      {X : Fin (n + 1) → C(Icc (0 : ℝ) (T : ℝ), ℝ) | a * Real.sqrt h < σ *
          (X r v - X r u - (y.val r -
        x.val r) * h / T)} :=
    measurableSet_lt measurable_const
      (measurable_const.mul (((he v).sub (he u)).sub measurable_const))
  rw [hmap, Measure.map_apply hm hE]
  have hevent : (fun X : Fin (n + 1) → C(Icc (0 : ℝ) (T : ℝ), ℝ) => fun i => c • X i) ⁻¹'
      {X | a * Real.sqrt h < σ * (X r v - X r u - (y.val r - x.val r) * h / T)} =
      {X | (a / c) * Real.sqrt h < σ * (X r v - X r u - (y' r - x' r) * h / T)} := by
    ext X
    simp only [mem_preimage, mem_ofPred_eq, smul_apply, smul_eq_mul]
    conv_rhs => rw [← mul_lt_mul_iff_right₀ hc]
    have hchord : c * ((y' r - x' r) * h / T) = (y.val r - x.val r) * h / T := by
      dsimp [x', y']
      field_simp [hc.ne']
    rw [show c * (a / c * Real.sqrt h) = a * Real.sqrt h by field_simp [hc.ne']]
    rw [show c * (σ * (X r v - X r u - (y' r - x' r) * h / T)) =
      σ * (c * X r v - c * X r u - (y.val r - x.val r) * h / T) by
        rw [mul_left_comm c σ, mul_sub c, mul_sub c, hchord]]
  rw [hevent]
  have ha' : 0 ≤ a / c := div_nonneg ha hc.le
  have hsq : c ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hexp : (a / c) ^ 2 / 16 = a ^ 2 / 32 := by rw [div_pow, hsq]; ring
  rw [← hexp]
  by_cases hu : (u : ℝ) = 0
  · -- Use the almost-sure initial pin to identify the increment with the initial-time event.
    have hu' : u = ⟨0, le_rfl, hT.le⟩ := Subtype.ext hu
    have hh : h = (v : ℝ) := by simp only [h, hu, sub_zero]
    rw [hh]
    have hmass : μ {X | (a / c) * Real.sqrt v <
        σ * (X r v - X r u - (y' r - x' r) * (v : ℝ) / T)} =
        μ {X | (a / c) * Real.sqrt v <
          σ * (X r v - x' r - (y' r - x' r) * (v : ℝ) / T)} := by
      apply measure_congr
      filter_upwards [ae_orderedBrownianBridgeKernel T hT x' ⟨y', hy'⟩] with X hX
      simp only [hu', hX.1 r]
    rw [hmass]
    exact dv_conditioned_initial_increment_tail T hT x' y' hx' hy' r v upper (a / c) ha'
  · -- An interior start uses the independent sum bound, also at the right pin.
    let s : ℝ≥0 := ⟨u, u.property.1⟩
    have hs : (0 : ℝ) < s := lt_of_le_of_ne u.property.1 (Ne.symm hu)
    have hsT : s < T := by exact_mod_cast (lt_of_lt_of_le huv v.property.2 : (s : ℝ) < T)
    have hh : 0 < h := sub_pos.mpr huv
    have hadd : (s : ℝ) + h = v := by change (u : ℝ) + ((v : ℝ) - u) = v; ring
    have ht : (s : ℝ) + h ≤ T := hadd.trans_le v.property.2
    have hv' : (⟨(s : ℝ) + h, by positivity, ht⟩ : Icc (0 : ℝ) (T : ℝ)) = v :=
      Subtype.ext hadd
    have hb := dv_conditioned_signed_increment_tail T s hT hs hsT h hh ht x' y' hx' hy'
      r upper (a / c) ha'
    dsimp only at hb
    rw [hv'] at hb
    exact hb

/-- The two signed tails give the strict-pin variance-two absolute increment
bound in Dauvergne–Virág Lemma 3.2. -/
theorem dv_varianceTwo_abs_increment_tail {n : ℕ} (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (x y : {z : Fin (n + 1) → ℝ // StrictMono z})
    (u v : Icc (0 : ℝ) (T : ℝ)) (huv : (u : ℝ) < v)
    (r : Fin (n + 1)) (a : ℝ) (ha : 0 ≤ a) :
    let h : ℝ := (v : ℝ) - u
    varianceTwoBridgeLaw T hT x y
      {X | a * Real.sqrt h < |X r v - X r u - (y.val r - x.val r) * h / T|} ≤
      ENNReal.ofReal (4 * Real.exp (2 * (n + 1 : ℝ) - a ^ 2 / 32)) := by
  intro h
  -- The two upper rays cover the absolute-value event.
  have h₁ := dv_varianceTwo_signed_increment_tail T hT x y u v huv r true a ha
  have h₂ := dv_varianceTwo_signed_increment_tail T hT x y u v huv r false a ha
  simp only [ite_true, Bool.false_eq_true, ite_false, one_mul, neg_mul] at h₁ h₂
  simp only [abs_eq_max_neg, lt_max_iff]
  refine (measure_union_le _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end PathLaws.DL
