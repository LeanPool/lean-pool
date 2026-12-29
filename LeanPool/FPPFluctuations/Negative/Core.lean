/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Arr.Defs
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import LeanPool.FPPFluctuations.Arr.Abstract.Compact
import LeanPool.FPPFluctuations.Arr.Composable
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# The limit-field contradiction in Lemma `negative`

A nonnegative corrected unit field and (unity) give a positive chance of strict
positivity near the origin. A zero cell minimum requires every step of its
minimizing path to avoid this event. Independence forces the zero atom to decay
with duration, contradicting (pressure) in the limit of large Laplace parameters.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal BigOperators

namespace FPPFluctuations.Negative

open Arr

private theorem isClosed_costBound (s : Set (ℝ × ℝ)) (c : ℝ × ℝ → ℝ) :
    IsClosed {f : FieldMap | ∀ q ∈ s, c q ≤ f q} := by
  have h (q : s) : IsClosed {f : FieldMap | c q ≤ f q} :=
    isClosed_le continuous_const (continuous_eval_const (q : ℝ × ℝ))
  convert isClosed_iInter h using 1
  ext f
  simp only [mem_ofPred_eq, mem_iInter, Subtype.forall]

private def positiveSquare (d : ℝ) : Set FieldMap :=
  {f | ∀ q ∈ box (2 * d), kin 1 q.1 q.2 + d ≤ f q}

private theorem measurableSet_positiveSquare (d : ℝ) : MeasurableSet (positiveSquare d) :=
  (isClosed_costBound _ _).measurableSet

private theorem exists_measure_positiveSquare (μ : Measure FieldArray) [IsProbabilityMeasure μ]
    (hunity : ∫⁻ ζ, ENNReal.ofReal (Real.exp |ζ unitPair (0, 0)|) ∂μ = 2)
    (hnn : ∀ᵐ ζ ∂μ, ∀ x y : ℝ, kin 1 x y ≤ ζ unitPair (x, y)) :
    ∃ d : ℝ, 0 < d ∧ 0 < μ ((fun ζ : FieldArray => ζ unitPair) ⁻¹' positiveSquare d) := by
  have hpos : 0 < μ {ζ : FieldArray | 0 < ζ unitPair (0, 0)} := by
    by_contra! h
    have hle : ∀ᵐ ζ : FieldArray ∂μ, ¬ 0 < ζ unitPair (0, 0) :=
      ae_iff.mpr (by simpa only [not_not] using nonpos_iff_eq_zero.mp h)
    have hzero : ∀ᵐ ζ : FieldArray ∂μ, ζ unitPair (0, 0) = 0 := by
      filter_upwards [hnn, hle] with ζ hζ hn
      exact le_antisymm (le_of_not_gt hn) (by simpa [kin] using hζ 0 0)
    have hone : (∫⁻ ζ, ENNReal.ofReal (Real.exp |ζ unitPair (0, 0)|) ∂μ) = 1 := by
      rw [lintegral_congr_ae (g := fun _ => 1) (hzero.mono fun ζ hζ => by simp [hζ])]
      simp
    rw [hunity] at hone
    norm_num at hone
  let d (n : ℕ) : ℝ := 1 / (n + 1)
  let A (n : ℕ) := (fun ζ : FieldArray => ζ unitPair) ⁻¹' positiveSquare (d n)
  have hcover : {ζ : FieldArray | 0 < ζ unitPair (0, 0)} ⊆ ⋃ n, A n := by
    intro ζ hζ
    let S : ℝ × ℝ → ℝ := fun q => ζ unitPair q - kin 1 q.1 q.2
    have hS : Continuous S := (ζ unitPair).continuous.sub
      (((continuous_snd.sub continuous_fst).pow 2).div_const _)
    have hS₀ : 0 < S (0, 0) := by simpa [S, kin] using hζ
    have hopen : IsOpen (S ⁻¹' Ioi (S (0, 0) / 2)) := isOpen_Ioi.preimage hS
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen (0, 0)
      (by change S (0, 0) / 2 < S (0, 0); linarith)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min (half_pos hε) (half_pos hS₀))
    refine mem_iUnion.mpr ⟨n, ?_⟩
    change ∀ q ∈ box (2 * d n), kin 1 q.1 q.2 + d n ≤ ζ unitPair q
    intro q hq
    have hdist : dist q (0, 0) ≤ 2 * d n := by
      rw [Prod.dist_eq, max_le_iff]
      exact ⟨by simpa only [Real.dist_eq, sub_zero] using abs_le.mpr hq.1,
        by simpa only [Real.dist_eq, sub_zero] using abs_le.mpr hq.2⟩
    have hdε : 2 * d n < ε := by linarith only [(lt_min_iff.mp hn).1]
    have hqS : S (0, 0) / 2 < S q :=
      hball (Metric.mem_ball.mpr (hdist.trans_lt hdε))
    have hdS : d n < S (0, 0) / 2 := (lt_min_iff.mp hn).2
    change S (0, 0) / 2 < ζ unitPair q - kin 1 q.1 q.2 at hqS
    linarith only [hdS, hqS]
  obtain ⟨n, hn⟩ := exists_measure_pos_of_not_measure_iUnion_null
    (ne_of_gt (hpos.trans_le (measure_mono hcover)))
  exact ⟨d n, by dsimp [d]; positivity, hn⟩

private def integerTime (n : ℕ) (i : Fin (n + 2)) : ℚ := i.val

private theorem strictMono_integerTime (n : ℕ) : StrictMono (integerTime n) :=
  fun _ _ h => Nat.cast_lt.mpr h

private def stepPair {n : ℕ} (i : Fin (n + 1)) : TimePair :=
  pair (integerTime n i.castSucc) (integerTime n i.succ)
    (strictMono_integerTime n i.castSucc_lt_succ)

private theorem timeShift_unitPair {n : ℕ} (i : Fin (n + 1)) (ζ : FieldArray) :
    timeShift (i.val : ℚ) ζ unitPair = ζ (stepPair i) := by
  unfold timeShift
  apply congrArg ζ
  apply Subtype.ext
  change (0 + (i.val : ℚ), 1 + (i.val : ℚ)) = ((i.val : ℚ), ((i.val + 1 : ℕ) : ℚ))
  rw [zero_add, Nat.cast_add, Nat.cast_one, add_comm 1]

private theorem ae_step_kin_le (μ : Measure FieldArray)
    (hstat : ∀ r : ℚ, μ.map (timeShift r) = μ)
    (hnn : ∀ᵐ ζ ∂μ, ∀ x y : ℝ, kin 1 x y ≤ ζ unitPair (x, y)) (n : ℕ) :
    ∀ᵐ ζ ∂μ, ∀ (i : Fin (n + 1)) (x y : ℝ), kin 1 x y ≤ ζ (stepPair i) (x, y) := by
  rw [ae_all_iff]
  intro i
  have hm : MeasurableSet {ζ : FieldArray | ∀ x y : ℝ, kin 1 x y ≤ ζ unitPair (x, y)} := by
    convert ((isClosed_costBound univ (fun q => kin 1 q.1 q.2)).preimage
      (show Continuous (fun ζ : FieldArray => ζ unitPair) from continuous_apply _)).measurableSet
        using 1
    ext ζ
    simp
  have hmap : ∀ᵐ ζ ∂(μ.map (timeShift (i.val : ℚ))),
      ∀ x y : ℝ, kin 1 x y ≤ ζ unitPair (x, y) := by
    rw [hstat]
    exact hnn
  simpa only [timeShift_unitPair] using
    (ae_map_iff (continuous_timeShift _).measurable.aemeasurable hm).mp hmap

private theorem exists_cellMin_eq (ζ : FieldArray) (p : TimePair) {d : ℝ} (hd : 0 < d) (j : ℤ) :
    ∃ x ∈ Icc (-d / 2) (d / 2), ∃ y ∈ Icc (d * j - d / 2) (d * j + d / 2),
      cellMin ζ p d j = ζ p (x, y) := by
  let X := Icc (-d / 2) (d / 2)
  let Y := Icc (d * j - d / 2) (d * j + d / 2)
  have hX : (0 : ℝ) ∈ X := ⟨by linarith, by linarith⟩
  have hY : d * (j : ℝ) ∈ Y := ⟨by linarith, by linarith⟩
  obtain ⟨⟨x, y⟩, hxy, hmin⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (X ×ˢ Y)).exists_isMinOn ⟨(0, d * j), hX, hY⟩ (ζ p).continuous.continuousOn
  have hle (a : X) (b : Y) : ζ p (x, y) ≤ ζ p (a, b) :=
    hmin (show ((a : ℝ), (b : ℝ)) ∈ X ×ˢ Y from ⟨a.property, b.property⟩)
  let a : X := ⟨x, hxy.1⟩
  let b : Y := ⟨y, hxy.2⟩
  have : Nonempty X := ⟨a⟩
  have : Nonempty Y := ⟨b⟩
  refine ⟨x, hxy.1, y, hxy.2, le_antisymm ?_ (le_ciInf fun a => le_ciInf (hle a))⟩
  change (⨅ (a' : X) (b' : Y), ζ p (a', b')) ≤ ζ p (a, b)
  have houter : BddBelow (range fun a' : X => ⨅ b' : Y, ζ p (a', b')) := by
    refine ⟨ζ p (x, y), ?_⟩
    rintro _ ⟨a', rfl⟩
    exact le_ciInf (hle a')
  have hinner : BddBelow (range fun b' : Y => ζ p (a, b')) := by
    refine ⟨ζ p (x, y), ?_⟩
    rintro _ ⟨b', rfl⟩
    exact hle a b'
  exact (ciInf_le houter a).trans (ciInf_le hinner b)

private theorem sum_step_sub (n : ℕ) (z : Fin (n + 2) → ℝ) :
    ∑ i : Fin (n + 1), (z i.succ - z i.castSucc) = z (Fin.last (n + 1)) - z 0 := by
  induction n with
  | zero => rw [Fin.sum_univ_one]; rfl
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have h := ih (fun i => z i.succ)
    change (∑ i : Fin (n + 1), (z i.succ.succ - z i.succ.castSucc)) =
      z (Fin.last (n + 2)) - z (0 : Fin (n + 2)).succ at h
    rw [h]
    change z (Fin.succ 0) - z 0 + (z (Fin.last (n + 2)) - z (Fin.succ 0)) = _
    ring

private theorem kin_le_sum_steps (n : ℕ) (z : Fin (n + 2) → ℝ) :
    kin (n + 1) (z 0) (z (Fin.last (n + 1))) ≤
      ∑ i : Fin (n + 1), kin 1 (z i.castSucc) (z i.succ) := by
  have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (n + 1))))
    (f := fun i => z i.succ - z i.castSucc)
  rw [sum_step_sub, Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one] at h
  simp only [kin, mul_one, ← Finset.sum_div]
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith only [h]

private theorem cellGap_le_abs_sub {d x y : ℝ} (hd : 0 < d) (j : ℤ)
    (hx : x ∈ Icc (-d / 2) (d / 2))
    (hy : y ∈ Icc (d * j - d / 2) (d * j + d / 2)) :
    d * max 0 (|(j : ℝ)| - 1) ≤ |y - x| := by
  have habs : |d * (j : ℝ)| ≤ |y - x| + d := by
    rw [abs_le]
    have h₁ := le_abs_self (y - x)
    have h₂ := neg_abs_le (y - x)
    constructor <;> linarith only [hx.1, hx.2, hy.1, hy.2, h₁, h₂]
  rw [abs_mul, abs_of_pos hd] at habs
  rcases le_total (|(j : ℝ)| - 1) 0 with h | h
  · rw [max_eq_left h, mul_zero]
    exact abs_nonneg _
  · rw [max_eq_right h, mul_sub, mul_one]
    linarith only [habs]

private def cellGap (K d : ℝ) (j : ℤ) : ℝ :=
  (d * max 0 (|(j : ℝ)| - 1)) ^ 2 / (2 * K)

private theorem cellGap_nonneg {K d : ℝ} (hK : 0 < K) (j : ℤ) :
    0 ≤ cellGap K d j := div_nonneg (sq_nonneg _) (by positivity)

private def durationPair (n : ℕ) : TimePair := pair 0 ((n + 1 : ℕ) : ℚ) (by positivity)

private theorem durationPair_eq (n : ℕ) :
    pair (integerTime n 0) (integerTime n (Fin.last (n + 1)))
      (strictMono_integerTime n Fin.last_pos) = durationPair n := rfl

private theorem cellMin_ge_and_zero (ζ : FieldArray) (hcomp : IsComposable ζ) (n : ℕ)
    (hnn : ∀ (i : Fin (n + 1)) (x y : ℝ), kin 1 x y ≤ ζ (stepPair i) (x, y))
    {d : ℝ} (hd : 0 < d) (j : ℤ) :
    cellGap (n + 1) d j ≤ cellMin ζ (durationPair n) d j ∧
      (cellMin ζ (durationPair n) d j = 0 →
        ∀ i : Fin (n + 1), ζ (stepPair i) ∉ positiveSquare d) := by
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_cellMin_eq ζ (durationPair n) hd j
  obtain ⟨z, hz₀, hzlast, hsum⟩ :=
    (hcomp.iter n (integerTime n) (strictMono_integerTime n) x y).2
  rw [durationPair_eq] at hsum
  change ζ (durationPair n) (x, y) = ∑ i : Fin (n + 1), ζ (stepPair i) (z i.castSucc, z i.succ)
    at hsum
  have hterm (i : Fin (n + 1)) : 0 ≤ ζ (stepPair i) (z i.castSucc, z i.succ) :=
    (div_nonneg (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 2 * 1)).trans
      (hnn i _ _)
  constructor
  · have hkin := kin_le_sum_steps n z
    rw [hz₀, hzlast] at hkin
    have hgap : cellGap (n + 1) d j ≤ kin (n + 1) x y := by
      unfold cellGap kin
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [← sq_abs (y - x)]
      exact pow_le_pow_left₀ (mul_nonneg hd.le (le_max_left _ _))
        (cellGap_le_abs_sub hd j hx hy) 2
    rw [hxy, hsum]
    exact hgap.trans (hkin.trans (Finset.sum_le_sum fun i _ => hnn i _ _))
  · intro hzero
    rw [hxy, hsum] at hzero
    have hzeroStep (i : Fin (n + 1)) : ζ (stepPair i) (z i.castSucc, z i.succ) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hterm i)).mp hzero i (Finset.mem_univ _)
    have hstep (i : Fin (n + 1)) : z i.succ = z i.castSucc := by
      have h := (hnn i _ _).trans (hzeroStep i).le
      change (z i.succ - z i.castSucc) ^ 2 / (2 * 1) ≤ 0 at h
      rw [div_le_iff₀ (by norm_num), zero_mul] at h
      nlinarith only [h]
    have hconst (i : Fin (n + 2)) : z i = x :=
      Fin.induction hz₀ (fun i hi => (hstep i).trans hi) i
    intro i hi
    have hxbox : (x, x) ∈ box (2 * d) :=
      ⟨⟨by linarith only [hx.1, hd], by linarith only [hx.2, hd]⟩,
       ⟨by linarith only [hx.1, hd], by linarith only [hx.2, hd]⟩⟩
    have h := hi (x, x) hxbox
    have hzeroAt := hzeroStep i
    rw [hconst _, hconst _] at hzeroAt
    exact hd.not_ge (by simpa [kin, hzeroAt] using h)

private theorem measure_avoid_steps (μ : Measure FieldArray) (n : ℕ)
    (hstat : ∀ r : ℚ, μ.map (timeShift r) = μ)
    (hind : iIndepFun (fun (i : Fin (n + 1)) (ζ : FieldArray) => ζ (stepPair i)) μ)
    (d : ℝ) :
    μ {ζ : FieldArray | ∀ i : Fin (n + 1), ζ (stepPair i) ∉ positiveSquare d} =
      (μ ((fun ζ : FieldArray => ζ unitPair) ⁻¹' (positiveSquare d)ᶜ)) ^ (n + 1) := by
  let A := (positiveSquare d)ᶜ
  have hA : MeasurableSet A := (measurableSet_positiveSquare d).compl
  have hshift (i : Fin (n + 1)) :
      μ ((fun ζ : FieldArray => ζ (stepPair i)) ⁻¹' A) =
        μ ((fun ζ : FieldArray => ζ unitPair) ⁻¹' A) := by
    have hm : MeasurableSet ((fun ζ : FieldArray => ζ unitPair) ⁻¹' A) :=
      (continuous_apply unitPair).measurable hA
    conv_rhs => rw [← hstat (i.val : ℚ), Measure.map_apply (continuous_timeShift _).measurable hm]
    simp only [preimage_preimage, timeShift_unitPair]
  have heq := hind.measure_inter_preimage_eq_mul Finset.univ
    (sets := fun _ => A) (fun _ _ => hA)
  rw [show {ζ : FieldArray | ∀ i : Fin (n + 1), ζ (stepPair i) ∉ positiveSquare d} =
    ⋂ i : Fin (n + 1), (fun ζ : FieldArray => ζ (stepPair i)) ⁻¹' A by ext ζ; simp [A]]
  simpa only [Finset.mem_univ, iInter_true, hshift, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] using heq

private theorem lintegral_exp_neg_tendsto_zeroAtom (μ : Measure FieldArray) [IsProbabilityMeasure μ]
    {Y : FieldArray → ℝ} (hY : Measurable Y) (hnn : 0 ≤ᵐ[μ] Y) :
    Tendsto (fun lam : ℝ => ∫⁻ ζ, ENNReal.ofReal (Real.exp (-lam * Y ζ)) ∂μ) atTop
      (𝓝 (μ {ζ | Y ζ = 0})) := by
  have hm : MeasurableSet {ζ | Y ζ = 0} := measurableSet_eq_fun hY measurable_const
  rw [← lintegral_indicator_one hm]
  apply tendsto_lintegral_filter_of_dominated_convergence (fun _ => 1)
  · exact Eventually.of_forall fun _ => Real.measurable_exp.comp (measurable_const.mul hY)
      |>.ennreal_ofReal
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with lam hlam
    filter_upwards [hnn] with ζ hζ
    exact (ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hlam) hζ))).trans_eq ENNReal.ofReal_one
  · simp
  · filter_upwards [hnn] with ζ hζ
    change 0 ≤ Y ζ at hζ
    rcases hζ.eq_or_lt with heq | hlt
    · simp [← heq]
    · have hlim : Tendsto (fun lam : ℝ => -lam * Y ζ) atTop atBot := by
        have hmul : Tendsto (fun lam : ℝ => lam * Y ζ) atTop atTop :=
          (tendsto_mul_const_atTop_of_pos hlt).mpr tendsto_id
        simpa only [Function.comp_def, neg_mul] using tendsto_neg_atTop_atBot.comp hmul
      simpa [hlt.ne', Function.comp_def] using
        (ENNReal.continuous_ofReal.tendsto 0).comp (Real.tendsto_exp_atBot.comp hlim)

private theorem tsum_geometric_natAbs_ne_top (q : ℝ≥0) (hq : q < 1) :
    (∑' j : ℤ, (q : ℝ≥0∞) ^ j.natAbs) ≠ ∞ := by
  have hgeom : Summable (fun n : ℕ => (q : ℝ) ^ n) :=
    summable_geometric_of_lt_one q.coe_nonneg (by exact_mod_cast hq)
  let f : ℤ → ℝ≥0 := fun j => q ^ j.natAbs
  have hf : Summable (fun j => (f j : ℝ)) := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor
    · simpa only [f, NNReal.coe_pow, Int.natAbs_natCast] using hgeom
    · simpa only [f, NNReal.coe_pow, Int.natAbs_neg, Int.natAbs_natCast] using hgeom
  simpa only [f, ENNReal.coe_pow] using ENNReal.tsum_coe_ne_top_iff_summable_coe.mpr hf

private theorem cellGap_ge_linear {K d : ℝ} (hK : 0 < K) (j : ℤ) :
    d ^ 2 / (2 * K) * ((j.natAbs : ℝ) - 1) ≤ cellGap K d j := by
  have habs : |(j : ℝ)| = (j.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs,
    Int.cast_natCast]
  rw [cellGap, habs, ← mul_div_right_comm, div_le_div_iff_of_pos_right (by positivity)]
  cases hj : j.natAbs with
  | zero => simp [sq_nonneg]
  | succ m =>
    have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 m
    rw [max_eq_right (sub_nonneg.mpr (by simpa only [hj] using hm))]
    have hsq : (((m + 1 : ℕ) : ℝ) - 1) ≤ (((m + 1 : ℕ) : ℝ) - 1) ^ 2 := by
      rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      exact_mod_cast (show m ≤ m ^ 2 by
        rw [sq]
        exact Nat.le_mul_self m)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hsq (sq_nonneg d)

private theorem tsum_exp_cellGap_ne_top {K d a : ℝ} (hK : 0 < K) (hd : 0 < d) (ha : 0 < a) :
    (∑' j : ℤ, ENNReal.ofReal (Real.exp (-a * cellGap K d j))) ≠ ∞ := by
  let c : ℝ := a * (d ^ 2 / (2 * K))
  have hc : 0 < c := by dsimp [c]; positivity
  let q := Real.toNNReal (Real.exp (-c))
  have hq : q < 1 := by
    simpa [q] using (Real.toNNReal_lt_toNNReal_iff (by norm_num : (0 : ℝ) < 1)).mpr
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal (Real.exp c) * ∑' j : ℤ, (q : ℝ≥0∞) ^ j.natAbs)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (tsum_geometric_natAbs_ne_top q hq)) ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun j => ?_
  calc
    _ ≤ ENNReal.ofReal (Real.exp (c + (j.natAbs : ℝ) * -c)) := by
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left (cellGap_ge_linear (d := d) hK j) ha.le
      dsimp [c]
      linarith only [h]
    _ = _ := by
      rw [Real.exp_add, Real.exp_natCast_mul, ENNReal.ofReal_mul (Real.exp_nonneg _),
        ENNReal.ofReal_pow (Real.exp_nonneg _)]
      rfl

private theorem one_le_tsum_zeroAtoms (μ : Measure FieldArray) [IsProbabilityMeasure μ]
    (Y : ℤ → FieldArray → ℝ) (hY : ∀ j, Measurable (Y j)) {K d a : ℝ}
    (hK : 0 < K) (hd : 0 < d) (ha : 0 < a)
    (hgap : ∀ j, ∀ᵐ ζ ∂μ, cellGap K d j ≤ Y j ζ)
    (hpress : ∀ lam : ℝ, 0 < lam →
      1 ≤ ∑' j : ℤ, (∫⁻ ζ, ENNReal.ofReal (Real.exp (-lam * Y j ζ)) ∂μ) ^ a) :
    1 ≤ ∑' j : ℤ, (μ {ζ | Y j ζ = 0}) ^ a := by
  let F (lam : ℝ) (j : ℤ) :=
    (∫⁻ ζ, ENNReal.ofReal (Real.exp (-lam * Y j ζ)) ∂μ) ^ a
  let G (j : ℤ) := (μ {ζ | Y j ζ = 0}) ^ a
  have hlim : Tendsto (fun lam : ℝ => ∑' j, F lam j) atTop (𝓝 (∑' j, G j)) := by
    simp_rw [← lintegral_count]
    apply tendsto_lintegral_filter_of_dominated_convergence
      (fun j => ENNReal.ofReal (Real.exp (-a * cellGap K d j)))
    · exact Eventually.of_forall fun _ => Measurable.of_discrete
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with lam hlam
      refine Eventually.of_forall fun j => ?_
      have hbound : (∫⁻ ζ, ENNReal.ofReal (Real.exp (-lam * Y j ζ)) ∂μ) ≤
          ENNReal.ofReal (Real.exp (-cellGap K d j)) := by
        conv_rhs => rw [← mul_one (ENNReal.ofReal (Real.exp (-cellGap K d j))),
          ← measure_univ (μ := μ), ← lintegral_const]
        apply lintegral_mono_ae
        filter_upwards [hgap j] with ζ hζ
        apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr _)
        have hnn := (cellGap_nonneg hK j).trans hζ
        nlinarith only [mul_nonneg (sub_nonneg.mpr hlam) hnn, hζ]
      have hpow := ENNReal.rpow_le_rpow hbound ha.le
      rwa [ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) ha.le, ← Real.exp_mul,
        neg_mul, mul_comm (cellGap K d j), ← neg_mul] at hpow
    · rw [lintegral_count]
      exact tsum_exp_cellGap_ne_top hK hd ha
    · refine Eventually.of_forall fun j => ?_
      exact (ENNReal.continuous_rpow_const.tendsto _).comp
        (lintegral_exp_neg_tendsto_zeroAtom μ (hY j)
          ((hgap j).mono fun _ hζ => (cellGap_nonneg hK j).trans hζ))
  exact ge_of_tendsto hlim ((eventually_gt_atTop (0 : ℝ)).mono fun lam h => hpress lam h)

private theorem cellGap_pos_of_not_mem {K d : ℝ} (hK : 0 < K) (hd : 0 < d) {j : ℤ}
    (hj : j ∉ ({-1, 0, 1} : Finset ℤ)) : 0 < cellGap K d j := by
  have hj' : 1 < |j| := by
    by_contra! h
    obtain ⟨hl, hu⟩ := abs_le.mp h
    have := show j = -1 ∨ j = 0 ∨ j = 1 by omega
    exact hj (by simpa only [Finset.mem_insert, Finset.mem_singleton] using this)
  have hjR : 1 < |(j : ℝ)| := by exact_mod_cast hj'
  unfold cellGap
  exact div_pos (pow_pos (mul_pos hd ((sub_pos.mpr hjR).trans_le (le_max_right _ _))) _) (by
    positivity)

/-- NEG-1a, abstract core (ready now): a probability measure on `FieldArray` with the properties of
Lemma `arr` used at l.305–310 (stationarity, independent steps, composition, (unity), (pressure))
cannot have a nonnegative corrected unit field. Hypotheses are properties of `μ` listed one by one
(no bundled predicate); the FPP instance discharges each from the `ArrLimit` theorems. -/
theorem false_of_ae_kin_le_of_limitProps (μ : Measure FieldArray) [IsProbabilityMeasure μ]
    (b₀ : ℕ) (hb₀ : 0 < b₀)
    (hstat : ∀ r : ℚ, μ.map (timeShift r) = μ)
    (hind : ∀ (n : ℕ) (t : Fin (n + 1) → ℚ) (ht : StrictMono t),
      iIndepFun (fun (i : Fin n) (ζ : FieldArray) =>
        ζ (pair (t i.castSucc) (t i.succ) (ht i.castSucc_lt_succ))) μ)
    (hcomp : ∀ᵐ ζ ∂μ, IsComposable ζ)
    (hunity : ∫⁻ ζ, ENNReal.ofReal (Real.exp |ζ unitPair (0, 0)|) ∂μ = 2)
    (hpress : ∀ (r : ℚ) (hr : 0 < r) (h lam : ℝ), 0 < h → 0 < lam →
      1 ≤ ∑' j : ℤ, (∫⁻ ζ, ENNReal.ofReal (Real.exp (-lam * cellMin ζ (pair 0 r hr) h j)) ∂μ) ^
        ((b₀ : ℝ)⁻¹))
    (hnn : ∀ᵐ ζ ∂μ, ∀ x y : ℝ, kin 1 x y ≤ ζ unitPair (x, y)) : False := by
  classical
  obtain ⟨d, hd, hpos⟩ := exists_measure_positiveSquare μ hunity hnn
  let q := μ ((fun ζ : FieldArray => ζ unitPair) ⁻¹' (positiveSquare d)ᶜ)
  have hq : q < 1 := by
    let A := (fun ζ : FieldArray => ζ unitPair) ⁻¹' positiveSquare d
    have hm : MeasurableSet A :=
      (continuous_apply unitPair).measurable (measurableSet_positiveSquare d)
    change μ Aᶜ < 1
    rw [measure_compl hm (measure_ne_top μ _), measure_univ]
    exact ENNReal.sub_lt_self (by simp) (by simp) (ne_of_gt hpos)
  let a := (b₀ : ℝ)⁻¹
  have ha : 0 < a := inv_pos.mpr (Nat.cast_pos.mpr hb₀)
  have hlim : Tendsto (fun k : ℕ => 3 * (q ^ k) ^ a) atTop (𝓝 0) := by
    have hpow : Tendsto (fun k : ℕ => (q ^ k) ^ a) atTop (𝓝 ((0 : ℝ≥0∞) ^ a)) :=
      (ENNReal.continuous_rpow_const.tendsto 0).comp
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq)
    simpa only [ENNReal.zero_rpow_of_pos ha, mul_zero] using
      ENNReal.Tendsto.const_mul hpow (Or.inr (by norm_num : (3 : ℝ≥0∞) ≠ ∞))
  obtain ⟨n, hn⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ≥0∞) <
  1)))
  have hsmall : 3 * (q ^ (n + 1)) ^ a < 1 := hn (n + 1) (Nat.le_succ n)
  let Y (j : ℤ) (ζ : FieldArray) := cellMin ζ (durationPair n) d j
  have hY (j : ℤ) : Measurable (Y j) := (continuous_cellMin (durationPair n) hd.le j).measurable
  have hpath (j : ℤ) : ∀ᵐ ζ ∂μ, cellGap (n + 1) d j ≤ Y j ζ ∧
      (Y j ζ = 0 → ∀ i : Fin (n + 1), ζ (stepPair i) ∉ positiveSquare d) := by
    filter_upwards [hcomp, ae_step_kin_le μ hstat hnn n] with ζ hζ hstep
    exact cellMin_ge_and_zero ζ hζ n hstep hd j
  have hlower : 1 ≤ ∑' j : ℤ, (μ {ζ | Y j ζ = 0}) ^ a :=
    one_le_tsum_zeroAtoms μ Y hY (by positivity : 0 < (n : ℝ) + 1) hd ha
      (fun j => (hpath j).mono fun _ h => h.1)
      (fun lam hlam => hpress _ (durationPair n).u_lt_v d lam hd hlam)
  have hmass (j : ℤ) : μ {ζ | Y j ζ = 0} ≤ q ^ (n + 1) := by
    rw [← measure_avoid_steps μ n hstat (hind (n + 1) (integerTime n) (strictMono_integerTime n)) d]
    apply measure_mono_ae
    filter_upwards [hpath j] with ζ hζ
    exact hζ.2
  let J : Finset ℤ := {-1, 0, 1}
  have hoff (j : ℤ) (hj : j ∉ J) : μ {ζ | Y j ζ = 0} = 0 := by
    rw [← measure_empty (μ := μ)]
    apply le_antisymm _ (measure_mono (empty_subset _))
    apply measure_mono_ae
    filter_upwards [hpath j] with ζ hζ hz
    exact ((cellGap_pos_of_not_mem (by positivity : 0 < (n : ℝ) + 1) hd hj).not_ge
      (hζ.1.trans_eq hz)).elim
  rw [tsum_eq_sum (s := J) (fun j hj => by rw [hoff j hj, ENNReal.zero_rpow_of_pos ha])] at hlower
  have hupper : (∑ j ∈ J, (μ {ζ | Y j ζ = 0}) ^ a) ≤ 3 * (q ^ (n + 1)) ^ a := by
    calc
      _ ≤ ∑ _j ∈ J, (q ^ (n + 1)) ^ a :=
        Finset.sum_le_sum fun j _ => ENNReal.rpow_le_rpow (hmass j) ha.le
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, show J.card = 3 by decide]
        rfl
  exact hsmall.not_ge (hlower.trans hupper)

end FPPFluctuations.Negative
