/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.ADSDBoundaryStageBounds
public import LeanPool.FiniteStateNormality.Agafonov.ADSDBoundaryExponents
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Existence of the diagonal boundary schedule

The stage lengths are chosen independently of the final stream. Each stage
first uses a burst whose length is the preceding length plus the stage index
and one. The witness gambler's factors are all at least one half, so this
burst raises its capital above the stage index. A supported block is then
chosen long enough to reduce every code enumerated so far to capital at most
one, even after allowing the crude factor-bound growth on the preceding
prefix. The infinite stream is assembled by the least right endpoint of the
stage containing each position.

Reference: Huang, Lutz, Mayordomo and Stull, *Asymptotic divergences and
strong dichotomy*, IEEE Transactions on Information Theory (2021),
P06 boundary counterexample, Module III and final construction.
-/

@[expose] public section



namespace Agafonov

open Filter Topology

noncomputable section

open Classical in
/-- Every payoff multiplier of the boundary witness is at least one half.
This uses that both supported probabilities lie strictly between zero and
one, while the null-letter multiplier is two. -/
private theorem adsdBoundaryWitness_factor_half (a : Fin 3) :
    (1 / 2 : ℝ) ≤ adsdBoundaryWitnessGambler.factor () a := by
  fin_cases a
  · change (1 / 2 : ℝ) ≤ 1 / (2 * adsdBoundaryP)
    apply (le_div_iff₀
      (mul_pos (by norm_num) adsdBoundaryP_pos)).2
    nlinarith [adsdBoundaryP_lt_one]
  · change (1 / 2 : ℝ) ≤ 1 / (2 * (1 - adsdBoundaryP))
    apply (le_div_iff₀
      (mul_pos (by norm_num)
        (sub_pos.mpr adsdBoundaryP_lt_one))).2
    nlinarith [adsdBoundaryP_pos]
  · change (1 / 2 : ℝ) ≤ 2
    norm_num

open Classical in
/-- The witness capital on every finite word is bounded below by the
corresponding power of one half. -/
private theorem adsdBoundaryWitness_capital_half (w : List (Fin 3)) :
    (1 / 2 : ℝ) ^ w.length ≤
      adsdBoundaryWitnessGambler.capital
        adsdBoundaryWitnessGambler.start w := by
  induction w with
  | nil =>
      simp [WeightedGambler.capital]
  | cons a w ih =>
      have hf := adsdBoundaryWitness_factor_half a
      have hpow : 0 ≤ (1 / 2 : ℝ) ^ w.length := by positivity
      have hfactor :
          0 ≤ adsdBoundaryWitnessGambler.factor () a :=
        le_trans (by norm_num) hf
      change
        (1 / 2 : ℝ) ^ (w.length + 1) ≤
          adsdBoundaryWitnessGambler.factor () a *
            adsdBoundaryWitnessGambler.capital
              (adsdBoundaryWitnessGambler.step () a) w
      calc
        (1 / 2 : ℝ) ^ (w.length + 1) =
            (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ w.length := by
          rw [pow_succ]
          ring
        _ ≤ adsdBoundaryWitnessGambler.factor () a *
              (1 / 2 : ℝ) ^ w.length :=
          mul_le_mul_of_nonneg_right hf hpow
        _ ≤ adsdBoundaryWitnessGambler.factor () a *
              adsdBoundaryWitnessGambler.capital
                (adsdBoundaryWitnessGambler.step () a) w :=
          mul_le_mul_of_nonneg_left ih hfactor

open Classical in
/-- The exponential supported-block bound tends to zero. It is the
geometric sequence with ratio (2^{-c}), which is strictly between zero
and one when (c) is positive. -/
private theorem adsdBoundary_rpow_decay (c : ℝ) (hc : 0 < c) :
    Tendsto (fun L : ℕ => Real.rpow 2 (-c * (L : ℝ)))
      atTop (𝓝 (0 : ℝ)) := by
  let r : ℝ := Real.rpow 2 (-c)
  have hrpos : 0 < r := by
    dsimp [r]
    exact Real.rpow_pos_of_pos (by norm_num) _
  have hneg : -c < 0 := by linarith
  have hrlt : r < 1 := by
    dsimp [r]
    have h := Real.rpow_lt_rpow_of_exponent_lt
      (by norm_num : (1 : ℝ) < 2) hneg
    simpa using h
  have hgeom :
      Tendsto (fun L : ℕ => r ^ L) atTop (𝓝 (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by
      rw [abs_of_pos hrpos]
      exact hrlt)
  have hpow (L : ℕ) :
      Real.rpow 2 (-c * (L : ℝ)) = r ^ L := by
    dsimp [r]
    rw [← Real.rpow_natCast,
      Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hfun :
      (fun L : ℕ => Real.rpow 2 (-c * (L : ℝ))) =
        fun L => r ^ L := by
    funext L
    exact hpow L
  rw [hfun]
  exact hgeom

open Classical in
/-- Choose a positive exponential rate and its uniform threshold for
the code at index (i). -/
private noncomputable def adsdBoundaryLossRate
    (U : ℕ → Fin 2)
    (hU : IsWeightedNormal adsdBoundaryAlpha2 U)
    (i : ℕ) : ℝ :=
  Classical.choose
    (adsdBoundaryCode_uniform_support_loss
      (adsdBoundaryCodeEnumeration i) U hU)

open Classical in
private theorem adsdBoundaryLossRate_spec
    (U : ℕ → Fin 2)
    (hU : IsWeightedNormal adsdBoundaryAlpha2 U)
    (i : ℕ) :
    0 < adsdBoundaryLossRate U hU i ∧
      ∃ L0 : ℕ,
        ∀ s : Fin (adsdBoundaryCodeEnumeration i).states,
          ∀ L : ℕ, L0 ≤ L →
            (adsdBoundaryCodeEnumeration i).toThreeGambler.capital s
                ((prefixList U L).map adsdBoundaryEmbed) = 0 ∨
            (adsdBoundaryCodeEnumeration i).toThreeGambler.capital s
                ((prefixList U L).map adsdBoundaryEmbed) ≤
              Real.rpow 2
                (-adsdBoundaryLossRate U hU i * (L : ℝ)) :=
  Classical.choose_spec
    (adsdBoundaryCode_uniform_support_loss
      (adsdBoundaryCodeEnumeration i) U hU)

open Classical in
/-- The least length threshold supplied by the uniform supported-block
loss estimate for code (i). -/
private noncomputable def adsdBoundaryLossThreshold
    (U : ℕ → Fin 2)
    (hU : IsWeightedNormal adsdBoundaryAlpha2 U)
    (i : ℕ) : ℕ :=
  Classical.choose (adsdBoundaryLossRate_spec U hU i).2

open Classical in
private theorem adsdBoundaryLossThreshold_spec
    (U : ℕ → Fin 2)
    (hU : IsWeightedNormal adsdBoundaryAlpha2 U)
    (i : ℕ) (s : Fin (adsdBoundaryCodeEnumeration i).states)
    (L : ℕ)
    (hL : adsdBoundaryLossThreshold U hU i ≤ L) :
    (adsdBoundaryCodeEnumeration i).toThreeGambler.capital s
        ((prefixList U L).map adsdBoundaryEmbed) = 0 ∨
    (adsdBoundaryCodeEnumeration i).toThreeGambler.capital s
        ((prefixList U L).map adsdBoundaryEmbed) ≤
      Real.rpow 2 (-adsdBoundaryLossRate U hU i * (L : ℝ)) :=
  Classical.choose_spec (adsdBoundaryLossRate_spec U hU i).2 s L hL

open Classical in
/-- For a fixed code and preceding-prefix length, a sufficiently long
supported block makes the exponential loss dominate the crude growth
factor on that prefix. -/
private theorem adsdBoundarySupportNeed_exists
    (U : ℕ → Fin 2)
    (hU : IsWeightedNormal adsdBoundaryAlpha2 U)
    (i N : ℕ) :
    ∃ L : ℕ,
      adsdBoundaryLossThreshold U hU i ≤ L ∧
      ((adsdBoundaryCodeEnumeration i).factorBound : ℝ) ^ N *
        Real.rpow 2
          (-adsdBoundaryLossRate U hU i * (L : ℝ)) ≤ 1 := by
  let C := adsdBoundaryCodeEnumeration i
  let c := adsdBoundaryLossRate U hU i
  have hc : 0 < c := (adsdBoundaryLossRate_spec U hU i).1
  have hdecay := adsdBoundary_rpow_decay c hc
  have hBpos : 0 < (C.factorBound : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num) C.factorBound_pos)
  have hBpow : 0 < (C.factorBound : ℝ) ^ N := pow_pos hBpos N
  have hsmall : ∀ᶠ L : ℕ in atTop,
      Real.rpow 2 (-c * (L : ℝ)) <
        ((C.factorBound : ℝ) ^ N)⁻¹ :=
    hdecay.eventually (Iio_mem_nhds (inv_pos.mpr hBpow))
  obtain ⟨L, hsmallL, hlarge⟩ :=
    (hsmall.and
      (eventually_ge_atTop (adsdBoundaryLossThreshold U hU i))).exists
  refine ⟨L, hlarge, ?_⟩
  calc
    (C.factorBound : ℝ) ^ N *
        Real.rpow 2 (-c * (L : ℝ)) ≤
      (C.factorBound : ℝ) ^ N *
        ((C.factorBound : ℝ) ^ N)⁻¹ :=
      mul_le_mul_of_nonneg_left hsmallL.le (le_of_lt hBpow)
    _ = 1 := mul_inv_cancel₀ (ne_of_gt hBpow)

open Classical in
/-- A selected supported length for code (i) and prefix length (N). -/
private noncomputable def adsdBoundarySupportNeed
    (U : ℕ → Fin 2)
    (hU : IsWeightedNormal adsdBoundaryAlpha2 U)
    (i N : ℕ) : ℕ :=
  Classical.choose (adsdBoundarySupportNeed_exists U hU i N)

open Classical in
private theorem adsdBoundarySupportNeed_spec
    (U : ℕ → Fin 2)
    (hU : IsWeightedNormal adsdBoundaryAlpha2 U)
    (i N : ℕ) :
    adsdBoundaryLossThreshold U hU i ≤
        adsdBoundarySupportNeed U hU i N ∧
      ((adsdBoundaryCodeEnumeration i).factorBound : ℝ) ^ N *
        Real.rpow 2
          (-adsdBoundaryLossRate U hU i *
            (adsdBoundarySupportNeed U hU i N : ℝ)) ≤ 1 :=
  Classical.choose_spec (adsdBoundarySupportNeed_exists U hU i N)

open Classical in
/-- The finite supremum chooses one supported length satisfying the
two bounds simultaneously for every code index at most the current stage. -/
private noncomputable def adsdBoundarySupportLengthFor
    (U : ℕ → Fin 2)
    (hU : IsWeightedNormal adsdBoundaryAlpha2 U)
    (j N : ℕ) : ℕ :=
  (Finset.range (j + 1)).sup'
    (by
      exact ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ j)⟩)
    (fun i =>
      max (adsdBoundaryLossThreshold U hU i)
        (adsdBoundarySupportNeed U hU i N))

open Classical in
private theorem adsdBoundarySupportLengthFor_spec
    (U : ℕ → Fin 2)
    (hU : IsWeightedNormal adsdBoundaryAlpha2 U)
    (i j N : ℕ) (hij : i ≤ j) :
    adsdBoundaryLossThreshold U hU i ≤
        adsdBoundarySupportLengthFor U hU j N ∧
      ((adsdBoundaryCodeEnumeration i).factorBound : ℝ) ^ N *
        Real.rpow 2
          (-adsdBoundaryLossRate U hU i *
            (adsdBoundarySupportLengthFor U hU j N : ℝ)) ≤ 1 := by
  have hi : i ∈ Finset.range (j + 1) :=
    Finset.mem_range.mpr (by omega)
  have hsup :
      max (adsdBoundaryLossThreshold U hU i)
          (adsdBoundarySupportNeed U hU i N) ≤
        adsdBoundarySupportLengthFor U hU j N := by
    unfold adsdBoundarySupportLengthFor
    exact Finset.le_sup'
      (fun k =>
        max (adsdBoundaryLossThreshold U hU k)
          (adsdBoundarySupportNeed U hU k N)) hi
  have hneed := adsdBoundarySupportNeed_spec U hU i N
  have hthreshold :
      adsdBoundaryLossThreshold U hU i ≤
        adsdBoundarySupportLengthFor U hU j N :=
    le_trans (le_max_left _ _) hsup
  have hneed_le :
      adsdBoundarySupportNeed U hU i N ≤
        adsdBoundarySupportLengthFor U hU j N :=
    le_trans (le_max_right _ _) hsup
  have hc := (adsdBoundaryLossRate_spec U hU i).1
  have hLreal :
      (adsdBoundarySupportNeed U hU i N : ℝ) ≤
        (adsdBoundarySupportLengthFor U hU j N : ℝ) := by
    exact_mod_cast hneed_le
  have hexp :
      -adsdBoundaryLossRate U hU i *
          (adsdBoundarySupportLengthFor U hU j N : ℝ) ≤
        -adsdBoundaryLossRate U hU i *
          (adsdBoundarySupportNeed U hU i N : ℝ) :=
    mul_le_mul_of_nonpos_left hLreal
      (neg_nonpos.mpr hc.le)
  have hrpow := Real.rpow_le_rpow_of_exponent_le
    (by norm_num : (1 : ℝ) ≤ 2) hexp
  have hBnonneg :
      0 ≤ ((adsdBoundaryCodeEnumeration i).factorBound : ℝ) ^ N := by
    positivity
  refine ⟨hthreshold, ?_⟩
  calc
    ((adsdBoundaryCodeEnumeration i).factorBound : ℝ) ^ N *
        Real.rpow 2
          (-adsdBoundaryLossRate U hU i *
            (adsdBoundarySupportLengthFor U hU j N : ℝ)) ≤
      ((adsdBoundaryCodeEnumeration i).factorBound : ℝ) ^ N *
        Real.rpow 2
          (-adsdBoundaryLossRate U hU i *
            (adsdBoundarySupportNeed U hU i N : ℝ)) :=
      mul_le_mul_of_nonneg_left hrpow hBnonneg
    _ ≤ 1 := hneed.2

open Classical in
/-- The stage starts are defined by plain recursion. The recursive step
uses only the preceding start, the explicit burst length, and the
finite-family supported length; it does not refer to the stream. -/
private noncomputable def adsdBoundaryStageStart
    (U : ℕ → Fin 2)
    (hU : IsWeightedNormal adsdBoundaryAlpha2 U) : ℕ → ℕ
  | 0 => 0
  | j + 1 =>
      let m := adsdBoundaryStageStart U hU j + j + 1
      let n := adsdBoundaryStageStart U hU j + m
      n + adsdBoundarySupportLengthFor U hU j n

open Classical in
/-- The burst length at stage (j) is the preceding length plus (j+1). -/
private noncomputable def adsdBoundaryBurstLength
    (U : ℕ → Fin 2)
    (hU : IsWeightedNormal adsdBoundaryAlpha2 U)
    (j : ℕ) : ℕ :=
  adsdBoundaryStageStart U hU j + j + 1

open Classical in
/-- The supported length chosen at stage (j), using the prefix length
after that stage's burst. -/
private noncomputable def adsdBoundaryStageSupportLength
    (U : ℕ → Fin 2)
    (hU : IsWeightedNormal adsdBoundaryAlpha2 U)
    (j : ℕ) : ℕ :=
  adsdBoundarySupportLengthFor U hU j
    (adsdBoundaryStageStart U hU j +
      adsdBoundaryBurstLength U hU j)

open Classical in
private theorem adsdBoundaryStageStart_zero
    (U : ℕ → Fin 2)
    (hU : IsWeightedNormal adsdBoundaryAlpha2 U) :
    adsdBoundaryStageStart U hU 0 = 0 :=
  rfl

open Classical in
private theorem adsdBoundaryStageStart_succ
    (U : ℕ → Fin 2)
    (hU : IsWeightedNormal adsdBoundaryAlpha2 U)
    (j : ℕ) :
    adsdBoundaryStageStart U hU (j + 1) =
      adsdBoundaryStageStart U hU j +
        adsdBoundaryBurstLength U hU j +
        adsdBoundaryStageSupportLength U hU j := by
  rfl

open Classical in
private theorem adsdBoundaryBurstLength_pos
    (U : ℕ → Fin 2)
    (hU : IsWeightedNormal adsdBoundaryAlpha2 U)
    (j : ℕ) :
    0 < adsdBoundaryBurstLength U hU j := by
  dsimp [adsdBoundaryBurstLength]
  omega

open Classical in
private theorem adsdBoundaryStageStart_ge
    (U : ℕ → Fin 2)
    (hU : IsWeightedNormal adsdBoundaryAlpha2 U)
    (j : ℕ) :
    j ≤ adsdBoundaryStageStart U hU j := by
  induction j with
  | zero =>
      simp [adsdBoundaryStageStart]
  | succ j ih =>
      have hburst : 1 ≤ adsdBoundaryBurstLength U hU j :=
        Nat.succ_le_of_lt (adsdBoundaryBurstLength_pos U hU j)
      have hstart :
          j + 1 ≤ adsdBoundaryStageStart U hU j + 1 := by
        omega
      have hstep :
          adsdBoundaryStageStart U hU j + 1 ≤
            adsdBoundaryStageStart U hU j +
              adsdBoundaryBurstLength U hU j := by
        omega
      rw [adsdBoundaryStageStart_succ]
      omega

open Classical in
private theorem adsdBoundaryStageStart_strictMono
    (U : ℕ → Fin 2)
    (hU : IsWeightedNormal adsdBoundaryAlpha2 U) :
    StrictMono (adsdBoundaryStageStart U hU) := by
  refine strictMono_nat_of_lt_succ fun j => ?_
  rw [adsdBoundaryStageStart_succ]
  have hburst := adsdBoundaryBurstLength_pos U hU j
  omega

open Classical in
/-- Every position lies strictly before the right endpoint of some stage. -/
private theorem adsdBoundary_exists_stage_above
    (U : ℕ → Fin 2)
    (hU : IsWeightedNormal adsdBoundaryAlpha2 U)
    (n : ℕ) :
    ∃ j, n < adsdBoundaryStageStart U hU (j + 1) := by
  refine ⟨n, ?_⟩
  have hbound := adsdBoundaryStageStart_ge U hU (n + 1)
  omega

open Classical in
/-- The canonical stage index is the least stage whose right endpoint
lies strictly after the given position. -/
private noncomputable def adsdBoundaryStageIndex
    (U : ℕ → Fin 2)
    (hU : IsWeightedNormal adsdBoundaryAlpha2 U)
    (n : ℕ) : ℕ :=
  Nat.find (adsdBoundary_exists_stage_above U hU n)

open Classical in
private theorem adsdBoundaryStageIndex_lt_next
    (U : ℕ → Fin 2)
    (hU : IsWeightedNormal adsdBoundaryAlpha2 U)
    (n : ℕ) :
    n < adsdBoundaryStageStart U hU
      (adsdBoundaryStageIndex U hU n + 1) := by
  simpa [adsdBoundaryStageIndex] using
    (Nat.find_spec (adsdBoundary_exists_stage_above U hU n))

open Classical in
/-- A position in the half-open interval between consecutive starts has
exactly that stage index. -/
private theorem adsdBoundaryStageIndex_eq_of_bounds
    (U : ℕ → Fin 2)
    (hU : IsWeightedNormal adsdBoundaryAlpha2 U)
    {j n : ℕ}
    (hlower : adsdBoundaryStageStart U hU j ≤ n)
    (hupper : n < adsdBoundaryStageStart U hU (j + 1)) :
    adsdBoundaryStageIndex U hU n = j := by
  have hmono := adsdBoundaryStageStart_strictMono U hU
  have hminimal : adsdBoundaryStageIndex U hU n ≤ j := by
    simpa [adsdBoundaryStageIndex] using
      (Nat.find_min' (adsdBoundary_exists_stage_above U hU n) hupper)
  apply Nat.le_antisymm hminimal
  by_contra hnot
  have hidxlt : adsdBoundaryStageIndex U hU n < j := by omega
  have hsuccle : adsdBoundaryStageIndex U hU n + 1 ≤ j := by omega
  have hendpoint :
      adsdBoundaryStageStart U hU
          (adsdBoundaryStageIndex U hU n + 1) ≤
        adsdBoundaryStageStart U hU j :=
    hmono.monotone hsuccle
  have hcanonical := adsdBoundaryStageIndex_lt_next U hU n
  omega

open Classical in
/-- The stream is assembled by locating a position in its canonical
stage, then reading either the null burst or the supported input. -/
private noncomputable def adsdBoundaryScheduledStream
    (U : ℕ → Fin 2)
    (hU : IsWeightedNormal adsdBoundaryAlpha2 U)
    (n : ℕ) : Fin 3 :=
  let j := adsdBoundaryStageIndex U hU n
  let t := n - adsdBoundaryStageStart U hU j
  if t < adsdBoundaryBurstLength U hU j then
    adsdBoundaryTwo
  else
    adsdBoundaryEmbed (U (t - adsdBoundaryBurstLength U hU j))

open Classical in
private theorem adsdBoundaryScheduledStream_burst_block
    (U : ℕ → Fin 2)
    (hU : IsWeightedNormal adsdBoundaryAlpha2 U)
    (j t : ℕ)
    (ht : t < adsdBoundaryBurstLength U hU j) :
    adsdBoundaryScheduledStream U hU
        (adsdBoundaryStageStart U hU j + t) = adsdBoundaryTwo := by
  have hupper :
      adsdBoundaryStageStart U hU j + t <
        adsdBoundaryStageStart U hU (j + 1) := by
    rw [adsdBoundaryStageStart_succ]
    omega
  have hindex :=
    adsdBoundaryStageIndex_eq_of_bounds U hU
      (by omega) hupper
  have hOffset :
      adsdBoundaryStageStart U hU j + t -
        adsdBoundaryStageStart U hU j = t := by
    omega
  simp [adsdBoundaryScheduledStream, hindex, hOffset, ht]

open Classical in
private theorem adsdBoundaryScheduledStream_support_block
    (U : ℕ → Fin 2)
    (hU : IsWeightedNormal adsdBoundaryAlpha2 U)
    (j t : ℕ)
    (ht : t < adsdBoundaryStageSupportLength U hU j) :
    adsdBoundaryScheduledStream U hU
        (adsdBoundaryStageStart U hU j +
          adsdBoundaryBurstLength U hU j + t) =
      adsdBoundaryEmbed (U t) := by
  have hupper :
      adsdBoundaryStageStart U hU j +
          adsdBoundaryBurstLength U hU j + t <
        adsdBoundaryStageStart U hU (j + 1) := by
    rw [adsdBoundaryStageStart_succ]
    omega
  have hindex :=
    adsdBoundaryStageIndex_eq_of_bounds U hU
      (by omega) hupper
  have hOffset :
      (adsdBoundaryStageStart U hU j +
          adsdBoundaryBurstLength U hU j + t) -
        adsdBoundaryStageStart U hU j =
          adsdBoundaryBurstLength U hU j + t := by
    omega
  have hnot :
      ¬ adsdBoundaryBurstLength U hU j + t <
        adsdBoundaryBurstLength U hU j := by
    omega
  have hsub :
      adsdBoundaryBurstLength U hU j + t -
        adsdBoundaryBurstLength U hU j = t := by
    omega
  simp [adsdBoundaryScheduledStream, hindex, hOffset, hnot, hsub]

open Classical in
/-- The prefix ending immediately after a burst is the preceding prefix
followed by exactly the burst word. -/
private theorem adsdBoundary_prefixList_burst
    (U : ℕ → Fin 2)
    (hU : IsWeightedNormal adsdBoundaryAlpha2 U)
    (j : ℕ) :
    prefixList (adsdBoundaryScheduledStream U hU)
        (adsdBoundaryStageStart U hU j +
          adsdBoundaryBurstLength U hU j) =
      prefixList (adsdBoundaryScheduledStream U hU)
        (adsdBoundaryStageStart U hU j) ++
        List.replicate (adsdBoundaryBurstLength U hU j)
          adsdBoundaryTwo := by
  rw [prefix_add]
  have htail :
      prefixList
          (fun t =>
            adsdBoundaryScheduledStream U hU
              (adsdBoundaryStageStart U hU j + t))
          (adsdBoundaryBurstLength U hU j) =
        List.replicate (adsdBoundaryBurstLength U hU j)
          adsdBoundaryTwo := by
    apply List.ext_getElem
    · simp only [prefix_length, List.length_replicate]
    · intro t ht₁ _ht₂
      have ht : t < adsdBoundaryBurstLength U hU j := by
        simpa only [prefix_length] using ht₁
      simpa only [prefixList, List.getElem_ofFn, List.getElem_replicate] using
        adsdBoundaryScheduledStream_burst_block U hU j t ht
  rw [htail]

open Classical in
/-- The prefix at the end of a stage is the prefix before its supported
block followed by the corresponding prefix of the supported input. -/
private theorem adsdBoundary_prefixList_support
    (U : ℕ → Fin 2)
    (hU : IsWeightedNormal adsdBoundaryAlpha2 U)
    (j : ℕ) :
    prefixList (adsdBoundaryScheduledStream U hU)
        (adsdBoundaryStageStart U hU (j + 1)) =
      prefixList (adsdBoundaryScheduledStream U hU)
        (adsdBoundaryStageStart U hU j +
          adsdBoundaryBurstLength U hU j) ++
        (prefixList U (adsdBoundaryStageSupportLength U hU j)).map
          adsdBoundaryEmbed := by
  rw [adsdBoundaryStageStart_succ, prefix_add]
  have htail :
      prefixList
          (fun t =>
            adsdBoundaryScheduledStream U hU
              (adsdBoundaryStageStart U hU j +
                adsdBoundaryBurstLength U hU j + t))
          (adsdBoundaryStageSupportLength U hU j) =
        (prefixList U (adsdBoundaryStageSupportLength U hU j)).map
          adsdBoundaryEmbed := by
    apply List.ext_getElem
    · simp only [prefix_length, List.length_map]
    · intro t ht₁ _ht₂
      have ht : t < adsdBoundaryStageSupportLength U hU j := by
        simpa only [prefix_length] using ht₁
      simpa only [prefixList, List.getElem_ofFn, List.getElem_map] using
        adsdBoundaryScheduledStream_support_block U hU j t ht
  rw [htail]

open Classical in
/-- The elementary dyadic growth bound used to dominate the
stage index after the burst. -/
private theorem adsdBoundary_nat_succ_le_two_pow (j : ℕ) :
    j + 1 ≤ 2 ^ (j + 1) := by
  induction j with
  | zero =>
      norm_num
  | succ j ih =>
      have hsmall : j + 2 ≤ 2 * (j + 1) := by omega
      have hmult : 2 * (j + 1) ≤ 2 * 2 ^ (j + 1) :=
        Nat.mul_le_mul_left 2 ih
      have hpow : (2 : ℕ) ^ (j + 2) = 2 ^ (j + 1) * 2 := by
        exact pow_succ (2 : ℕ) (j + 1)
      calc
        j + 2 ≤ 2 * (j + 1) := hsmall
        _ ≤ 2 * 2 ^ (j + 1) := hmult
        _ = 2 ^ (j + 2) := by
          rw [hpow]
          ring

open Classical in
/-- The witness capital after a burst exceeds its stage index. The
preceding prefix costs at most one half per symbol, while the burst
multiplies capital by two at every position. -/
private theorem adsdBoundaryScheduledStream_witness_burst_gain
    (U : ℕ → Fin 2)
    (hU : IsWeightedNormal adsdBoundaryAlpha2 U)
    (j : ℕ) :
    (j : ℝ) <
      adsdBoundaryWitnessGambler.capital
        adsdBoundaryWitnessGambler.start
        (prefixList (adsdBoundaryScheduledStream U hU)
          (adsdBoundaryStageStart U hU j +
            adsdBoundaryBurstLength U hU j)) := by
  rw [adsdBoundary_prefixList_burst U hU j]
  rw [WeightedGambler.capital_append]
  have hrun :
      adsdBoundaryWitnessGambler.run
          adsdBoundaryWitnessGambler.start
          (prefixList (adsdBoundaryScheduledStream U hU)
            (adsdBoundaryStageStart U hU j)) =
        adsdBoundaryWitnessGambler.start :=
    Subsingleton.elim _ _
  rw [hrun, adsdBoundaryWitnessGambler_burst_capital_empty]
  have hlow :
      (1 / 2 : ℝ) ^ adsdBoundaryStageStart U hU j ≤
        adsdBoundaryWitnessGambler.capital
          adsdBoundaryWitnessGambler.start
          (prefixList (adsdBoundaryScheduledStream U hU)
            (adsdBoundaryStageStart U hU j)) := by
    simpa only [prefix_length] using
      adsdBoundaryWitness_capital_half
        (prefixList (adsdBoundaryScheduledStream U hU)
          (adsdBoundaryStageStart U hU j))
  have hnat := adsdBoundary_nat_succ_le_two_pow j
  have hpow : (j + 1 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
    exact_mod_cast hnat
  have hstrict : (j : ℝ) < (j + 1 : ℝ) := by
    exact_mod_cast Nat.lt_succ_self j
  have hpower : (j : ℝ) < (2 : ℝ) ^ (j + 1) :=
    lt_of_lt_of_le hstrict hpow
  have hburst :
      adsdBoundaryBurstLength U hU j =
        adsdBoundaryStageStart U hU j + (j + 1) := by
    simp [adsdBoundaryBurstLength, Nat.add_assoc]
  have hcancel :
      (1 / 2 : ℝ) ^ adsdBoundaryStageStart U hU j *
          (2 : ℝ) ^ adsdBoundaryBurstLength U hU j =
        (2 : ℝ) ^ (j + 1) := by
    rw [hburst]
    calc
      (1 / 2 : ℝ) ^ adsdBoundaryStageStart U hU j *
          (2 : ℝ) ^ (adsdBoundaryStageStart U hU j + (j + 1)) =
        ((2 : ℝ) ^ adsdBoundaryStageStart U hU j)⁻¹ *
          ((2 : ℝ) ^ adsdBoundaryStageStart U hU j *
            (2 : ℝ) ^ (j + 1)) := by
              rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
                inv_pow, pow_add]
      _ = (2 : ℝ) ^ (j + 1) := by
        have hne :
            (2 : ℝ) ^ adsdBoundaryStageStart U hU j ≠ 0 :=
          pow_ne_zero _ (by norm_num)
        field_simp
  calc
    (j : ℝ) < (2 : ℝ) ^ (j + 1) := hpower
    _ = (1 / 2 : ℝ) ^ adsdBoundaryStageStart U hU j *
          (2 : ℝ) ^ adsdBoundaryBurstLength U hU j :=
      hcancel.symm
    _ ≤
        adsdBoundaryWitnessGambler.capital
            adsdBoundaryWitnessGambler.start
            (prefixList (adsdBoundaryScheduledStream U hU)
              (adsdBoundaryStageStart U hU j)) *
          (2 : ℝ) ^ adsdBoundaryBurstLength U hU j :=
      mul_le_mul_of_nonneg_right hlow (by positivity)

open Classical in
/-- Every enumerated code has capital at most one at the end of a stage.
The arbitrary prefix is controlled by its factor bound, and the supported
tail is controlled by the uniform exponential-loss estimate. -/
private theorem adsdBoundaryScheduledStream_code_support_loss
    (U : ℕ → Fin 2)
    (hU : IsWeightedNormal adsdBoundaryAlpha2 U)
    (i j : ℕ) (hij : i ≤ j)
    (s : Fin (adsdBoundaryCodeEnumeration i).states) :
    (adsdBoundaryCodeEnumeration i).toThreeGambler.capital s
        (prefixList (adsdBoundaryScheduledStream U hU)
          (adsdBoundaryStageStart U hU (j + 1))) ≤ 1 := by
  let C := adsdBoundaryCodeEnumeration i
  let n := adsdBoundaryStageStart U hU j +
    adsdBoundaryBurstLength U hU j
  let L := adsdBoundaryStageSupportLength U hU j
  let u := prefixList (adsdBoundaryScheduledStream U hU) n
  let v := (prefixList U L).map adsdBoundaryEmbed
  rw [adsdBoundary_prefixList_support U hU j]
  rw [WeightedGambler.capital_append]
  change
    C.toThreeGambler.capital s u *
      C.toThreeGambler.capital (C.toThreeGambler.run s u) v ≤ 1
  have hA :
      C.toThreeGambler.capital s u ≤ (C.factorBound : ℝ) ^ n := by
    simpa [u] using
      (adsdBoundaryCode_capital_le_pow C s
        (prefixList (adsdBoundaryScheduledStream U hU) n))
  have hL :
      adsdBoundaryLossThreshold U hU i ≤ L ∧
        (C.factorBound : ℝ) ^ n *
          Real.rpow 2
            (-adsdBoundaryLossRate U hU i * (L : ℝ)) ≤ 1 := by
    simpa [C, L, n, adsdBoundaryStageSupportLength] using
      (adsdBoundarySupportLengthFor_spec U hU i j
        (adsdBoundaryStageStart U hU j +
          adsdBoundaryBurstLength U hU j) hij)
  have hloss :=
    adsdBoundaryLossThreshold_spec U hU i
      (C.toThreeGambler.run s u) L hL.1
  rcases hloss with hzero | hbound
  · have hz :
        C.toThreeGambler.capital (C.toThreeGambler.run s u) v = 0 := by
      simpa [v] using hzero
    simp [hz]
  · have hb :
        C.toThreeGambler.capital (C.toThreeGambler.run s u) v ≤
          Real.rpow 2 (-adsdBoundaryLossRate U hU i * (L : ℝ)) := by
      simpa [v] using hbound
    have hDnonneg :=
      C.toThreeGambler.capital_nonneg
        (C.toThreeGambler.run s u) v
    have hBnonneg : 0 ≤ (C.factorBound : ℝ) ^ n := by
      positivity
    calc
      C.toThreeGambler.capital s u *
          C.toThreeGambler.capital (C.toThreeGambler.run s u) v ≤
        (C.factorBound : ℝ) ^ n *
          C.toThreeGambler.capital (C.toThreeGambler.run s u) v :=
        mul_le_mul_of_nonneg_right hA hDnonneg
      _ ≤ (C.factorBound : ℝ) ^ n *
            Real.rpow 2 (-adsdBoundaryLossRate U hU i * (L : ℝ)) :=
        mul_le_mul_of_nonneg_left hb hBnonneg
      _ ≤ 1 := hL.2

open Classical in
/-- Every supported-normal sequence admits the diagonal schedule. The
recursively selected lengths and the canonical interval assembly satisfy
all fields of the fixed schedule structure. -/
theorem adsdBoundary_exists_diagonal_schedule
    (U : ℕ → Fin 2)
    (hU : IsWeightedNormal adsdBoundaryAlpha2 U) :
    Nonempty (ADSDBoundaryDiagonalSchedule U) := by
  let stream := adsdBoundaryScheduledStream U hU
  let S : ADSDBoundaryDiagonalSchedule U :=
    { stream := stream
      stageStart := adsdBoundaryStageStart U hU
      burstLength := adsdBoundaryBurstLength U hU
      supportLength := adsdBoundaryStageSupportLength U hU
      start_zero := adsdBoundaryStageStart_zero U hU
      start_succ := adsdBoundaryStageStart_succ U hU
      burst_positive := adsdBoundaryBurstLength_pos U hU
      burst_block := by
        intro j t ht
        exact adsdBoundaryScheduledStream_burst_block U hU j t ht
      support_block := by
        intro j t ht
        exact adsdBoundaryScheduledStream_support_block U hU j t ht
      witness_burst_gain := by
        intro j
        exact adsdBoundaryScheduledStream_witness_burst_gain U hU j
      code_support_loss := by
        intro i j hij s
        exact adsdBoundaryScheduledStream_code_support_loss
          U hU i j hij s }
  exact ⟨S⟩

end
open Classical in
/-- The boundary counterexample of errata P06 (ADSD, IEEE TIT 2021,
Section IV): for the law `(sqrt 2 / 2, 1 - sqrt 2 / 2, 0)` there is a
sequence whose raw finite-state strong dimension is strictly smaller than
its raw finite-state dimension (they are `0` and `1`), so the printed chain
`dim ≤ Dim` fails for laws with a null letter.
Huang, Lutz, Mayordomo, Stull (2021), ADSD, IV-baseline (corrected). -/
theorem finiteStateDimension_gt_strongDimension_example :
    ∃ (α : LetterDistribution 3) (x : ℕ → Fin 3),
      finiteStateStrongDimension α x < finiteStateDimension α x :=
  finiteStateDimension_gt_strongDimension_of_schedule
    (fun U hU => adsdBoundary_exists_diagonal_schedule U hU)

end Agafonov
