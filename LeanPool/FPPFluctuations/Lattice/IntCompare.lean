/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.IntCoordinates
public import LeanPool.FPPFluctuations.Lattice.IntCuts.Defs
public import LeanPool.FPPFluctuations.Lattice.IntLocalEvent
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
public import LeanPool.FPPFluctuations.Lattice.ScWidth.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import Mathlib.Algebra.Order.Round
public import Mathlib.Order.Filter.AtTopBot.Basic
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import LeanPool.FPPFluctuations.Frozen.Lattice.ScaleRSpec
import LeanPool.FPPFluctuations.Lattice.IntMoments
import LeanPool.FPPFluctuations.Lattice.IntPowerScale
import LeanPool.FPPFluctuations.Lattice.IntRecords
import LeanPool.FPPFluctuations.Lattice.IntVariance
import LeanPool.FPPFluctuations.Lattice.ScScale.Envelope
import LeanPool.FPPFluctuations.Lattice.ScScale.Testing
import LeanPool.FPPFluctuations.Lattice.ScWidth.Spec
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Comparison of the shorter-length envelope with the intrinsic scale

The contradiction from the record-scale variance test is from
`intrinsic.tex`, lines 545–560 and 613–617.
-/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

/-- The envelope comparison conditional on the rounded tail, the second-difference
bound, the cheap subsequence, and the two probability estimates for the variance test. -/
theorem int_envelope_le_scaleR_of_inputs
    {Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop}
    (h_measure_abs_passageTime_round_sub_gt_le_envelopeB_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0)
        [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : Adm F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ρ : ℝ) (_hρ : 0 < ρ)
        (_hρ' : ρ < 1 / 2),
        ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 2 → ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 1 ≤ x →
          P {ω | C * x ^ 2 * envelopeB μ ρ 1 n t <
              |(passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) - n * slopeCost μ t|} ≤
            ENNReal.ofReal (Real.exp (-x)))
    (h_secondDiff_le_rpow_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : Adm F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ε : ℝ) (_hε : 0 < ε)
        (_hε' : ε < 1 / 2),
        ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 2 → ∀ u : ℝ, 0 < u → u ≤ 1 →
          secondDiff μ t u ≤ C * u ^ ((3 : ℝ) / 2 - ε))
    (h_int_cheap_subseq_of_envelope_le :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : Adm F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K)
        (n : ℕ → ℕ) (t : ℕ → ℝ) (_hn : Tendsto n atTop atTop) (_ht : ∀ j, |t j| ≤ 1)
        (_hcmp : ∀ᶠ j in atTop,
          envelopeB μ (1 / 10) 1 (n j) (t j) ≤ K * scaleR μ (n j) (t j)),
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ h : ℚ, 0 < h ∧ ∃ η : ℝ, 0 < η ∧
          ∀ᶠ j in atTop, ENNReal.ofReal η ≤ P (intCheapEvent μ (n (φ j)) (t (φ j)) h η))
    (h_int_measure_good_cuts :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ β : ℝ, 0 < β ∧ Integrable (fun x : ℝ≥0 => Real.exp (β * x)) F)
        (_hatom : Adm F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
        (n : ℕ → ℕ) (t : ℕ → ℝ) (_hn : Tendsto n atTop atTop) (_ht : ∀ j, |t j| ≤ 1)
        (_hplateau : ∀ k : ℝ, 1 ≤ k → ∀ᶠ j in atTop,
          envelopeB μ (1 / 10) 1 (k * n j) (t j) = k ^ (1 / 10 : ℝ) * envelopeB μ (1 / 10) 1 (n j)
          (t j))
        (_hnear : ∀ᶠ j in atTop, envelopeB μ (1 / 10) 1 (n j) (t j) ≤ 2 * scaleR μ (n j) (t j)),
        ∃ M : ℝ, 0 < M ∧ ∀ L : ℕ, 1 ≤ L →
          ∃ A : ℝ, 0 < A ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
            ∀ᶠ j in atTop,
              let N := L * n j
              let Q := envelopeB μ (1 / 10) 1 N (t j)
              let w := scWidth μ N (t j) Q
              ∃ hw : 0 < w, ENNReal.ofReal (1 / 2 : ℝ) ≤
                P (intGoodCuts μ (t j) (symmSecant μ (t j) (w / N)) Q w M A hw N k))
    (h_int_local_variance_tests :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : Adm F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
        (n : ℕ → ℕ) (t : ℕ → ℝ) (_hn : Tendsto n atTop atTop) (_ht : ∀ j, |t j| ≤ 1)
        (_hplateau : ∀ k : ℝ, 1 ≤ k → ∀ᶠ j in atTop,
          envelopeB μ (1 / 10) 1 (k * n j) (t j) = k ^ (1 / 10 : ℝ) * envelopeB μ (1 / 10) 1 (n j)
          (t j))
        (_hnear : ∀ᶠ j in atTop, envelopeB μ (1 / 10) 1 (n j) (t j) ≤ 2 * scaleR μ (n j) (t j))
        (h : ℚ) (_hh : 0 < h) (η : ℝ) (_hη : 0 < η)
        (_hcheap : ∀ᶠ j in atTop, ENNReal.ofReal η ≤ P (intCheapEvent μ (n j) (t j) h η))
        (M : ℝ) (_hM : 0 < M),
        ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
          ∃ R p : ℝ, 0 < R ∧ 0 < p ∧
            ∀ᶠ j in atTop, ∀ a i : ℤ,
              let N := L * n j
              let Q := envelopeB μ (1 / 10) 1 N (t j)
              ∃ w : ℝ, ∃ hw : 0 < w,
                (N : ℝ) * secondDiff μ (t j) (w / N) = Q ∧
                ENNReal.ofReal p ≤ P (intLocalTest μ (t j)
                  (symmSecant μ (t j) (w / N)) Q w M R hw a (a + N) i))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : Adm F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ s : ℝ, 1 ≤ s →
      envelopeB μ (1 / 10) 1 s t ≤ C * scaleR μ s t := by
  classical
  by_contra hcomparison
  push Not at hcomparison
  choose t ht s hs hlarge using fun j : ℕ =>
    hcomparison ((j : ℝ) + 1) (by positivity)
  have hdiv : Tendsto (fun j =>
      envelopeB μ (1 / 10) 1 (s j) (t j) / scaleR μ (s j) (t j)) atTop atTop := by
    refine tendsto_atTop.2 fun D => ?_
    obtain ⟨J, hJ⟩ := exists_nat_gt D
    filter_upwards [eventually_ge_atTop J] with j hj
    have hj' : (J : ℝ) ≤ j := by exact_mod_cast hj
    have hR := (scaleR_spec μ (zero_lt_one.trans_le (hs j)) (t j)).1
    have hratio := (lt_div_iff₀ hR).2 (hlarge j)
    exact (hJ.le.trans (hj'.trans (le_add_of_nonneg_right zero_le_one))).trans hratio.le
  obtain ⟨b, hb, hsecond⟩ :=
    h_secondDiff_le_rpow_of_atom_lt_half F hexp hatom P hP μ hμ
      (1 / 4) (by norm_num) (by norm_num)
  obtain ⟨c, hc, hgrowth⟩ :=
    int_scaleR_growth_ge_of_secondDiff_le μ (p := (3 : ℝ) / 2 - 1 / 4)
      (by norm_num) hb zero_lt_one (fun t ht => hsecond t (ht.trans (by norm_num)))
  have hgrowth' : ∀ t : ℝ, |t| ≤ 1 → ∀ s : ℝ, 1 ≤ s →
      c * s ^ (1 / 6 : ℝ) ≤ scaleR μ s t := by
    intro t ht s hs
    have h := hgrowth t ht s hs
    rwa [show (((3 : ℝ) / 2 - 1 / 4) - 1) / (2 * (3 / 2 - 1 / 4) - 1) =
      1 / 6 by norm_num] at h
  obtain ⟨n, hn₁, hn, hnear, hplateau⟩ :=
    int_rounded_envelope_records μ hc hgrowth' s t hs ht hdiv
  obtain ⟨φ, hφ, h, hh, η, hη, hcheap⟩ :=
    h_int_cheap_subseq_of_envelope_le F hexp hatom P hP μ hμ 2 (by norm_num)
      n t hn ht (Eventually.of_forall hnear)
  have hφtop : Tendsto φ atTop atTop := hφ.tendsto_atTop
  let m := n ∘ φ
  let u := t ∘ φ
  have hm : Tendsto m atTop atTop := hn.comp hφtop
  have hu (j : ℕ) : |u j| ≤ 1 := ht (φ j)
  have hm₁ (j : ℕ) : 1 ≤ m j := hn₁ (φ j)
  have hnear' : ∀ᶠ j in atTop,
      envelopeB μ (1 / 10) 1 (m j) (u j) ≤ 2 * scaleR μ (m j) (u j) :=
    Eventually.of_forall fun j => hnear (φ j)
  have hplateau' (d : ℝ) (hd : 1 ≤ d) : ∀ᶠ j in atTop,
      envelopeB μ (1 / 10) 1 (d * m j) (u j) =
        d ^ (1 / 10 : ℝ) * envelopeB μ (1 / 10) 1 (m j) (u j) :=
    hφtop.eventually (hplateau d hd)
  obtain ⟨M, hM, hcuts⟩ :=
    h_int_measure_good_cuts F hexp hatom P hP μ hμ m u hm hu hplateau' hnear'
  obtain ⟨L, hL, hlocal⟩ :=
    h_int_local_variance_tests F hexp hatom P hP μ hμ m u hm hu hplateau' hnear'
      h hh η hη hcheap M hM
  obtain ⟨R, p, hR, hp, htests⟩ := hlocal L le_rfl
  obtain ⟨A, hA, k₀, hk₀, hgood⟩ := hcuts L hL
  obtain ⟨V, hV, hvariance⟩ := int_variance_lower_of_window_tests F P hP A R p hA hR hp
  obtain ⟨U, hU, htail⟩ :=
    h_measure_abs_passageTime_round_sub_gt_le_envelopeB_of_atom_lt_half
      F hexp hatom P hP μ hμ (1 / 10) (by norm_num) (by norm_num)
  obtain ⟨D, hD, hmoment⟩ := int_memLp_evariance_of_tail_uniform
  -- Choose one dilation after all constants in the variance comparison are fixed.
  have hgrow : Tendsto (fun k : ℕ => (k : ℝ) ^ (3 / 10 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  obtain ⟨k, hk, hklarge⟩ := ((eventually_ge_atTop k₀).and
    (hgrow.eventually_gt_atTop (V * (D * U)))).exists
  have hk₁ : 1 ≤ k := hk₀.trans hk
  have hkℝ : (1 : ℝ) ≤ k := by exact_mod_cast hk₁
  have hLℝ : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hkL : (1 : ℝ) ≤ (k : ℝ) * L := one_le_mul_of_one_le_of_one_le hkℝ hLℝ
  obtain ⟨j, ⟨hcut, htest⟩, hflatL, hflatkL⟩ :=
    (((hgood k hk).and htests).and ((hplateau' L hLℝ).and
      (hplateau' ((k : ℝ) * L) hkL))).exists
  let N := L * m j
  let τ := u j
  let Q := envelopeB μ (1 / 10) 1 N τ
  let w := scWidth μ N τ Q
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (Nat.ne_of_gt hL) (Nat.ne_of_gt (hm₁ j)))
  have hNℝ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos := zero_lt_one.trans_le hNℝ
  have hQ : 0 < Q := by
    have hle := scaleRA_le_envelopeB μ (show (0 : ℝ) < 1 / 10 by norm_num) zero_lt_one hNℝ τ
    rw [scaleRA_one] at hle
    exact ((scaleR_spec μ hNpos τ).1).trans_le hle
  obtain ⟨hw, hcut⟩ : ∃ hw : 0 < w, ENNReal.ofReal (1 / 2 : ℝ) ≤
      P (intGoodCuts μ τ (symmSecant μ τ (w / N)) Q w M A hw N k) := hcut
  have htest' (a i : ℤ) :
      ENNReal.ofReal p ≤ P (intLocalTest μ τ (symmSecant μ τ (w / N)) Q w M R hw a (a + N) i) := by
    obtain ⟨v, hv, hroot, hvtest⟩ := htest a i
    change (N : ℝ) * secondDiff μ τ (v / N) = Q at hroot
    have heq : v = w := scWidth_unique μ hNpos hQ τ v hv hroot
    subst v
    exact hvtest
  have hscale : envelopeB μ (1 / 10) 1 (k * N : ℕ) τ = (k : ℝ) ^ (1 / 10 : ℝ) * Q := by
    dsimp only [N, Q, τ]
    push_cast
    rw [← mul_assoc, hflatkL, hflatL, Real.mul_rpow (Nat.cast_nonneg k) (Nat.cast_nonneg L),
    mul_assoc]
  have hkN : 1 ≤ k * N := Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (Nat.ne_of_gt hk₁) (Nat.ne_of_gt hN))
  let T (ω : Config 1) : ℝ :=
    passageTime ω 0 (vtx (k * N : ℕ) (round (((k * N : ℕ) : ℝ) * τ)))
  let q := U * ((k : ℝ) ^ (1 / 10 : ℝ) * Q)
  have hq : 0 < q := mul_pos hU (mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hkℝ) _) hQ)
  obtain ⟨hTp, hupper⟩ := hmoment P (T := T) (measurable_passageTime_real _ _)
    ((k * N : ℕ) * slopeCost μ τ) q hq (by
      intro x hx
      have ht' := htail τ ((hu j).trans (by norm_num)) (k * N) hkN x hx
      rw [hscale] at ht'
      rw [show x ^ 2 * q = U * x ^ 2 * ((k : ℝ) ^ (1 / 10 : ℝ) * Q) by
        dsimp only [q]
        ring]
      exact ht')
  have hstd : Real.sqrt ((evariance T P).toReal) ≤ D * q := by
    have hle := Real.sqrt_le_sqrt (ENNReal.toReal_le_of_le_ofReal (sq_nonneg (D * q)) hupper)
    simpa only [Real.sqrt_sq (mul_nonneg hD.le hq.le)] using hle
  have hlower := hvariance μ τ (symmSecant μ τ (w / N)) Q w M hQ hw N k hN hk₁
    hTp hcut (fun l i _ => htest' ((l.val : ℤ) * N) i)
  have hbound : (k : ℝ) * Q ≤ (V * (D * U)) * (k : ℝ) ^ (7 / 10 : ℝ) * Q := by
    have hkpos := zero_lt_one.trans_le hkℝ
    calc
      _ ≤ V * (k : ℝ) ^ (3 / 5 : ℝ) * (D * q) :=
        hlower.trans (mul_le_mul_of_nonneg_left hstd (mul_nonneg hV.le (Real.rpow_nonneg hkpos.le
        _)))
      _ = (V * (D * U)) * ((k : ℝ) ^ (3 / 5 : ℝ) * (k : ℝ) ^ (1 / 10 : ℝ)) * Q := by
        dsimp only [q]
        ring
      _ = _ := by rw [← Real.rpow_add hkpos, show (3 / 5 + 1 / 10 : ℝ) = 7 / 10 by norm_num]
  have hkfactor : (k : ℝ) =
      (k : ℝ) ^ (3 / 10 : ℝ) * (k : ℝ) ^ (7 / 10 : ℝ) := by
    rw [← Real.rpow_add (zero_lt_one.trans_le hkℝ),
      show (3 / 10 + 7 / 10 : ℝ) = 1 by norm_num, Real.rpow_one]
  have hlt : (V * (D * U)) * (k : ℝ) ^ (7 / 10 : ℝ) < (k : ℝ) := by
    calc
      _ < (k : ℝ) ^ (3 / 10 : ℝ) * (k : ℝ) ^ (7 / 10 : ℝ) :=
        mul_lt_mul_of_pos_right hklarge (Real.rpow_pos_of_pos (zero_lt_one.trans_le hkℝ) _)
      _ = _ := hkfactor.symm
  exact (mul_lt_mul_of_pos_right hlt hQ).not_ge hbound

end FPPLattice
