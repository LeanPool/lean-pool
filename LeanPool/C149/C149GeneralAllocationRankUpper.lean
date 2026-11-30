/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149GeneralAllocationScalar
public import LeanPool.C149.C149GeneralProfileAttainment
public import LeanPool.C149.C149MovingRankRetainingUpper

/-! The generic integer allocation bound is applied to the actual complex
compatible exponent matrices and their actual generator rank. No block ansatz,
completion frame, allocation optimizer, or desired physical equality is a
premise. Scalar branch specialization remains explicit. -/

@[expose] public section


noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder
namespace C149.GeneralAllocationRankUpper
open C149.GeneralAllocationScalar C149.GeneralRateProfile
open C149.DRE43ThresholdSupport C149.TwoEigenvalueGeometricWrapper
open C149.ScalarSupportMax C149DRE43RankCount C003B.BlockGap

/-- The baseline slope reduced by the trace-weighted overlap gain at contrast `(p - q) / (p +
q)`. -/
def sourceMargin (p q c : ℝ) : ℝ :=
  1-c^2-C149.DRE43TraceScalar.chi (p/q)*
    ((1-c^2)/(1-c^2*((p-q)/(p+q))^2)-(1-c^2))

theorem sourceMargin_le_a (p q c : ℝ) (hq : 0 < q) (hqp : q < p)
    (hc : 0 ≤ c) (hc1 : c < 1) : sourceMargin p q c ≤ 1-c^2 := by
  have hd := C149.DRE43ThresholdSupport.repeated_delta_nonneg p q c hq hqp hc hc1
  unfold sourceMargin
  linarith

section Physical
variable {N : ℕ} (hN : 0 < N) (p q c alpha beta : ℝ)
variable (hq : 0 < q) (hqp : q < p) (hpq : p + q = 1)
variable (hc : 0 ≤ c) (hc1 : c < 1) (ha : 0 < alpha) (hab : alpha < beta)
variable (H : ℝ → ℝ) (ya ys lambdaA : ℝ)
variable (g : AnchorGeometry H
  (fun lambda => supportMax p q c alpha beta lambda (hq.trans hqp) hq hpq hc hc1)
  (1 - c ^ 2) beta ya ys (sourceMargin p q c) lambdaA)
variable (xi : ℝ) (hxi : ya ≤ xi) (hxib : xi < beta)
variable (C0 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ)
variable (F0 F1 : Matrix.unitaryGroup (Fin N ⊕ Fin N) ℂ)
variable (gamma0 gamma1 : (Fin N ⊕ Fin N) → ℝ)
variable (hf : Feasible (repeatedHelper N p q) alpha beta xi C0 F0 F1 gamma0 gamma1)

include hN hq hqp hpq hc hc1 ha hab g hxi hxib hf

theorem compatible_tuple_middle_upper :
    physicalRateOutput C0 (repeatedHelper N p q-C0) c beta F0 F1 gamma0 gamma1 ≤
      finiteAllocation H (1-c^2) beta N xi := by
  have hapos : 0 ≤ 1-c^2 := by nlinarith
  apply all_support_families_upper H
    (fun lambda => supportMax p q c alpha beta lambda (hq.trans hqp) hq hpq hc hc1)
    (1-c^2) alpha beta ya ys (sourceMargin p q c) lambdaA g ?_
    hN xi hxi hxib (rateMatrix F1 gamma1).rank _ ?_ ?_
  · intro lambda hl hm
    exact (supportMax_rank_premises p q c alpha beta lambda (hq.trans hqp) hq
      hqp.le hpq hc hc1 hab.le (hm.trans (sourceMargin_le_a p q c hq hqp hc hc1))).2
  · intro hz
    obtain ⟨hzero,hY⟩ :=
      C149.DRE44.MovingRankRetainingUpper.physical_rate_output_one_label_of_rank_zero
        C0 (repeatedHelper N p q-C0) c beta hc hc1 (ha.le.trans hab.le)
        F0 F1 gamma0 gamma1 hf.gamma0_nonneg hf.gamma0_cap hf.gamma1_nonneg hz
    rw [hY]
    apply mul_le_mul_of_nonneg_left ?_ hapos
    simpa [hzero,C003B.BlockGap.rTr,C003B.PositiveTrace.rTr] using hf.budget
  · intro lambda hl hm
    have hs := C149.DRE43UniversalRankSupport.physical_rate_output_le_generator_rankEnvelope
      hN p q c alpha beta lambda hq hqp hpq hc hc1 ha hab hl hm
      F0 F1 gamma0 gamma1 hf.gamma0_nonneg hf.gamma1_nonneg
      hf.gamma0_cap hf.gamma1_cap hf.compatible C0 (repeatedHelper N p q-C0)
      hf.c0_pos hf.c1_pos (by abel)
    have hi := mul_le_mul_of_nonneg_left hf.budget hl
    have hx : rTr (C0*rateMatrix F0 gamma0+
      (repeatedHelper N p q-C0)*rateMatrix F1 gamma1) =
      rTr (C0*rateMatrix F0 gamma0)+rTr ((repeatedHelper N p q-C0)*rateMatrix F1 gamma1) :=
      rTr_add _ _
    rw [hx] at hs
    linarith

end Physical

theorem profile_middle_upper {N : ℕ} (hN : 0 < N) (p q c alpha beta : ℝ)
    (hq : 0 < q) (hqp : q < p) (hpq : p + q = 1)
    (hc : 0 ≤ c) (hc1 : c < 1) (ha : 0 < alpha) (hab : alpha < beta)
    (H : ℝ → ℝ) (ya ys lambdaA : ℝ)
    (g : AnchorGeometry H
      (fun lambda => supportMax p q c alpha beta lambda (hq.trans hqp) hq hpq hc hc1)
      (1 - c ^ 2) beta ya ys (sourceMargin p q c) lambdaA)
    (xi : ℝ) (hxi : ya ≤ xi) (hxib : xi < beta) :
    profile (repeatedHelper N p q) c alpha beta xi ≤
      finiteAllocation H (1-c^2) beta N xi := by
  let : Nonempty (Fin N ⊕ Fin N) := ⟨Sum.inl ⟨0,hN⟩⟩
  obtain ⟨C0,F0,F1,gamma0,gamma1,hf,he⟩ :=
    C149.GeneralProfileAttainment.exists_profile_maximizer
      (repeatedHelper N p q) c alpha beta xi
      (repeatedHelper_posDef N hN p q (hq.trans hqp) hq).posSemidef
      hc hc1 ha.le hab.le (g.anchor_nonneg.trans hxi)
  rw [he]
  exact compatible_tuple_middle_upper hN p q c alpha beta hq hqp hpq hc hc1 ha hab
    H ya ys lambdaA g xi hxi hxib C0 F0 F1 gamma0 gamma1 hf

/-- Zero multiplier gives the source saturation upper at every input. It
uses the actual matrix support, with no large-input simplification of a qubit
ansatz and no proposed optimizer premise. -/
theorem profile_saturation_upper {N : ℕ} (hN : 0 < N) (p q c alpha beta : ℝ)
    (hq : 0 < q) (hqp : q < p) (hpq : p + q = 1)
    (hc : 0 ≤ c) (hc1 : c < 1) (ha : 0 < alpha) (hab : alpha < beta)
    (hmargin : 0 ≤ sourceMargin p q c) (ys : ℝ) (hys : ys ≤ beta)
    (hS : supportMax p q c alpha beta 0 (hq.trans hqp) hq hpq hc hc1 = (1 - c ^ 2) * ys)
    (xi : ℝ) (hxi : 0 ≤ xi) :
    profile (repeatedHelper N p q) c alpha beta xi ≤ (1-c^2)*beta := by
  let : Nonempty (Fin N ⊕ Fin N) := ⟨Sum.inl ⟨0,hN⟩⟩
  obtain ⟨C0,F0,F1,gamma0,gamma1,hf,he⟩ :=
    C149.GeneralProfileAttainment.exists_profile_maximizer
      (repeatedHelper N p q) c alpha beta xi
      (repeatedHelper_posDef N hN p q (hq.trans hqp) hq).posSemidef
      hc hc1 ha.le hab.le hxi
  rw [he]
  have hs := C149.DRE43UniversalRankSupport.physical_rate_output_le_generator_rankEnvelope
    hN p q c alpha beta 0 hq hqp hpq hc hc1 ha hab le_rfl hmargin
    F0 F1 gamma0 gamma1 hf.gamma0_nonneg hf.gamma1_nonneg
    hf.gamma0_cap hf.gamma1_cap hf.compatible C0 (repeatedHelper N p q-C0)
    hf.c0_pos hf.c1_pos (by abel)
  simp only [zero_mul,sub_zero] at hs
  have hapos : 0 ≤ 1-c^2 := by nlinarith
  have hSb : supportMax p q c alpha beta 0 (hq.trans hqp) hq hpq hc hc1 ≤ (1-c^2)*beta := by
    rw [hS]
    exact mul_le_mul_of_nonneg_left hys hapos
  apply hs.trans
  let j := (rateMatrix F1 gamma1).rank
  change rankEnvelope N j alpha beta (1-c^2)
    (supportMax p q c alpha beta 0 (hq.trans hqp) hq hpq hc hc1) ≤ _
  by_cases hjN : j ≤ N
  · simp only [rankEnvelope,hjN,ite_true,lowEnvelope]
    have hn : 0 < (N:ℝ) := by exact_mod_cast hN
    apply (div_le_iff₀ hn).mpr
    nlinarith [mul_le_mul_of_nonneg_left hSb (Nat.cast_nonneg j)]
  · have hh := C149.DRE43PhysicalRankSupport.rankEnvelope_high_le_full_at_source
      hN (by omega : N ≤ j) p q c alpha beta 0 (hq.trans hqp) hq hqp hpq hc hc1 hab.le hapos
    rw [rank_envelope_at_full alpha beta (1-c^2-0) _ hN] at hh
    simpa only [sub_zero] using hh.trans hSb

end C149.GeneralAllocationRankUpper
