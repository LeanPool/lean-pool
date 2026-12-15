/-
Copyright (c) 2026 Sebastião de Abreu Cavalcante. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastião de Abreu Cavalcante, Lean Pool contributors
-/
module

public import LeanPool.DeBruijnNewman.Growth
public import TauCeti.Analysis.Complex.GrowthOrder
import TauCeti.Analysis.Complex.Hadamard.OrderOne
import TauCeti.Analysis.Complex.GrowthOrder.Zero.Summability
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! # Polynomial approximation of the time-zero de Bruijn–Newman transform -/

public section

open Asymptotics Bornology Complex Filter Metric Polynomial Set TauCeti Topology

namespace DBN

private theorem orderLE_H_zero : OrderLE (H 0) 1 := by
  rw [orderLE_def]
  intro exponent he
  let ε : ℝ := (exponent - 1) / 4
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨C, hC, growth⟩ := growth_G hε
  have hpower : 1 + 2 * ε < exponent := by dsimp [ε]; linarith
  have hbound : H 0 =O[cobounded ℂ] fun z ↦
      Real.exp ((C * 2 ^ (1 / 2 + ε)) * ‖z‖ ^ (1 + 2 * ε)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop (1 : ℝ)] with z hz
    rw [one_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← G_sq]
    refine (growth (z ^ 2)).trans (Real.exp_le_exp.mpr ?_)
    rw [norm_pow]
    calc
      C * (1 + ‖z‖ ^ 2) ^ (1 / 2 + ε) ≤ C * (2 * ‖z‖ ^ 2) ^ (1 / 2 + ε) := by
        gcongr
        nlinarith
      _ = _ := by
        rw [Real.mul_rpow (by norm_num) (sq_nonneg _), ← Real.rpow_natCast_mul (norm_nonneg z)]
        norm_num
        ring_nf
  exact hbound.trans (isBigO_exp_mul_norm_rpow _ hpower)

private theorem even_divisor {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (heven : ∀ z, f (-z) = f z) (z : ℂ) :
    MeromorphicOn.divisor f univ (-z) = MeromorphicOn.divisor f univ z := by
  have hm : MeromorphicOn f univ := fun w _ ↦ (hf.analyticAt w).meromorphicAt
  rw [MeromorphicOn.divisor_apply hm (mem_univ _), MeromorphicOn.divisor_apply hm (mem_univ _)]
  have hcomp := meromorphicOrderAt_comp_of_deriv_ne_zero (f := f) (g := Neg.neg) (x := z)
    (by fun_prop) (by simp)
  rw [show f ∘ Neg.neg = f from funext heven] at hcomp
  rw [hcomp]

private theorem zero_logDeriv_of_even {f : ℂ → ℂ} (heven : ∀ z, f (-z) = f z) :
    logDeriv f 0 = 0 := by
  have h := deriv_comp_neg (f := f) (x := (0 : ℂ))
  rw [funext heven, neg_zero] at h
  rw [logDeriv_apply, show deriv f 0 = 0 by linear_combination h / 2, zero_div]

/-- An even entire function of order at most one, nonzero at zero and with only real zeros,
is a locally uniform limit of real-rooted polynomials. -/
theorem isRealRootedLimit_of_even_orderLE_one {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (horder : OrderLE f 1) (hzero : f 0 ≠ 0)
    (heven : ∀ z, f (-z) = f z) (hreal : OnlyRealZeros f) : IsRealRootedLimit f := by
  classical
  let divisor := MeromorphicOn.divisor f univ
  let Root := divisor.support
  let multiplicity (r : Root) := (divisor r).toNat
  let slope (r : Root) := (r : ℂ)⁻¹
  let negate (r : Root) : Root :=
    ⟨-(r : ℂ), fun h ↦ r.property ((even_divisor hf heven r).symm.trans h)⟩
  have hinvolution (r : Root) : negate (negate r) = r := Subtype.ext (neg_neg _)
  have hmult (r : Root) : multiplicity (negate r) = multiplicity r :=
    congrArg Int.toNat (even_divisor hf heven r)
  have hzero_of_root (r : Root) : f r = 0 := by
    by_contra hn
    exact r.property (AnalyticAt.divisor_apply_eq_zero (hf.analyticAt r) hn)
  have hfinite (n : ℕ) :
      {r : Root | ‖(r : ℂ)‖ ≤ (n : ℝ)}.Finite := by
    have h := (Function.locallyFinsupp.locallyFiniteSupport divisor)
      |>.finite_inter_support_of_isCompact
      (isCompact_closedBall (0 : ℂ) (n : ℝ))
    refine (h.preimage Subtype.val_injective.injOn).subset ?_
    intro r hr
    change (r : ℂ) ∈ closedBall (0 : ℂ) (n : ℝ) ∩ divisor.support
    exact ⟨by simpa only [mem_closedBall, dist_zero_right, mem_ofPred_eq] using hr, r.property⟩
  let roots (n : ℕ) := (hfinite n).toFinset
  have hsymmetric (n : ℕ) (r : Root) (hr : r ∈ roots n) : negate r ∈ roots n := by
    simpa only [roots, Set.Finite.mem_toFinset, mem_ofPred_eq, negate, norm_neg] using hr
  have hcofinal : Tendsto roots atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro s
    have hroot (r : Root) : ∀ᶠ n in atTop, r ∈ roots n := by
      obtain ⟨bound, hb⟩ := exists_nat_ge ‖(r : ℂ)‖
      filter_upwards [eventually_ge_atTop bound] with n hn
      exact (Set.Finite.mem_toFinset _).2 (hb.trans (by exact_mod_cast hn))
    exact ((Filter.eventually_all_finset s).2 (fun r _ ↦ hroot r)).mono (fun _ hn ↦ hn)
  let P (n : ℕ) : ℂ[X] :=
    C (f 0) * ∏ r ∈ roots n, (1 - C (slope r) * X) ^ multiplicity r
  have heval (n : ℕ) (z : ℂ) :
      (P n).eval z =
        f 0 * ∏ r ∈ roots n, (1 - slope r * z) ^ multiplicity r := by
    simp only [P, eval_mul, eval_C, eval_prod, eval_pow, eval_sub, eval_one, eval_X]
  refine ⟨P, ?_, ?_⟩
  · intro n z hz
    change (P n).eval z = 0 at hz
    rw [heval] at hz
    obtain ⟨r, -, hr⟩ := Finset.prod_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left hzero)
    have hz' : slope r * z = 1 := (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hr)).symm
    have hr0 : (r : ℂ) ≠ 0 := fun h ↦ hzero (h ▸ hzero_of_root r)
    have heq : z = (r : ℂ) := ((inv_mul_eq_one₀ hr0).mp hz').symm
    exact heq ▸ hreal r (hzero_of_root r)
  · have hproduct : TendstoLocallyUniformlyOn
        (fun indices z ↦ ∏ r ∈ indices, weierstrassFactor 1 (slope r * z) ^ multiplicity r)
        (divisorProductOne f) atTop univ := by
      rw [divisorProductOne_eq]
      exact hasProdLocallyUniformlyOn_weierstrassFactor_one_pow slope multiplicity
        (horder.summable_divisor_toNat_mul_norm_inv_sq hf (by norm_num))
    rw [tendstoLocallyUniformlyOn_univ] at hproduct
    have hseq : TendstoLocallyUniformly
        (fun n z ↦ ∏ r ∈ roots n, weierstrassFactor 1 (slope r * z) ^ multiplicity r)
        (divisorProductOne f) atTop := by
      intro u hu x
      obtain ⟨v, hv, htail⟩ := hproduct u hu x
      exact ⟨v, hv, hcofinal.eventually htail⟩
    have hlim := (uniformContinuous_const_smul (f 0)).comp_tendstoLocallyUniformly hseq
    refine (hlim.congr ?_).congr_right ?_
    · intro n z
      rw [Function.comp_apply, smul_eq_mul, heval]
      simp_rw [weierstrassFactor_one_left, mul_pow, Finset.prod_mul_distrib]
      have hexp : (∏ r ∈ roots n, Complex.exp (slope r * z) ^ multiplicity r) = 1 := by
        apply Finset.prod_involution (fun r _ ↦ negate r)
        · intro r _
          rw [hmult, ← mul_pow]
          simp [slope, negate, neg_mul, ← Complex.exp_add]
        · intro r _ _ heq
          have h := congrArg Subtype.val heq
          change -(r : ℂ) = (r : ℂ) at h
          have hr0 : (r : ℂ) = 0 := by linear_combination -h / 2
          exact hzero (hr0 ▸ hzero_of_root r)
        · exact hsymmetric n
        · intro r _; exact hinvolution r
      rw [hexp, mul_one]
    · intro z
      simpa [Function.comp_apply, smul_eq_mul, zero_logDeriv_of_even heven] using
        (horder.eq_mul_cexp_logDeriv_mul_divisorProductOne hf hzero z).symm

/-- Real-rootedness at time zero supplies the polynomial approximation in de Bruijn's theorem. -/
theorem H_zero_approx_by_polynomials (h : OnlyRealZeros (H 0)) : IsRealRootedLimit (H 0) :=
  isRealRootedLimit_of_even_orderLE_one (differentiable_H 0) orderLE_H_zero (H_zero_ne_zero 0)
    H_zero_even h

end DBN
