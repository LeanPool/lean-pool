/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.StepDrop.Select
public import LeanPool.OrdinaryChowla.StepDrop.Model
public import LeanPool.OrdinaryChowla.StepDrop.Induction

/-! # Assembly of the one-step statement and fixed-degree induction -/

@[expose] public section
noncomputable section
open OAI.Erdos3
open scoped TensorProduct BigOperators

namespace Chowla.StepDrop

universe u

theorem single {s a b : ℕ} (ha : 2 ≤ a) (hvert : Vertical.{u} a)
    (hb : 2 ≤ b) (hfactor : Chowla.AdaptiveStep.Refiltration.{u} s b) :
    ∃ C : ℕ, 2 ≤ C ∧ Single.{u} s C := by
  obtain ⟨k, hk, hselect⟩ := select ha hvert hb hfactor
  obtain ⟨l, hl, hprepare⟩ := prepare.{u} s
  obtain ⟨m, hm, hmodel⟩ := model_branch.{u} s
  let R : Polynomial ℕ := (Polynomial.X + Polynomial.C k) ^ k
  let V : Polynomial ℕ := (R + Polynomial.C l) ^ l
  obtain ⟨C, hC, hcost⟩ := exists_natPolynomial_eval_budget ((V + Polynomial.C m) ^ m)
  refine ⟨C, hC, ?_⟩
  intro L _ _ d _ _ _ _ D w hw T n p H hp hT hH hn hn' hB
  let r := (p + k) ^ k
  let v := (r + l) ^ l
  have hp' : 0 ≤ p := by linarith
  have hpr : p ≤ r := growth hk hp'
  have hr := hp'.trans hpr
  have hrv : r ≤ v := growth hl hr
  have hv := hr.trans hrv
  have hcost' : (v + m) ^ m ≤ (p + C) ^ C := by
    simpa [v, r, V, R, Polynomial.eval₂_pow] using hcost p hp'
  have hvC := (growth hm hv).trans hcost'
  have hHv := (Real.exp_le_exp.mpr hvC).trans hH
  have hHr := (Real.exp_le_exp.mpr hrv).trans hHv
  have hH' := (Real.exp_pos _).trans_le hH
  obtain ⟨U, hpres, hU, hsig, ⟨B⟩⟩ := hselect D w hw T n p H hp hT hHr hn hB
  have hlo := (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hpr)) hH'.le).trans hn
  have hhi := hn'.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hpr) hH'.le)
  obtain ⟨P⟩ := hprepare D w hw U n r H B (hp.trans hpr) hU hHv hlo hhi hsig
  obtain ⟨G⟩ := hmodel D U r H v B hv hrv hH' (hU.mono hrv) P
  exact ⟨U, hpres, G.weaken hH' hcost'⟩

theorem criterion_of_inputs (hvert : ∃ a : ℕ, 2 ≤ a ∧ Vertical.{u} a)
    (hfactor : ∀ n, ∃ b : ℕ, 2 ≤ b ∧ Chowla.AdaptiveStep.Refiltration.{u} n b) (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ Criterion.{u} s C := by
  obtain ⟨a, ha, hv⟩ := hvert
  refine criterion_of_single (fun n => ?_) s
  obtain ⟨b, hb, hf⟩ := hfactor n
  exact single ha hv hb hf

end Chowla.StepDrop
