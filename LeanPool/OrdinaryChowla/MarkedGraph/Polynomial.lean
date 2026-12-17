/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Sieve.Polynomial
public import LeanPool.OrdinaryChowla.Direct.Transfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Cyclic detection of polynomial phases -/

@[expose] public section
open Finset
open scoped ComplexConjugate
noncomputable section
namespace Chowla.MarkedGraph
open Chowla.Sieve OAI.Erdos3 Polynomial Real
open scoped BigOperators

variable {N a b j : ℕ} [NeZero N]

private def cutInput (f : ZMod N → ℂ) (a b : ℕ) : ZMod N → ℂ :=
  fun z => f z * finiteIndicator (cyclicInterval (a : ZMod N) (b - a)) z

private lemma outside (f : ZMod N → ℂ) (z : ZMod N)
    (hab : a ≤ b) (hb : b ≤ N) (hz : ¬ (a ≤ z.val ∧ z.val < b)) :
    cutInput f a b z = 0 := by
  simp [cutInput, finiteIndicator, mem_cyclicInterval_representatives a b hab hb, hz]

/-- On an interval shorter than half the period or on a single point,
a translation turns the polynomial into one on a prefix. -/
private lemma polynomial_cut_gowers (f : ZMod N → ℂ)
    (hab : a ≤ b) (hb : b ≤ N) (hw : 2 * (b - a) ≤ N ∨ b ≤ a + 1)
    (F : Polynomial ℝ) (hf : F.natDegree ≤ j) :
    gowersNorm (j + 1) (fun x => ePhase (F.eval x.val) * cutInput f a b x) =
      gowersNorm (j + 1) (cutInput f a b) := by
  rcases hw with hw | hw
  · let g (x : ZMod N) := cutInput f a b (a + x)
    have hg (x : ZMod N) (hx : b - a ≤ x.val) : g x = 0 := by
      have hn : (a : ZMod N) + x ∉ cyclicInterval (a : ZMod N) (b - a) := by
        intro he
        obtain ⟨k, hk, hke⟩ := mem_image.mp he
        have hkn := mem_range.mp hk
        have heq : (k : ZMod N) = x := add_left_cancel hke
        rw [← heq, ZMod.val_natCast_of_lt (by omega : k < N)] at hx
        omega
      simp [g, cutInput, finiteIndicator, hn]
    have he : (fun x : ZMod N => ePhase (F.eval ((a : ZMod N) + x).val) * g x) =
        (fun x => ePhase ((taylor (a : ℝ) F).eval x.val) * g x) := by
      funext x
      rcases lt_or_ge x.val (b - a) with hx|hx
      · have ha : ((a : ZMod N) + x).val = a + x.val := by
          rw [ZMod.val_add, ZMod.val_natCast_of_lt (by omega : a<N), Nat.mod_eq_of_lt (by omega)]
        rw [ha, taylor_eval, Nat.cast_add, add_comm (a : ℝ)]
      · rw [hg x hx, mul_zero, mul_zero]
    rw [← gowersNorm_translate _ _ (a : ZMod N)]
    change gowersNorm (j + 1) (fun x => ePhase (F.eval ((a : ZMod N) + x).val) * g x) = _
    rw [he, gowersNorm_polynomial hw _ ((natDegree_taylor F (a : ℝ)).le.trans hf) g hg]
    exact gowersNorm_translate _ (cutInput f a b) a
  · have he : (fun x => ePhase (F.eval x.val) * cutInput f a b x) =
        (fun x => ePhase (F.eval a) * cutInput f a b x) := by
      funext x
      by_cases hx : a ≤ x.val ∧ x.val < b
      · rw [show x.val = a by omega]
      · rw [outside f x hab hb hx, mul_zero, mul_zero]
    rw [he, gowersNorm_const_mul, norm_ePhase, one_mul]

private lemma norm_cut (f : ZMod N → ℂ)
    (hab : a ≤ b) (hb : b ≤ N) (hw : 2 * (b - a) ≤ N ∨ b ≤ a + 1)
    (F : Polynomial ℝ) (hf : F.natDegree ≤ j) :
    ‖finiteCorrelation univ (cutInput f a b) (fun x => ePhase (F.eval x.val))‖ ≤
      gowersNorm (j + 1) (cutInput f a b) := by
  have hs := norm_expect_le_gowersNorm j
    (fun x : ZMod N => ePhase ((-F).eval x.val) * cutInput f a b x)
  rw [polynomial_cut_gowers f hab hb hw _ (by simpa using hf)] at hs
  refine le_trans (le_of_eq (congrArg norm (expect_congr rfl fun x _ => ?_))) hs
  rw [eval_neg, ← zero_sub, ePhase_sub, ePhase_zero, one_mul, mul_comm]

private lemma decompose (f : ZMod N → ℂ) (u : ZMod N → ℂ) :
    finiteCorrelation univ f u =
      finiteCorrelation univ (cutInput f 0 (N / 2)) u +
      finiteCorrelation univ (cutInput f (N / 2) (2 * (N / 2))) u +
      finiteCorrelation univ (cutInput f (2 * (N / 2)) N) u := by
  have h₁ : N / 2 ≤ 2 * (N / 2) := by omega
  have h₂ : 2 * (N / 2) ≤ N := by omega
  have h₃ : N / 2 ≤ N := h₁.trans h₂
  unfold finiteCorrelation
  simp only [← Finset.expect_add_distrib]
  apply expect_congr rfl
  intro x _
  rw [← add_mul, ← add_mul]
  congr 1
  simp only [cutInput, finiteIndicator, mem_cyclicInterval_representatives _ _ (Nat.zero_le _) h₃,
    mem_cyclicInterval_representatives _ _ h₁ h₂,
    mem_cyclicInterval_representatives _ _ h₂ le_rfl]
  have := ZMod.val_lt x
  split_ifs <;> first | omega | ring

/-- Taking one of three intervals preserves a fixed fraction of any
global correlation. The third piece contains at most one point. -/
private lemma polynomial_detect (s : ℕ) (F : Polynomial ℝ) (hf : F.natDegree ≤ s + 1)
    (f : ZMod N → ℂ) (hunit : ∀ x, ‖f x‖ ≤ 1)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hc : 3 * η ≤ ‖finiteCorrelation univ f (fun x => ePhase (F.eval x.val))‖) :
    (η / 2) ^ (2 ^ (s + 2) + 1) / 4 ≤ gowersNorm (s + 2) f := by
  by_contra! h
  let u (x : ZMod N) := ePhase (F.eval x.val)
  have hs (a b : ℕ) (hab : a ≤ b) (hb : b ≤ N) (hw : 2 * (b - a) ≤ N ∨ b ≤ a + 1) :
      ‖finiteCorrelation univ (cutInput f a b) u‖ < η := by
    by_contra! ht
    have hcut := ht.trans (norm_cut f hab hb hw F hf)
    exact h.not_ge (gowersNorm_transfer_cyclicInterval s f hunit (a : ZMod N) (b - a) hη hη1 hcut)
  change 3 * η ≤ ‖finiteCorrelation univ f u‖ at hc
  rw [decompose f u] at hc
  have h₁ := hs 0 (N / 2) (Nat.zero_le _) (by omega) (Or.inl (by omega))
  have h₂ := hs (N / 2) (2 * (N / 2)) (by omega) (by omega) (Or.inl (by omega))
  have h₃ := hs (2 * (N / 2)) N (by omega) le_rfl (Or.inr (by omega))
  exact (hc.trans_lt ((norm_add_le _ _).trans_lt (add_lt_add
    ((norm_add_le _ _).trans_lt (add_lt_add h₁ h₂)) h₃))).not_ge (by linarith)

/-- The cyclic witness uses the same detector budget as the nilpotent
case. Coefficients need not be rational with denominator dividing N. -/
theorem exists_cyclic_poly (d : ℕ) (hd : 1 ≤ d) :
    ∃ c : ℕ, 2 ≤ c ∧ ∀ p : ℝ, 0 ≤ p → ∀ F : Polynomial ℝ, F.natDegree ≤ d →
      Direct.CyclicWitness d c p (fun n : ℤ => ePhase (F.eval n)) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  obtain ⟨c, hc, hbound⟩ := exists_cyclicDetectionBudget_bound s 1
  refine ⟨c, hc, ?_⟩
  intro p hp F hf N _ f hunit hcor
  refine (Real.exp_le_exp.mpr (neg_le_neg (hbound (p + 8) (by positivity)))).trans
    ((cyclic_transfer_exponential s 1 (p + 8)).trans ?_)
  have hlow : p + 8 + 8 ≤ cyclicCutoffBudget s 1 (p + 8) := by
    unfold cyclicCutoffBudget
    rw [pow_one]
    have h₁ : (1 : ℝ) ≤ ((2 ^ (s + 2) : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
    exact le_trans (le_add_of_nonneg_right (Nat.cast_nonneg (α:=ℝ) 1))
      ((le_mul_of_one_le_left (by positivity) h₁).trans (le_add_of_nonneg_left (by positivity)))
  apply polynomial_detect s F hf f hunit (Real.exp_pos _)
    (Real.exp_le_one_iff.mpr (by linarith only [hlow, hp]))
  simp only [Int.cast_natCast] at hcor
  have he := (Real.exp_le_exp.mpr (show -cyclicCutoffBudget s 1 (p + 8) ≤ -(p + 8) - 8 by
    linarith only [hlow])).trans (exp_sub_eight_le_eighth_exp (-(p + 8)))
  linarith only [he, hcor, Real.exp_pos (-(p + 8))]

end Chowla.MarkedGraph
