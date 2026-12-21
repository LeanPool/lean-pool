/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Ascent.FitLimit
public import LeanPool.OrdinaryChowla.Bins.Geometry
public import LeanPool.OrdinaryChowla.Prefix.Candidate
public import LeanPool.OrdinaryChowla.Prefix.Scheduled
public import LeanPool.OrdinaryChowla.Sample.Rates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The concrete prefix in the paired prime construction

The family below uses exactly the initial seed, scheduled slots, products
of rounded stage lengths, and one common suffix prime band. It has no input
hypotheses about the number of labels or the size of the public record.
-/

@[expose] public section
noncomputable section

/-! ## Uniform numerical bounds for the prime-row comparison -/

section

open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy Chowla.Sample.Schedule Filter Real
namespace Scheduled

variable {Q P : ℕ} {B₀ ε : ℝ}

private def majorant (Q : ℕ) : ℝ := exp (5 * exp (u Q / 4))

private theorem majorant_sq (a : Large Q) : majorant Q ^ 2 ≤ (Q : ℝ) := by
  have hw : 10 ≤ exp (3 * u Q / 4) := by
    linarith only [a.hu, add_one_le_exp (3 * u Q / 4)]
  have he := mul_le_mul_of_nonneg_right hw (exp_pos (u Q / 4)).le
  rw [← exp_add, show 3 * u Q / 4 + u Q / 4 = u Q by ring, a.exp_u] at he
  have hq : (0 : ℝ) < Q := zero_lt_one.trans a.q1
  rw [← log_le_log_iff (by unfold majorant; positivity) hq, Real.log_pow,
    majorant, log_exp, Nat.cast_ofNat]
  linarith only [he]

private theorem u_le_majorant (a : Large Q) : u Q ≤ majorant Q := by
  unfold majorant
  linarith only [a.hu, add_one_le_exp (u Q / 4), add_one_le_exp (5 * exp (u Q / 4))]

private theorem majorant_le (a : Large Q) : majorant Q ≤ (Q : ℝ) :=
  (le_self_pow₀ (a.u1.trans (u_le_majorant a)) (show (2 : ℕ) ≠ 0 by decide)).trans
    (majorant_sq a)

theorem log_prime_scale (a : Large Q) (hp : 0 < P) (hX : (P : ℝ) ≤ X Q (n Q)) :
    log P ≤ exp (exp (u Q / 4)) := by
  have hn : (n Q : ℝ) ^ 7 ≤ u Q ^ 14 := by
    rw [show (14 : ℕ) = 2 * 7 by decide, pow_mul]
    exact pow_le_pow_left₀ (by positivity) a.nhi 7
  refine (Real.log_le_log (Nat.cast_pos.mpr hp) hX).trans ?_
  rw [log_X]
  apply exp_le_exp.mpr
  linarith only [a.late_E (show n Q ≤ n Q from le_rfl), hn,
    a.tiny_pow (show 14 ≤ 20 by decide), (by positivity : 0 ≤ (n Q : ℝ) ^ 7)]

private theorem product_bound (a : Large Q) (hb : 1 ≤ B₀) (hb' : B₀ ≤ Sample.cap₀ Q)
    (hp : 0 < P) (hX : (P : ℝ) ≤ X Q (n Q)) :
    (B Q B₀ (h Q)) ^ 2 * log P ≤ majorant Q := by
  have hB : B Q B₀ (h Q) ≤ exp (2 * exp (u Q / 4)) := by
    rw [← log_le_log_iff (B_pos Q (zero_lt_one.trans_le hb) _) (exp_pos _), log_exp]
    exact a.log_B hb hb' a.hm
  refine (mul_le_mul_of_nonneg_left (log_prime_scale a hp hX) (sq_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (B_pos _ (zero_lt_one.trans_le hb) _).le hB 2) (exp_pos _).le).trans_eq ?_
  rw [sq, ← exp_add, ← exp_add, majorant]
  exact congrArg exp (by ring)

/-- On the actual schedule the explicit prime-row cost conditions reduce
to upper and lower bounds for the single prime scale and the seed cap. -/
theorem costs (a : Large Q) (hb : 1 ≤ B₀) (hb' : B₀ ≤ Sample.cap₀ Q)
    (hP : cutoff Q ^ 6 ≤ P) (hX : (P : ℝ) ≤ X Q (n Q))
    (hε : 20000000 ≤ ε ^ 2 * u Q) :
    Combine.Costs P (cutoff Q) (B Q B₀ (h Q)) Q ε := by
  have hp : 0 < P := (Nat.zero_le _).trans_lt (top a.ranges hP)
  have hq : (2 : ℝ) ≤ Q := by exact_mod_cast a.q2
  have hB := a.B_one hb (h Q)
  have hqK : (Q : ℝ) ^ 2 ≤ cutoff Q := by exact_mod_cast cutoff_lower a.ranges
  refine ⟨cutoff_large a.ranges, hP, ?_, hq, hqK, hB, ?_, ?_⟩
  · have h₁ : exp (exp (u Q / 4)) ≤ majorant Q :=
      exp_le_exp.mpr (le_mul_of_one_le_left (exp_pos _).le (by norm_num))
    exact (log_prime_scale a hp hX).trans ((h₁.trans (majorant_le a)).trans
      ((le_self_pow₀ a.q1.le (by decide : (2 : ℕ) ≠ 0)).trans hqK))
  · have ht : 4 ≤ exp (3 * exp (u Q / 4)) := by
      linarith only [a.hu, add_one_le_exp (u Q / 4), add_one_le_exp (3 * exp (u Q / 4))]
    have he : B Q B₀ (h Q) ≤ exp (2 * exp (u Q / 4)) := by
      rw [← log_le_log_iff (zero_lt_one.trans_le hB) (exp_pos _), log_exp]
      exact a.log_B hb hb' a.hm
    refine (mul_le_mul ht he (zero_le_one.trans hB) (exp_pos _).le).trans
      (le_trans ?_ (majorant_le a))
    rw [← exp_add, majorant, show (3 : ℝ) * exp (u Q / 4) + 2 * exp (u Q / 4) =
      5 * exp (u Q / 4) by ring]
  · have h := hε.trans (mul_le_mul_of_nonneg_left (u_le_majorant a) (sq_nonneg _))
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left (product_bound a hb hb' hp hX) (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_right h (zero_le_one.trans (a.u1.trans (u_le_majorant a)))).trans
      ?_
    rw [mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_left (majorant_sq a) (sq_nonneg _)

theorem costs_eventually (hε : 0 < ε) :
    ∀ᶠ Q in atTop, ∀ (B₀ : ℝ) (P : ℕ), 1 ≤ B₀ → B₀ ≤ Sample.cap₀ Q →
      cutoff Q ^ 6 ≤ P → (P : ℝ) ≤ X Q (n Q) →
      Combine.Costs P (cutoff Q) (B Q B₀ (h Q)) Q ε := by
  filter_upwards [large, u_atTop.eventually_ge_atTop (20000000 / ε ^ 2)]
    with Q a hu B₀ P hb hb' hP hX
  exact costs a hb hb' hP hX ((div_le_iff₀ (pow_pos hε 2)).mp hu |>.trans_eq (mul_comm _ _))

end Scheduled

end Chowla.Prefix

end

/-! ## Fixing the fit after all scale choices

The prime-row records may still depend on the refined fit. The conclusion
chooses a single fit and all its records at the same time. Arbitrarily
small tolerances are allowed because the modulus is fixed first.
-/

section

open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy Filter
open Chowla.Entropy.StageBins (Label)

namespace Scale

variable {ι : Type} [Fintype ι] [DecidableEq ι] {s : ι → Slot} {Q P K : ℕ}
  (G : Scale s Q P K)
  {A : Finset ℕ} {U V ε δ B Γ e : ℝ} {u : Cut} {N : ℕ}
  (hw : Sample.SeedWeights A U V δ Q)

/-- Fitted messages with an explicit count and mean error. -/
def Messages (u : Cut) (B e : ℝ) (Y : Obs) : Prop :=
  ∃ (σ : Label s → Type) (_ : ∀ a, Fintype (σ a))
    (R : Combine.Records (G.family (ofWeights hw)) B σ),
    (∀ a, (K : ℝ) ^ 5 * Real.log (Fintype.card (σ a)) ≤ P) ∧ R.meanBefore u Y ≤ e

/-- Any eventual bound for the messages in the fit limit yields a candidate
with an actual ordinary prediction. -/
theorem candidate_of_eventual (hN : N ≤ K) (hε : 0 < ε) (hδ : δ ≤ ε)
    (hbudget : Real.exp (StageBins.budget s) - 1 ≤ ε ^ 2)
    (hc : Combine.Costs P K B Γ ε)
    (he : ∀ᶠ Y in (Ascent.fits u : Filter Obs), G.Messages hw u B e Y) :
    Combine.Candidate u ε N e := by
  let t := ε / ((3 * K).factorial : ℝ)
  have hm : (0 : ℝ) < (3 * K).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have ht : 0 < t := div_pos hε hm
  have hprec : ((3 * K).factorial : ℝ) * t ≤ ε := (mul_div_cancel₀ _ hm.ne').le
  have hfit := Ascent.eventually_fit u (K * P * 32) (pow_pos ht 2)
  obtain ⟨Y, hf, σ, hσ, R, hrecord, herr⟩ := (hfit.and he).exists
  have htime (a : Label s) : G.T a * P * 32 ≤ K * P * 32 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ((G.time_le a).trans (G.length a)))
  exact G.candidate hw R hN hδ hbudget hc hrecord hf htime ht.le hprec herr

end Scale

end Chowla.Prefix

end

open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy Chowla.Sample.Schedule Filter Real
open Chowla.Entropy.StageBins (Label chosen)
namespace Scheduled

variable {Q P N : ℕ} {A : Finset ℕ} {U V ε δ B₀ e : ℝ} {cut : Cut}

/-- All the scale hypotheses for the prefix follow from the slot bounds. -/
def scale (a : Large Q) (s : Bins.Supply Q) (hp : cutoff Q ^ 6 ≤ P) :
    Scale (slots s) Q P (cutoff Q) :=
  Block.scale (slots s) (step_range a) (s.block_separate _) s.ranges.hQ
    (s.block_lower _) (top s.ranges hp) (length s)
    (fun b c j => s.stage_d_le j.val (fun i => b (j, i)) (fun i => c (j, i)))

/-- The time and dictionary lengths are the initial lengths multiplied
by the same product of rounded stage factors. -/
theorem scale_lengths (a : Large Q) (s : Bins.Supply Q) (hp : cutoff Q ^ 6 ≤ P)
    (b : Label (slots s)) :
    (scale a s hp).T b = Q * Block.step (chosen (slots s) b) ∧
    (scale a s hp).H b = Q ^ 2 * Block.step (chosen (slots s) b) :=
  ⟨rfl, rfl⟩

theorem scale_weight (a : Large Q) (s : Bins.Supply Q) (hp : cutoff Q ^ 6 ≤ P)
    (hw : Sample.SeedWeights A U V δ Q) (b : Label (slots s)) (z : ℕ) :
    ((scale a s hp).family (ofWeights hw)).W b z =
      Divisors.W A U V z * Fixed.L (chosen (slots s) b) z :=
  rfl

theorem scale_bound (a : Large Q) (s : Bins.Supply Q) (hp : cutoff Q ^ 6 ≤ P)
    (hw : Sample.SeedWeights A U V δ Q) (b : Label (slots s)) (z : ℕ) :
    ((scale a s hp).family (ofWeights hw)).W b z ≤ B Q (V / Divisors.mass A) (h Q) :=
  ((scale a s hp).weight_bound hw b z).trans (cap a s b (zero_le_one.trans hw.capLo))

/-- Uniform numerical conditions on the initial scale. They do not
depend on the fitted prediction or the suffix choices. -/
structure Ready (N Q : ℕ) (ε : ℝ) : Prop where
  large : Large Q
  start : N ≤ Q
  budget : ∀ s : Bins.Supply Q, exp (StageBins.budget (slots s)) - 1 ≤ ε ^ 2
  comparison : ∀ (B₀ : ℝ) (P : ℕ), 1 ≤ B₀ → B₀ ≤ Sample.cap₀ Q →
    cutoff Q ^ 6 ≤ P → (P : ℝ) ≤ X Q (n Q) →
    Combine.Costs P (cutoff Q) (B Q B₀ (h Q)) Q ε

theorem ready_eventually (N : ℕ) (hε : 0 < ε) : ∀ᶠ Q in atTop, Ready N Q ε := by
  filter_upwards [large, eventually_ge_atTop N, budget_eventually hε, costs_eventually hε]
    with Q ha hN hb hc
  exact ⟨ha, hN, hb, hc⟩

theorem Ready.start_le (a : Ready N Q ε) : N ≤ cutoff Q :=
  a.start.trans ((by rw [sq]; exact Nat.le_mul_self Q : Q ≤ Q ^ 2).trans
    (cutoff_lower a.large.ranges))

theorem Ready.mass (a : Ready N Q ε) (cut : Cut)
    (s : Bins.Supply Q) (hp : cutoff Q ^ 6 ≤ P)
    (hw : Sample.SeedWeights A U V δ Q) (hδ : δ ≤ ε) :
    ((scale a.large s hp).family (ofWeights hw)).Mass ε :=
  (scale a.large s hp).mass_of_weights hw cut hδ (a.budget s)

/-- At each fixed suffix the remaining row estimate can be proved along
the simultaneous refinement filter. No particular accuracy is required
until extracting the final prediction. -/
theorem Ready.candidate (a : Ready N Q ε) (hε : 0 < ε)
    (s : Bins.Supply Q) (hp : cutoff Q ^ 6 ≤ P) (hX : (P : ℝ) ≤ X Q (n Q))
    (hw : Sample.SeedWeights A U V δ Q) (hδ : δ ≤ ε)
    (he : ∀ᶠ Y in (Ascent.fits cut : Filter Obs),
      (scale a.large s hp).Messages hw cut (B Q (V / Divisors.mass A) (h Q)) e Y) :
    Combine.Candidate cut ε N e :=
  (scale a.large s hp).candidate_of_eventual hw a.start_le hε hδ (a.budget s)
    (a.comparison _ _ hw.capLo hw.capHi hp hX) he

end Scheduled

end Chowla.Prefix
