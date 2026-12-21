/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.LocalLift.Leaf
public import LeanPool.OrdinaryChowla.Progressions.Polynomial.PolynomialDensityBudget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Quantitative closure of the kernel induction

The number of choices and the bound for a child's geometry come from
the current node. The inverse precision of the child is then chosen
uniformly at the common enlarged bound. A finite composition of the
resulting bounds is absorbed in a single exponent depending only on
the initial degree and kernel dimension.
-/

@[expose] public section
noncomputable section
open OAI.Erdos3
open scoped TensorProduct
namespace Chowla.LocalLift

/-- Class of the next problems. The source model and its dimension
can change, as can the geometric data on the projected problem. -/
inductive Ranked (s k P H : ℕ) (p : ℝ) : Problem.{0} → Prop where
  | native {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d e : ℕ} {D : RationalFilteredNilmanifold L s d}
      {B : RationalFilteredNilmanifold M s e} {π : L →ₗ⁅ℚ⁆ M}
      (A : Data D B π k p) {Q : ℕ} (hQ : 1 ≤ Q) (hq : (Q : ℝ) ≤ Real.exp p)
      {g} (hg : g ∈ A.orbit.π.range) :
      Ranked s k P H p (A.orbit.problem (Transport.progression B.filtration.realification)
        g (P * H) Q)

/-- Size conditions relating the prime scale to the initial and current lengths. -/
structure Scales (P H₀ H : ℕ) (p : ℝ) : Prop where
  ge : 2 ≤ p
  prime : H₀ ^ 2 ≤ P
  length : H₀ ≤ H
  upper : Real.log P ≤ (H₀ : ℝ) ^ (1 / 5 : ℝ)
  lower : (H₀ : ℝ) ^ (1 / 20 : ℝ) ≤ Real.log P

/-- The budget of the current node uses `2*T` and the chosen list
size. No data from deeper levels are required. -/
def Reduces (s k C : ℕ) : Prop :=
  ∀ (P H₀ H : ℕ) (p T : ℝ), Scales P H₀ H p → 1 ≤ T → T ≤ Real.exp p →
    Real.exp ((p + C) ^ C) ≤ H₀ →
    ∀ D, Ranked s (k + 1) P H p D →
      D.Holds (Law.primes P) (P * H) (1 / T) (1 / T) ∨
      ∃ m : ℕ, 2 * T * (m + 1) ≤ Real.exp ((p + C) ^ C) ∧
        D.Step (Law.primes P) (P * H) (1 / (2 * T)) (1 / (2 * T)) m (Ranked s k P H ((p + C) ^ C))

variable {s k C C' P H₀ H : ℕ} {p T : ℝ} {D : Problem.{0}}

lemma Ranked.mono (h : Ranked s k P H p D) {q : ℝ} (hp : p ≤ q) :
    Ranked s k P H q D := by
  cases h with
  | native a hQ hq hg =>
    exact .native (a.mono le_rfl hp) hQ (hq.trans (Real.exp_le_exp.mpr hp)) hg

lemma Ranked.holds (h : Ranked s k P H p D) (hc : Comparison s k C)
    (sc : Scales P H₀ H p) (hT : 1 ≤ T) (ht : T ≤ Real.exp p)
    (hroom : Real.exp ((p + C) ^ C) ≤ H₀) :
    D.Holds (Law.primes P) (P * H) (1 / T) (1 / T) := by
  cases h with
  | native a hQ hq hg =>
    exact hc _ _ _ p sc.ge a P H₀ H _ T sc.prime sc.length hQ hT hq ht
      sc.upper sc.lower hroom _ hg

lemma step_account {m : ℕ} {q : ℝ} (ht : 0 < T)
    (hstep : D.Step (Law.primes P) (P * H) (1 / (2 * T)) (1 / (2 * T)) m (Ranked s k P H q))
    (hb : 2 * T * (m + 1) ≤ Real.exp q)
    (ih : ∀ E, Ranked s k P H q E →
      E.Holds (Law.primes P) (P * H) (1 / Real.exp q) (1 / Real.exp q)) :
    D.Holds (Law.primes P) (P * H) (1 / T) (1 / T) := by
  have he : (m + 1 : ℝ) * (1 / Real.exp q) ≤ 1 / (2 * T) := by
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul,
      mul_comm]
    exact hb
  have ha : 1 / (2 * T) + 1 / (2 * T) = 1 / T := by field_simp; ring
  refine (hstep.holds ih (by positivity)).mono ?_ ?_
  · rw [← ha]
    refine add_le_add (le_trans ?_ he) le_rfl
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (Nat.cast_nonneg m) : (1 : ℝ) ≤ m + 1) (by positivity : 0 ≤
        1 / Real.exp q)
  · rw [← ha]
    exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (by positivity : 0 ≤ 1 / Real.exp q)).trans he)

theorem Reduces.close (h : Reduces s k C) (hC : 2 ≤ C) (ih : Comparison s k C') :
    ∃ a, 2 ≤ a ∧ Comparison s (k + 1) a := by
  let B := (Polynomial.X + Polynomial.C C : Polynomial ℕ) ^ C
  obtain ⟨a, ha, hbudget⟩ := exists_natPolynomial_eval_budget
    (B + (B + Polynomial.C C') ^ C')
  refine ⟨a, ha, ?_⟩
  intro L M _ _ _ _ _ _ _ _ d e D' B' π p hp A P H₀ H Q T
    hP hH hQ hT hq ht hi lo hroom g hg
  let q := (p + C) ^ C
  have hp' : 0 ≤ p := by linarith
  have hq₀ : 0 ≤ q := by dsimp [q]; positivity
  have hq₂ : 2 ≤ q :=
    (hp.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))).trans
      (le_self_pow₀ (by linarith : 1 ≤ p + C) (by omega : C ≠ 0))
  have hb : q + (q + C') ^ C' ≤ (p + a) ^ a := by
    simpa [B, q, Polynomial.eval₂_pow] using hbudget p (by linarith)
  have hnow : Real.exp q ≤ H₀ :=
    (Real.exp_le_exp.mpr ((le_add_of_nonneg_right (by positivity)).trans hb)).trans hroom
  have hnext : Real.exp ((q + C') ^ C') ≤ H₀ :=
    (Real.exp_le_exp.mpr ((le_add_of_nonneg_left hq₀).trans hb)).trans hroom
  rcases h P H₀ H p T ⟨hp, hP, hH, hi, lo⟩ hT ht hnow _ (.native A hQ hq hg) with done|step
  · exact done
  obtain ⟨m, hcount, hstep⟩ := step
  exact step_account (zero_lt_one.trans_le hT) hstep hcount
    (fun _ hE => hE.holds ih ⟨hq₂, hP, hH, hi, lo⟩
      (Real.one_le_exp_iff.mpr hq₀) le_rfl hnext)

theorem kernel_induction (s : ℕ) (step : ∀ k, ∃ C, 2 ≤ C ∧ Reduces s k C) (k : ℕ) :
    ∃ C, 2 ≤ C ∧ Comparison s k C := by
  induction k with
  | zero => exact Comparison.zero s
  | succ k ih =>
    obtain ⟨a, ha, hstep⟩ := step k
    obtain ⟨b, _, hb⟩ := ih
    exact hstep.close ha hb

end Chowla.LocalLift
