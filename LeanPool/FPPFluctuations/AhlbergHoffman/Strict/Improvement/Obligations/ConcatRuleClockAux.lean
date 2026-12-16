/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.World

/-!
# Deterministic helpers for `concatRule_clock`

Source: Part V, Section 3.3. Three abstract facts, independent of the road:

* `exists_label_Ico`: if the labels `S k` increase by at least one at every step, every real `u`
lies in exactly the
  half-open interval `[S k, S (k + 1))` of some patch `k`;
* `strictMono_of_piecewise`: a function that is affine of positive slope `1 / (m L_k)` with value `k
/ m` at `S k` on
  every patch `[S k, S (k + 1)]` is strictly increasing;
* `clock_cut_eq`: for a continuous strictly increasing bijection `c`, the first-hit coordinate of
level `t` and the
  right end of the sublevel set both equal the unique `u` with `c u = t`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.ConcatRuleClockAux

/-- A walk from `0` to a nonzero vertex has positive length. -/
theorem one_le_length {z : ℤ × ℤ} (hz : z ≠ 0) (w : grid.Walk 0 z) : 1 ≤ w.length := by
  by_contra h
  have h0 : w.length = 0 := by omega
  exact hz (SimpleGraph.Walk.eq_of_length_eq_zero h0).symm

/-- The labels grow at least linearly forward. -/
theorem le_S_natCast (S : ℤ → ℤ) (hS : ∀ k : ℤ, S k + 1 ≤ S (k + 1)) (n : ℕ) :
    S 0 + (n : ℤ) ≤ S (n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := hS (n : ℤ)
    push_cast
    omega

/-- The labels decrease at least linearly backward. -/
theorem S_neg_natCast_le (S : ℤ → ℤ) (hS : ∀ k : ℤ, S k + 1 ≤ S (k + 1)) (n : ℕ) :
    S (-(n : ℤ)) ≤ S 0 - (n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := hS (-((n : ℤ) + 1))
    have h2 : -((n : ℤ) + 1) + 1 = -(n : ℤ) := by ring
    rw [h2] at this
    push_cast
    omega

/-- Every real lies in a half-open patch interval `[S k, S (k + 1))`. -/
theorem exists_label_Ico (S : ℤ → ℤ) (hS : ∀ k : ℤ, S k + 1 ≤ S (k + 1)) (u : ℝ) :
    ∃ k : ℤ, (S k : ℝ) ≤ u ∧ u < (S (k + 1) : ℝ) := by
  classical
  have hmono : Monotone S := monotone_int_of_le_succ fun k => by linarith [hS k]
  obtain ⟨N, hN⟩ := exists_nat_gt (u - (S 0 : ℝ))
  obtain ⟨M, hM⟩ := exists_nat_gt ((S 0 : ℝ) - u)
  have hbdd : ∃ b : ℤ, ∀ k : ℤ, (S k : ℝ) ≤ u → k ≤ b := by
    refine ⟨(N : ℤ), fun k hk => ?_⟩
    by_contra hlt
    push Not at hlt
    have h1 : S (N : ℤ) ≤ S k := hmono hlt.le
    have h2 := le_S_natCast S hS N
    have h3 : ((S 0 : ℤ) : ℝ) + (N : ℝ) ≤ (S k : ℝ) := by exact_mod_cast h2.trans h1
    linarith
  have hne : ∃ k : ℤ, (S k : ℝ) ≤ u := by
    refine ⟨-(M : ℤ), ?_⟩
    have h2 := S_neg_natCast_le S hS M
    have h3 : (S (-(M : ℤ)) : ℝ) ≤ (S 0 : ℝ) - (M : ℝ) := by exact_mod_cast h2
    linarith
  obtain ⟨k, hk, hgreatest⟩ := Int.exists_greatest_of_bdd hbdd hne
  refine ⟨k, hk, ?_⟩
  by_contra hnot
  push Not at hnot
  have := hgreatest (k + 1) hnot
  omega

/-- On a patch `[S k, S (k+1))` the clock lies in `[k/m, (k+1)/m)`. -/
theorem clock_mem_Ico {m : ℕ} (hm : 1 ≤ m) {S : ℤ → ℤ} {L : ℤ → ℕ}
    (hL : ∀ k, 1 ≤ L k) (hSL : ∀ k, S (k + 1) = S k + (L k : ℤ)) {c : ℝ → ℝ}
    (hc : ∀ (k : ℤ) (u : ℝ), (S k : ℝ) ≤ u → u ≤ (S (k + 1) : ℝ) →
      c u = ((k : ℝ) + (u - S k) / (L k : ℝ)) / m)
    {k : ℤ} {u : ℝ} (h1 : (S k : ℝ) ≤ u) (h2 : u < (S (k + 1) : ℝ)) :
    (k : ℝ) / m ≤ c u ∧ c u < ((k : ℝ) + 1) / m := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hLpos : (0 : ℝ) < (L k : ℝ) := by exact_mod_cast hL k
  have hS1 : (S (k + 1) : ℝ) = (S k : ℝ) + (L k : ℝ) := by exact_mod_cast hSL k
  rw [hc k u h1 h2.le]
  have hfrac0 : 0 ≤ (u - S k) / (L k : ℝ) := div_nonneg (by linarith) hLpos.le
  have hfrac1 : (u - S k) / (L k : ℝ) < 1 := by
    rw [div_lt_one hLpos]; linarith
  constructor
  · exact div_le_div_of_nonneg_right (by linarith) hmpos.le
  · exact div_lt_div_of_pos_right (by linarith) hmpos

/-- A function that is affine of positive slope on each patch and normalized to `k / m` at `S k` is
strictly
increasing. -/
theorem strictMono_of_piecewise {m : ℕ} (hm : 1 ≤ m) {S : ℤ → ℤ} {L : ℤ → ℕ}
    (hL : ∀ k, 1 ≤ L k) (hSL : ∀ k, S (k + 1) = S k + (L k : ℤ)) {c : ℝ → ℝ}
    (hc : ∀ (k : ℤ) (u : ℝ), (S k : ℝ) ≤ u → u ≤ (S (k + 1) : ℝ) →
      c u = ((k : ℝ) + (u - S k) / (L k : ℝ)) / m) :
    StrictMono c := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hS : ∀ k : ℤ, S k + 1 ≤ S (k + 1) := fun k => by
    have := hL k
    rw [hSL k]; omega
  have hmono : Monotone S := monotone_int_of_le_succ fun k => by linarith [hS k]
  intro a b hab
  obtain ⟨i, hi1, hi2⟩ := exists_label_Ico S hS a
  obtain ⟨j, hj1, hj2⟩ := exists_label_Ico S hS b
  rcases lt_trichotomy i j with hij | hij | hij
  · have ha := (clock_mem_Ico hm hL hSL hc hi1 hi2).2
    have hb := (clock_mem_Ico hm hL hSL hc hj1 hj2).1
    have hij' : ((i : ℝ) + 1) ≤ (j : ℝ) := by exact_mod_cast hij
    calc c a < ((i : ℝ) + 1) / m := ha
      _ ≤ (j : ℝ) / m := div_le_div_of_nonneg_right hij' hmpos.le
      _ ≤ c b := hb
  · subst hij
    have hLpos : (0 : ℝ) < (L i : ℝ) := by exact_mod_cast hL i
    rw [hc i a hi1 hi2.le, hc i b hj1 hj2.le]
    refine div_lt_div_of_pos_right ?_ hmpos
    have : (a - S i) / (L i : ℝ) < (b - S i) / (L i : ℝ) :=
      div_lt_div_of_pos_right (by linarith) hLpos
    linarith
  · exfalso
    have h1 : S (j + 1) ≤ S i := hmono (by omega)
    have h2 : (S (j + 1) : ℝ) ≤ (S i : ℝ) := by exact_mod_cast h1
    linarith

/-- For a continuous strictly increasing bijection of `ℝ`, the first-hit coordinate of level `t` and
the right end of
the sublevel set both equal the unique coordinate where the clock takes the value `t`. -/
theorem clock_cut_eq {c : ℝ → ℝ} (hcont : Continuous c) (hsm : StrictMono c)
    (hbot : Tendsto c atBot atBot) (htop : Tendsto c atTop atTop) (t : ℝ) :
    c (sInf {u : ℝ | t ≤ c u}) = t ∧ sSup {u : ℝ | c u ≤ t} = sInf {u : ℝ | t ≤ c u} := by
  obtain ⟨u₀, hu₀⟩ := hcont.surjective htop hbot t
  have h1 : {u : ℝ | t ≤ c u} = Ici u₀ := by
    ext u
    simp only [mem_ofPred_eq, mem_Ici]
    rw [← hu₀]
    exact hsm.le_iff_le
  have h2 : {u : ℝ | c u ≤ t} = Iic u₀ := by
    ext u
    simp only [mem_ofPred_eq, mem_Iic]
    rw [← hu₀]
    exact hsm.le_iff_le
  rw [h1, h2, csInf_Ici, csSup_Iic]
  exact ⟨hu₀, rfl⟩

end AhlbergHoffman.Strict.Improvement.ConcatRuleClockAux
