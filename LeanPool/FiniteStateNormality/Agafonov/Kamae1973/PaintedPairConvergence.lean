/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.FiniteEmpiricalIntervals
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.FiniteLawCalculus
public import Mathlib.Tactic.Linarith

/-!
# Pair convergence at painted endpoints

Each painted endpoint law is the convex combination of the preceding prefix
law and the law on the newly painted stage.  The old prefix contributes at
most twice its relative size, while the stage contribution tends to zero by
the finite painting estimate.  This is the endpoint-convergence step in Kamae
(1973), Theorem 3, p. 139, finite painting lemma 19.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open Filter Topology
open scoped BigOperators

/-- A finite sum over words of length zero consists of its unique summand.
This is the zero-length boundary case implicit in Kamae (1973), Theorem 3,
finite painting lemma 19. -/
private theorem emptyWord_sum {C : Type*} [Fintype C]
    (f : (Fin 0 → C) → ℝ) (w : Fin 0 → C) :
    ∑ v : Fin 0 → C, f v = f w := by
  classical
  have hword (v : Fin 0 → C) : v = w := by
    funext i
    exact Fin.elim0 i
  calc
    (∑ v : Fin 0 → C, f v) =
        ∑ _v : Fin 0 → C, f w := by
      apply Finset.sum_congr rfl
      intro v _
      rw [hword v]
    _ = f w := by simp

/-- Two normalized arrays on the unique word of length zero coincide.  This
supplies the zero-length case of Kamae (1973), Theorem 3, finite painting
lemma 19. -/
private theorem normalized_emptyWordLaw_eq {C : Type*} [Fintype C]
    (p q : (Fin 0 → C) → ℝ)
    (hp : ∑ w : Fin 0 → C, p w = 1)
    (hq : ∑ w : Fin 0 → C, q w = 1) :
    p = q := by
  funext w
  have hpw : p w = 1 := by
    rw [emptyWord_sum p w] at hp
    exact hp
  have hqw : q w = 1 := by
    rw [emptyWord_sum q w] at hq
    exact hq
  exact hpw.trans hqw.symm

/-- Splitting a positive endpoint at an earlier cutoff bounds its distance from
a target block law by twice the old-prefix ratio plus the new-stage distance.
This is the convex-combination estimate in Kamae (1973), Theorem 3, finite
painting lemma 19. -/
private theorem endpointLaw_lOne_le_stage {C : Type*}
    [Fintype C] [DecidableEq C]
    (x : ℕ → C) (ν : BlockFamily C)
    {M N r : ℕ} (hMN : M < N) :
    finiteLOne (empiricalLaw x N r) (ν.law r) ≤
      2 * ((M : ℝ) / (N : ℝ)) +
        finiteLOne
          (intervalEmpiricalLaw x M (N - M) r) (ν.law r) := by
  classical
  by_cases hMzero : M = 0
  · subst M
    have hlaw :
        empiricalLaw x N r =
          intervalEmpiricalLaw x 0 N r := by
      funext w
      simp [empiricalLaw, intervalEmpiricalLaw, intervalWordCount]
    rw [hlaw]
    simp
  · have hMpos : 0 < M := Nat.pos_of_ne_zero hMzero
    have hNpos : 0 < N :=
      lt_of_le_of_lt (Nat.zero_le M) hMN
    have hMNle : M ≤ N := Nat.le_of_lt hMN
    have hTpos : 0 < N - M := Nat.sub_pos_of_lt hMN
    have hNne : (N : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt hNpos)
    have hsum : M + (N - M) = N := Nat.add_sub_of_le hMNle
    let a : ℝ := (M : ℝ) / (N : ℝ)
    let b : ℝ := ((N - M : ℕ) : ℝ) / (N : ℝ)
    have ha : 0 ≤ a := by
      dsimp [a]
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hab : a + b = 1 := by
      dsimp [a, b]
      calc
        (M : ℝ) / (N : ℝ) +
              ((N - M : ℕ) : ℝ) / (N : ℝ) =
            ((M + (N - M) : ℕ) : ℝ) / (N : ℝ) := by
          rw [Nat.cast_add, add_div]
        _ = (N : ℝ) / (N : ℝ) := by
          rw [hsum]
        _ = 1 := div_self hNne
    have htotal : 0 < M + (N - M) := by
      rw [hsum]
      exact hNpos
    have hmix (w : Fin r → C) :
        empiricalLaw x N r w =
          a * empiricalLaw x M r w +
            b * intervalEmpiricalLaw x M (N - M) r w := by
      dsimp [a, b]
      have hraw :=
        empiricalLaw_add_interval x M (N - M) r w htotal
      rw [hsum, ← Nat.cast_add, hsum] at hraw
      exact hraw
    have hmixDistance :
        finiteLOne (empiricalLaw x N r)
            (intervalEmpiricalLaw x M (N - M) r) =
          a * finiteLOne (empiricalLaw x M r)
            (intervalEmpiricalLaw x M (N - M) r) := by
      unfold finiteLOne
      calc
        (∑ w : Fin r → C,
            |empiricalLaw x N r w -
              intervalEmpiricalLaw x M (N - M) r w|) =
            ∑ w : Fin r → C,
              |a * (empiricalLaw x M r w -
                intervalEmpiricalLaw x M (N - M) r w)| := by
          apply Finset.sum_congr rfl
          intro w _
          apply congrArg abs
          rw [hmix w]
          calc
            a * empiricalLaw x M r w +
                  b * intervalEmpiricalLaw x M (N - M) r w -
                intervalEmpiricalLaw x M (N - M) r w =
              a * empiricalLaw x M r w +
                  b * intervalEmpiricalLaw x M (N - M) r w -
                (a + b) *
                  intervalEmpiricalLaw x M (N - M) r w := by
              rw [hab, one_mul]
            _ = a * (empiricalLaw x M r w -
                intervalEmpiricalLaw x M (N - M) r w) := by
              ring
        _ = ∑ w : Fin r → C,
              a * |empiricalLaw x M r w -
                intervalEmpiricalLaw x M (N - M) r w| := by
          apply Finset.sum_congr rfl
          intro w _
          rw [abs_mul, abs_of_nonneg ha]
        _ = a * ∑ w : Fin r → C,
              |empiricalLaw x M r w -
                intervalEmpiricalLaw x M (N - M) r w| := by
          rw [Finset.mul_sum]
    have hprob :
        finiteLOne (empiricalLaw x M r)
            (intervalEmpiricalLaw x M (N - M) r) ≤ 2 := by
      exact finiteLOne_le_two_of_probability
        (empiricalLaw x M r)
        (intervalEmpiricalLaw x M (N - M) r)
        (fun w => empiricalLaw_nonneg x M r w)
        (fun w => intervalEmpiricalLaw_nonneg x M (N - M) r w)
        (empiricalLaw_sum_eq_one x hMpos r)
        (intervalEmpiricalLaw_sum_eq_one
          x M (T := N - M) hTpos r)
    have hscaled :
        finiteLOne (empiricalLaw x N r)
            (intervalEmpiricalLaw x M (N - M) r) ≤
          2 * a := by
      calc
        finiteLOne (empiricalLaw x N r)
            (intervalEmpiricalLaw x M (N - M) r) =
            a * finiteLOne (empiricalLaw x M r)
              (intervalEmpiricalLaw x M (N - M) r) := hmixDistance
        _ ≤ a * 2 := mul_le_mul_of_nonneg_left hprob ha
        _ = 2 * a := by ring
    calc
      finiteLOne (empiricalLaw x N r) (ν.law r) ≤
          finiteLOne (empiricalLaw x N r)
              (intervalEmpiricalLaw x M (N - M) r) +
            finiteLOne
              (intervalEmpiricalLaw x M (N - M) r) (ν.law r) :=
        finiteLOne_triangle
          (empiricalLaw x N r)
          (intervalEmpiricalLaw x M (N - M) r)
          (ν.law r)
      _ ≤ 2 * a +
          finiteLOne
            (intervalEmpiricalLaw x M (N - M) r) (ν.law r) :=
        add_le_add_left hscaled
          (finiteLOne
            (intervalEmpiricalLaw x M (N - M) r) (ν.law r))
      _ = 2 * ((M : ℝ) / (N : ℝ)) +
          finiteLOne
            (intervalEmpiricalLaw x M (N - M) r) (ν.law r) := by
        simp [a]

/-- If every sufficiently late painted stage is close to the target block law,
and the preceding prefix has vanishing relative size, then the endpoint laws
converge in finite `L¹` at every block length.  This is Kamae (1973), Theorem 3,
finite painting lemma 19. -/
theorem paintedStages_pairConverge {C : Type*}
    [Fintype C] [DecidableEq C]
    (x : ℕ → C) (ν : BlockFamily C)
    (N : ℕ → ℕ) (hN : StrictMono N)
    (β : ℕ → ℝ) (hβ : Tendsto β atTop (𝓝 0))
    (hratio : Tendsto
      (fun k => (N k : ℝ) / (N (k + 1) : ℝ)) atTop (𝓝 0))
    (hstage : ∀ k r, 1 ≤ r → r ≤ k + 1 →
      finiteLOne
        (intervalEmpiricalLaw x (N k) (N (k + 1) - N k) r)
        (ν.law r) ≤ 15 * β k) :
    ∀ r,
      Tendsto
        (fun k => finiteLOne (empiricalLaw x (N (k + 1)) r)
          (ν.law r))
        atTop (𝓝 0) := by
  intro r
  by_cases hrzero : r = 0
  · subst r
    have hendpointPos (k : ℕ) : 0 < N (k + 1) := by
      have hnext : N k < N (k + 1) :=
        hN (Nat.lt_succ_self k)
      exact lt_of_le_of_lt (Nat.zero_le (N k)) hnext
    have hlaw (k : ℕ) :
        empiricalLaw x (N (k + 1)) 0 = ν.law 0 := by
      exact normalized_emptyWordLaw_eq
        (empiricalLaw x (N (k + 1)) 0) (ν.law 0)
        (empiricalLaw_sum_eq_one x (hendpointPos k) 0)
        (ν.normalized 0)
    have hzero (k : ℕ) :
        finiteLOne (empiricalLaw x (N (k + 1)) 0)
          (ν.law 0) = 0 := by
      rw [hlaw k]
      exact finiteLOne_self (ν.law 0)
    have hconst :
        Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds
    simpa only [hzero] using hconst
  · have hrpos : 1 ≤ r := by omega
    have hratioScaled :
        Tendsto
          (fun k => (2 : ℝ) *
            ((N k : ℝ) / (N (k + 1) : ℝ)))
          atTop (𝓝 0) := by
      simpa using
        (Filter.Tendsto.const_mul (2 : ℝ) hratio)
    have hbetaScaled :
        Tendsto (fun k => (15 : ℝ) * β k)
          atTop (𝓝 0) := by
      simpa using
        (Filter.Tendsto.const_mul (15 : ℝ) hβ)
    have hmajorant :
        Tendsto
          (fun k =>
            2 * ((N k : ℝ) / (N (k + 1) : ℝ)) + 15 * β k)
          atTop (𝓝 0) := by
      simpa using hratioScaled.add hbetaScaled
    have hupper :
        ∀ᶠ k in atTop,
          finiteLOne (empiricalLaw x (N (k + 1)) r) (ν.law r) ≤
            2 * ((N k : ℝ) / (N (k + 1) : ℝ)) + 15 * β k := by
      refine eventually_atTop.2 ⟨r, ?_⟩
      intro k hk
      have hkr : r ≤ k + 1 := by omega
      have hnext : N k < N (k + 1) :=
        hN (Nat.lt_succ_self k)
      calc
        finiteLOne (empiricalLaw x (N (k + 1)) r) (ν.law r) ≤
            2 * ((N k : ℝ) / (N (k + 1) : ℝ)) +
              finiteLOne
                (intervalEmpiricalLaw x (N k)
                  (N (k + 1) - N k) r)
                (ν.law r) :=
          endpointLaw_lOne_le_stage
            (x := x) (ν := ν) (M := N k) (N := N (k + 1))
            (r := r) hnext
        _ ≤ 2 * ((N k : ℝ) / (N (k + 1) : ℝ)) +
            15 * β k :=
          add_le_add_right (hstage k r hrpos hkr)
            (2 * ((N k : ℝ) / (N (k + 1) : ℝ)))
    apply squeeze_zero'
    · exact Filter.Eventually.of_forall (fun k =>
        finiteLOne_nonneg
          (empiricalLaw x (N (k + 1)) r) (ν.law r))
    · exact hupper
    · exact hmajorant

/-- Finite `L¹` endpoint convergence implies convergence of every individual
word coordinate.  This is the coordinate form of Kamae (1973), Theorem 3,
finite painting lemma 19. -/
theorem paintedStages_pairCoordinateConverge {C : Type*}
    [Fintype C] [DecidableEq C]
    (x : ℕ → C) (ν : BlockFamily C)
    (N : ℕ → ℕ) (hN : StrictMono N)
    (β : ℕ → ℝ) (hβ : Tendsto β atTop (𝓝 0))
    (hratio : Tendsto
      (fun k => (N k : ℝ) / (N (k + 1) : ℝ)) atTop (𝓝 0))
    (hstage : ∀ k r, 1 ≤ r → r ≤ k + 1 →
      finiteLOne
        (intervalEmpiricalLaw x (N k) (N (k + 1) - N k) r)
        (ν.law r) ≤ 15 * β k) :
    ∀ r w,
      Tendsto (fun k => empiricalLaw x (N (k + 1)) r w)
        atTop (𝓝 (ν.law r w)) := by
  intro r w
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero
    (f := fun k =>
      dist (empiricalLaw x (N (k + 1)) r w) (ν.law r w))
    (g := fun k =>
      finiteLOne (empiricalLaw x (N (k + 1)) r) (ν.law r))
    (fun _ => dist_nonneg)
    (fun k => by
      simpa only [Real.dist_eq] using
        (abs_sub_le_finiteLOne
          (empiricalLaw x (N (k + 1)) r) (ν.law r) w))
    (paintedStages_pairConverge
      x ν N hN β hβ hratio hstage r)

end Agafonov.Kamae1973
