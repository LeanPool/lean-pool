/-
Copyright (c) 2027 Junchi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junchi Wang
-/

module

public import LeanPool.SignalProcessingLib.Systems.Examples
public import LeanPool.SignalProcessingLib.Systems.Superposition

/-!
# Accumulation from the infinite past

A running sum is specified only when every left tail converges. This prevents an
undefined infinite sum being interpreted as zero. Steps have convergent left tails
despite having infinite total energy.
-/

@[expose] public section

namespace SignalProcessingLib

variable {K : Type*} [NormedAddCommGroup K] {x y z w : DTSignal K}

/-- The convergent sum up to and including every sample. -/
def RunningSum (x y : DTSignal K) : Prop :=
  ∀ n, HasSum (fun k : ℤ => if k ≤ n then x k else 0) (y n)

theorem RunningSum.unique (h : RunningSum x y) (g : RunningSum x z) : y = z :=
  funext fun n => (h n).unique (g n)

/-- The present input is recovered from two successive outputs. -/
theorem RunningSum.difference (h : RunningSum x y) : firstDifference y = x := by
  funext n
  have hd := (h n).sub (h (n - 1))
  have he : (fun k : ℤ => (if k ≤ n then x k else 0) - (if k ≤ n - 1 then x k else 0)) =
      fun k => if k = n then x n else 0 := by
    funext k
    rcases lt_trichotomy k n with hk | hk | hk
    · simp [hk.le, show k ≤ n - 1 by omega, hk.ne]
    · subst k
      simp
    · simp [not_le.mpr hk, show ¬ k ≤ n - 1 by omega, hk.ne']
  rw [he] at hd
  exact hd.unique (hasSum_ite_eq n (x n))

theorem RunningSum.causal (h : RunningSum x y) (g : RunningSum z w) {n : ℤ}
    (he : ∀ k ≤ n, x k = z k) : y n = w n := by
  have hs : (fun k : ℤ => if k ≤ n then x k else 0) = fun k => if k ≤ n then z k else 0 := by
    funext k
    by_cases hk : k ≤ n
    · simp [hk, he k hk]
    · simp [hk]
  exact (h n).unique (hs.symm ▸ g n)

theorem RunningSum.add (h : RunningSum x y) (g : RunningSum z w) :
    RunningSum (x + z) (y + w) := by
  intro n
  have he : (fun k : ℤ => if k ≤ n then (x + z) k else 0) =
      fun k => (if k ≤ n then x k else 0) + (if k ≤ n then z k else 0) := by
    funext k
    by_cases hk : k ≤ n <;> simp [hk]
  rw [he]
  exact (h n).add (g n)

theorem RunningSum.shifted (h : RunningSum x y) (d : ℤ) :
    RunningSum (shift d x) (shift d y) := by
  intro n
  have he := ((Equiv.subRight d).hasSum_iff).mpr (h (n - d))
  simpa only [Function.comp_def, Equiv.subRight_apply, sub_le_sub_iff_right, shift] using he

theorem runningSum_impulse : RunningSum (dtImpulse : DTSignal ℝ) dtStep := by
  intro n
  have he : (fun k : ℤ => if k ≤ n then (dtImpulse k : ℝ) else 0) =
      fun k => if k = 0 then dtStep n else 0 := by
    funext k
    by_cases hk : k = 0 <;> simp [dtImpulse, dtStep, hk]
  rw [he]
  exact hasSum_ite_eq 0 (dtStep n)

/-- Inclusive ramp, with value one at index zero. -/
noncomputable def dtRamp : DTSignal ℝ := fun n => if 0 ≤ n then n + 1 else 0

theorem runningSum_step : RunningSum (dtStep : DTSignal ℝ) dtRamp := by
  intro n
  let s := Finset.Icc (0 : ℤ) n
  let f := fun k : ℤ => if k ≤ n then (dtStep k : ℝ) else 0
  have hz : ∀ k ∉ s, f k = 0 := by
    intro k hk
    simp only [s, Finset.mem_Icc] at hk
    simp only [f, dtStep]
    split_ifs <;> first | rfl | omega
  have he : (∑ k ∈ s, f k) = dtRamp n := by
    calc
      _ = ∑ _k ∈ s, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro k hk
        have hh := Finset.mem_Icc.mp hk
        simp [f, dtStep, hh.1, hh.2]
      _ = _ := by
        by_cases hn : 0 ≤ n
        · have hcast : ((n + 1).toNat : ℝ) = n + 1 := by
            exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ n + 1 by omega)
          simp [s, Int.card_Icc, dtRamp, hn, hcast]
        · rw [show s = ∅ from Finset.Icc_eq_empty hn]
          simp [dtRamp, hn]
  rw [← he]
  exact hasSum_sum_of_ne_finset_zero hz

theorem dtRamp_unbounded : ¬ AmplitudeBounded dtRamp := by
  rintro ⟨B, hB, h⟩
  obtain ⟨m, hm⟩ := exists_nat_gt B
  have hh := h m
  simp only [dtRamp, Int.natCast_nonneg, ↓reduceIte, Real.norm_eq_abs, Int.cast_natCast] at hh
  have ha := (le_abs_self _).trans hh
  linarith

/-- No total system agreeing with the running sum wherever defined is BIBO stable. -/
theorem runningSum_not_biboStable {S : System ℤ ℝ}
    (h : ∀ u v, RunningSum u v → S u = v) : ¬ BIBOStable S := by
  intro hs
  apply dtRamp_unbounded
  rw [← h _ _ runningSum_step]
  refine hs _ ⟨1, zero_le_one, fun n => ?_⟩
  by_cases hn : 0 ≤ n <;> simp [dtStep, hn]

end SignalProcessingLib
