/-
Copyright (c) 2026 The Formal Conjectures Authors and David H. Silver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Conjectures Authors, David H. Silver
-/

/- Original Formal Conjectures material: copyright (c) 2025–2026 The Formal Conjectures Authors. -/

module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import LeanPool.LonelyRunnerTen.LonelyRunner.Defs
public import LeanPool.LonelyRunnerTen.LRC89.LRC9

/-!
# Bridge from `LonelyRunner.HypH` to `LonelyRunnerConjecture.deltaGap`

Connects the finite-set positive-integer formulation `LonelyRunner.LRC` / `LonelyRunner.HypH` to
the signed-velocity `AddCircle (1 : ℝ)` formulation `LonelyRunnerConjecture.deltaTuple` and
`LonelyRunnerConjecture.deltaGap` from `google-deepmind/formal-conjectures`
(`FormalConjectures/Wikipedia/LonelyRunnerConjecture.lean`).
-/

@[expose] public section

namespace LonelyRunnerConjecture

/--
For an $n$-tuple of distinct integer velocities $v_1,\dots,v_n$,
`deltaTuple v` is the maximal value of $\min_i \|t v_i\|_{\mathbb{R}/\mathbb{Z}}$ over time.
-/
noncomputable def deltaTuple {n : ℕ} (v : Fin n → ℤ) : ℝ :=
  sSup { δ : ℝ | ∃ t : AddCircle (1 : ℝ), ∀ i : Fin n, δ ≤ dist (v i • t : AddCircle (1 : ℝ)) 0 }

/--
The $n$th *gap of loneliness* $\delta_n$: the infimum of `deltaTuple`
over all $n$-tuples of distinct nonzero integer velocities.
-/
noncomputable def deltaGap (n : ℕ) : ℝ :=
  sInf { d : ℝ | ∃ v : Fin n ↪ ℤ, (∀ i : Fin n, v i ≠ 0) ∧ d = deltaTuple v }

private lemma dist_zsmul_coe_eq_dist1_natAbs (z : ℤ) (t : ℝ) :
    dist (z • (t : AddCircle (1 : ℝ))) 0 = LonelyRunner.dist1 (t * ((z.natAbs : ℕ) : ℝ)) := by
  have hz : z • (t : AddCircle (1 : ℝ)) = (((z : ℝ) * t : ℝ) : AddCircle (1 : ℝ)) := by
    rw [← AddCircle.coe_zsmul, zsmul_eq_mul]
  rw [hz, dist_zero_right]
  have hnorm : ‖(((z : ℝ) * t : ℝ) : UnitAddCircle)‖ = LonelyRunner.dist1 ((z : ℝ) * t) := by
    simpa [LonelyRunner.dist1] using (UnitAddCircle.norm_eq (x := (z : ℝ) * t))
  change ‖(((z : ℝ) * t : ℝ) : UnitAddCircle)‖ = _
  rw [hnorm]
  rcases Int.natAbs_eq z with h | h
  · have hcast : (z : ℝ) = ((z.natAbs : ℕ) : ℝ) := by
      rw [congrArg (Int.cast (R := ℝ)) h, Int.cast_natCast]
    rw [hcast, mul_comm]
  · have hcast : (z : ℝ) = -((z.natAbs : ℕ) : ℝ) := by
      rw [congrArg (Int.cast (R := ℝ)) h, Int.cast_neg, Int.cast_natCast]
    rw [hcast, neg_mul, LonelyRunner.dist1_neg, mul_comm]

private lemma bddAbove_deltaTuple_set {n : ℕ} (hn : 1 ≤ n) (v : Fin n → ℤ) :
    BddAbove { δ : ℝ | ∃ t : AddCircle (1 : ℝ), ∀ i : Fin n,
      δ ≤ dist (v i • t : AddCircle (1 : ℝ)) 0 } := by
  refine ⟨(1 : ℝ) / 2, ?_⟩
  rintro δ ⟨t, ht⟩
  let i0 : Fin n := ⟨0, hn⟩
  calc δ ≤ dist (v i0 • t : AddCircle (1 : ℝ)) 0 := ht i0
    _ = ‖(v i0 • t : AddCircle (1 : ℝ))‖ := dist_zero_right _
    _ ≤ |(1 : ℝ)| / 2 := AddCircle.norm_le_half_period (p := (1 : ℝ)) one_ne_zero
    _ = 1 / 2 := by norm_num

private lemma nonempty_deltaGap_set (n : ℕ) :
    { d : ℝ | ∃ v : Fin n ↪ ℤ, (∀ i : Fin n, v i ≠ 0) ∧ d = deltaTuple v }.Nonempty := by
  let v : Fin n ↪ ℤ :=
    { toFun := fun i => ((i : ℕ) : ℤ) + 1
      inj' := by
        intro i j hij
        dsimp at hij
        have hnat : (i : ℕ) = (j : ℕ) := by omega
        exact Fin.ext hnat }
  refine ⟨deltaTuple v, v, ?_, rfl⟩
  intro i
  change (((i : ℕ) : ℤ) + 1) ≠ 0
  omega

/-- General bridge: if `LonelyRunner.HypH (N + 1)` holds, then every `1 ≤ n ≤ N` satisfies
`deltaGap n ≥ 1 / (n + 1)`. -/
theorem deltaGap_ge_of_hypH {N : ℕ} (hH : LonelyRunner.HypH (N + 1))
    (n : ℕ) (hn : 1 ≤ n) (hle : n ≤ N) :
    deltaGap n ≥ 1 / ((n : ℝ) + 1) := by
  unfold deltaGap
  apply le_csInf (nonempty_deltaGap_set n)
  rintro d ⟨v, hv_ne, rfl⟩
  unfold deltaTuple
  apply le_csSup (bddAbove_deltaTuple_set hn v)
  let s : Finset ℕ := Finset.univ.image (fun i : Fin n => (v i).natAbs)
  have hs_le_n : s.card ≤ n := by
    calc s.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
      _ = n := by simp
  have hs_lt : s.card < N + 1 := by omega
  have hs_pos : ∀ a ∈ s, 0 < a := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨i, -, rfl⟩
    exact Int.natAbs_pos.mpr (hv_ne i)
  obtain ⟨t, ht⟩ := hH s.card hs_lt s rfl hs_pos
  refine ⟨(t : AddCircle (1 : ℝ)), fun i => ?_⟩
  rw [dist_zsmul_coe_eq_dist1_natAbs]
  have hmem : (v i).natAbs ∈ s := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((s.card : ℝ) + 1) := by
    have hcardR : (s.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hs_le_n
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  exact h1.trans (ht _ hmem)

/--
**Up to five runners (`1 ≤ n ≤ 4` nonzero speeds).**

The cases of one and two moving runners are elementary. Betke and Wills, and independently
Cusick, proved the case of three moving runners. Cusick and Pomerance first proved the case
of four moving runners in 1984, and Bienia et al. gave an elementary proof in 1998.
See https://doi.org/10.1016/0022-314X(84)90097-0 and https://doi.org/10.1006/jctb.1997.1770.
-/
theorem lonely_runner_conjecture.variants.up_to_five_runners (n : ℕ) (hn : 1 ≤ n) (hle : n ≤ 4) :
    deltaGap n ≥ 1 / ((n : ℝ) + 1) :=
  deltaGap_ge_of_hypH (N := 9) LonelyRunner.hypH_ten n hn (hle.trans (by decide))

/--
**Up to ten runners (`1 ≤ n ≤ 9` nonzero speeds).**
For every $1 \le n \le 9$, the $n$th gap of loneliness satisfies $\delta_n \ge \frac{1}{n + 1}$.
-/
theorem lonely_runner_conjecture.variants.up_to_ten_runners (n : ℕ) (hn : 1 ≤ n) (hle : n ≤ 9) :
    deltaGap n ≥ 1 / ((n : ℝ) + 1) :=
  deltaGap_ge_of_hypH (N := 9) LonelyRunner.hypH_ten n hn hle

end LonelyRunnerConjecture
