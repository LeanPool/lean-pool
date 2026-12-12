/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel-Antoniu Bence-Muk
-/
/-
Original upstream code and its MIT license

MIT License

Copyright (c) 2026 Daniel-Antoniu Bence-Muk

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

module

public import LeanPool.ErdosMatchingThree.Biased.Main

/-!
Corollaries.lean — Csóka's conjecture and the fractional Erdős Matching Conjecture for three sets,
    for all p ≤ 1/3 (unconditional,
  following directly from `emc_p_le_third`).

  * `ltf_p13`, `ltf_all_p`      w ≥ 0, W = ∑ w_i > 0, 0 < p ≤ 1/3  ⟹  μ_p({S : w(S) > W/3}) ≤ 1 -
    (1-p)²      (`ltf_p13`: p = 1/3, 5/9)
  * `csoka`                     π(p, t) = 1 - (1-p)²  for p ∈ (0, 1/3], t ∈ (1/3, 1/2]
  * `csoka_eq_iff`              equality for the stakes c  ↔  two of the stakes are ≥ t
  * `piP_eq_p`                  π(p, t) = p  for p ∈ (0, 1/2], t ∈ (1/2, 1]
  * `fractional_emc`            ν*(A) < 3  ⟹  μ_p(A) ≤ 1 - (1-p)²  for p ∈ (0,
    1/3]   (`fractional_emc_tau`: the same with τ*(A) < 3)
  * `fractional_emc_sharp`      the 2-star has ν* < 3 and measure 1 - (1-p)²
  * `ltf_prob`, `csoka_prob`, `csoka_countable`   for independent Bernoulli(p) variables on any
    probability space; countable sums

  Self-contained probability-space bridges and countable-sum reductions depending on Mathlib only.
-/

@[expose] public section

open Finset
open scoped ENNReal NNReal

namespace FullEMC

/-! ## Linear threshold families -/

/-- Three pairwise disjoint sets have total weight at most `∑ w_i`. -/
lemma sum_three_le {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) {X Y Z : Finset (Fin n)} (dXY :
    Disjoint X Y) (dXZ : Disjoint X Z)
    (dYZ : Disjoint Y Z) : ∑ i ∈ X, w i + ∑ i ∈ Y, w i + ∑ i ∈ Z, w i ≤ ∑ i, w i := by
  rw [← sum_union dXY, ← sum_union (disjoint_union_left.mpr ⟨dXZ, dYZ⟩)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hw i

/-- A family of sets of weight `> W/3` has no three pairwise disjoint members. -/
lemma noThreeDisjoint_of_weight {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) {A : Finset (Finset
    (Fin n))}
    (hA : ∀ S ∈ A, (∑ i, w i) / 3 < ∑ i ∈ S, w i) : NoThreeDisjoint A := by
  rintro ⟨X, hX, Y, hY, Z, hZ, -, -, -, dXY, dXZ, dYZ⟩
  linarith [sum_three_le hw dXY dXZ dYZ, hA X hX, hA Y hY, hA Z hZ]

/-- **(LTF) for all `p ∈ (0, 1/3]`.**  For all weights `w ≥ 0` with `W = ∑ w_i > 0`,
  `μ_p({S : w(S) > W/3}) ≤ 1 - (1-p)²`. -/
theorem ltf_all_p {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) (1 / 3)) (n : ℕ) (w : Fin n → ℝ) (hw : ∀ i,
    0 ≤ w i) (hW : 0 < ∑ i, w i) :
    muP p (univ.filter fun S : Finset (Fin n) => (∑ i, w i) / 3 < ∑ i ∈ S,
      w i) ≤ 1 - (1 - p) ^ 2 := by
  refine emc_p_le_third n _ ?_ (noThreeDisjoint_of_weight hw fun S hS => (mem_filter.mp hS).2) p hp
  rw [mem_filter, sum_empty]
  exact fun h => absurd h.2 (by linarith)

/-- **(LTF) at `p = 1/3`**: unconditional linear threshold family bound at `p = 1/3`. -/
theorem ltf_p13 (n : ℕ) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (hW : 0 < ∑ i, w i) :
    ∑ S ∈ univ.filter (fun S : Finset (Fin n) => (∑ i, w i) / 3 < ∑ i ∈ S, w i),
      (1 / 3 : ℝ) ^ #S * (2 / 3 : ℝ) ^ (Fintype.card (Fin n) - #S) ≤ 5 / 9 := by
  have h := ltf_all_p (p := 1 / 3) ⟨by norm_num, le_rfl⟩ n w hw hW
  rw [muP, show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num] at h
  rw [Fintype.card_fin]
  exact h.trans (by norm_num)

/-- A family `{S : t ≤ c(S)}` with `c ≥ 0` is an up-set. -/
lemma isUpperSet_le_sum {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) (t : ℝ) :
    IsUpperSet ((univ.filter fun S : Finset (Fin n) => t ≤ ∑ i ∈ S, c i : Finset (Finset (Fin n))) :
      Set (Finset (Fin n))) := by
  intro S S' hSS' hS
  simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hS ⊢
  exact hS.trans (Finset.sum_le_sum_of_subset_of_nonneg hSS' fun i _ _ => hc i)

/-! ## Csóka's function `π(p, t)` -/

lemma muP_erase_empty {m : ℕ} (p : ℝ) :
    muP p ((univ : Finset (Finset (Fin m))).erase ∅) = 1 - (1 - p) ^ m := by
  have h := Finset.add_sum_erase univ (fun S : Finset (Fin m) => p ^ #S * (1 - p) ^ (m - #S))
    (mem_univ ∅)
  have h1 : muP p (univ : Finset (Finset (Fin m))) = 1 := muP_univ p
  unfold muP at h1 ⊢
  rw [h1] at h
  simp only [card_empty, pow_zero, one_mul, Nat.sub_zero] at h
  linarith

/-- Two equal stakes: `P_p((ξ₁ + ξ₂)/2 ≥ t) = 1 - (1-p)²` for `0 < t ≤ 1/2`. -/
lemma muP_two_equal_stakes (p : ℝ) {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1 / 2) :
    muP p (univ.filter fun S : Finset (Fin 2) => t ≤ ∑ i ∈ S, (![1 / 2, 1 / 2] : Fin 2 → ℝ) i) =
      1 - (1 - p) ^ 2 := by
  have hc : ∀ i : Fin 2, (![1 / 2, 1 / 2] : Fin 2 → ℝ) i = 1 / 2 := by
    intro i
    fin_cases i <;> rfl
  have h : (univ.filter fun S : Finset (Fin 2) => t ≤ ∑ i ∈ S, (![1 / 2, 1 / 2] : Fin 2 → ℝ) i) =
      univ.erase ∅ := by
    ext S
    simp only [hc, mem_filter, mem_univ, true_and, mem_erase, and_true, sum_const, nsmul_eq_mul]
    constructor
    · rintro h rfl
      simp at h
      linarith
    · intro hS
      have : (1 : ℝ) ≤ #S := by exact_mod_cast Finset.card_pos.mpr (nonempty_iff_ne_empty.mpr hS)
      linarith
  rw [h, muP_erase_empty]

/-- Csóka's function `π(p, t) = sup { P_p(∑ c_i ξ_i ≥ t) : c ≥ 0, ∑ c_i = 1 }` (finite sums). -/
noncomputable def piP (p t : ℝ) : ℝ :=
  sSup {q | ∃ (n : ℕ) (c : Fin n → ℝ), (∀ i, 0 ≤ c i) ∧ ∑ i, c i = 1 ∧
    q = muP p (univ.filter fun S : Finset (Fin n) => t ≤ ∑ i ∈ S, c i)}

/-- The family of a bet: `∅` is not a member and there are no three pairwise disjoint members. -/
lemma bet_spec {t : ℝ} (ht : 1 / 3 < t) {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) (hsum : ∑ i,
    c i = 1) :
    ∅ ∉ (univ.filter fun S : Finset (Fin n) => t ≤ ∑ i ∈ S, c i) ∧
      NoThreeDisjoint (univ.filter fun S : Finset (Fin n) => t ≤ ∑ i ∈ S, c i) := by
  refine ⟨?_, noThreeDisjoint_of_weight hc fun S hS => ?_⟩
  · rw [mem_filter, sum_empty]
    exact fun h => absurd h.2 (by linarith)
  · rw [hsum]
    linarith [(mem_filter.mp hS).2]

/-- The upper bound in Csóka's problem: for `p ∈ (0, 1/3]`, `t > 1/3` and stakes `c ≥ 0` with sum
  `1`,
`P_p(∑ c_i ξ_i ≥ t) ≤ 1 - (1-p)²`. -/
theorem csoka_le {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) (1 / 3)) {t : ℝ} (ht : 1 / 3 < t) (n : ℕ) (c :
    Fin n → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hsum : ∑ i, c i = 1) : muP p (univ.filter fun S : Finset (Fin n) => t ≤ ∑ i ∈ S,
      c i) ≤ 1 - (1 - p) ^ 2 :=
  emc_p_le_third n _ (bet_spec ht hc hsum).1 (bet_spec ht hc hsum).2 p hp

/-- **Equality in Csóka's problem**: the stakes `c` attain `1 - (1-p)²` if and only if two of them
  are at least `t`. -/
theorem csoka_eq_iff {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) (1 / 3)) {t : ℝ} (ht : 1 / 3 < t) {n : ℕ} {c
    : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i)
    (hsum : ∑ i, c i = 1) : muP p (univ.filter fun S : Finset (Fin n) => t ≤ ∑ i ∈ S,
      c i) = 1 - (1 - p) ^ 2 ↔
      ∃ u v : Fin n, u ≠ v ∧ t ≤ c u ∧ t ≤ c v := by
  rw [emc_eq_iff (bet_spec ht hc hsum).1 (bet_spec ht hc hsum).2 hp]
  constructor
  · rintro ⟨u, v, huv, h⟩
    have key : ∀ x : Fin n, {x} ∈ starOn u v → t ≤ c x := by
      intro x hx
      rw [← h, mem_filter, sum_singleton] at hx
      exact hx.2
    exact ⟨u, v, huv, key u (by simp [mem_starOn]), key v (by simp [mem_starOn])⟩
  · rintro ⟨u, v, huv, hu, hv⟩
    refine ⟨u, v, huv, ?_⟩
    ext S
    rw [mem_filter, mem_starOn]
    constructor
    · rintro ⟨-, hS⟩
      by_contra hne
      rw [not_or] at hne
      have := sum_three_le hc (disjoint_singleton.mpr huv) (disjoint_singleton_left.mpr hne.1)
        (disjoint_singleton_left.mpr hne.2)
      rw [sum_singleton, sum_singleton, hsum] at this
      linarith
    · rintro (hS | hS)
      · exact ⟨mem_univ _, hu.trans (single_le_sum (f := c) (fun i _ => hc i) hS)⟩
      · exact ⟨mem_univ _, hv.trans (single_le_sum (f := c) (fun i _ => hc i) hS)⟩

/-- **Csóka's conjecture for all `p ∈ (0, 1/3]` and `t ∈ (1/3, 1/2]`**: `π(p, t) = 1 - (1-p)²`,
  and the supremum is attained by the two
equal stakes `c = (1/2, 1/2)`. -/
theorem csoka {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) (1 / 3)) {t : ℝ} (ht : t ∈ Set.Ioc (1 / 3 : ℝ) (1 /
    2)) :
    piP p t = 1 - (1 - p) ^ 2 ∧
      muP p (univ.filter fun S : Finset (Fin 2) => t ≤ ∑ i ∈ S, (![1 / 2,
        1 / 2] : Fin 2 → ℝ) i) = 1 - (1 - p) ^ 2 := by
  have h2 := muP_two_equal_stakes p (by linarith [ht.1] : 0 < t) ht.2
  refine ⟨IsGreatest.csSup_eq ⟨⟨2, ![1 / 2, 1 / 2], ?_, ?_, h2.symm⟩, ?_⟩, h2⟩
  · intro i
    fin_cases i <;> norm_num
  · rw [Fin.sum_univ_two]
    norm_num
  · rintro q ⟨n, c, hc, hsum, rfl⟩
    exact csoka_le hp ht.1 n c hc hsum

/-- For `t > 1/2` the family `{S : c(S) ≥ t}` contains no complementary pair,
  so it has measure at most `1/2`
at bias `1/2`, and by Bollobás–Thomason at most `p` at every bias `p ∈ (0, 1/2]`.  Unconditional. -/
theorem muP_gt_half_le {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) (1 / 2)) {t : ℝ} (ht : 1 / 2 < t) (n : ℕ)
    (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i) (hsum : ∑ i, c i = 1) :
    muP p (univ.filter fun S : Finset (Fin n) => t ≤ ∑ i ∈ S, c i) ≤ p := by
  set F := univ.filter fun S : Finset (Fin n) => t ≤ ∑ i ∈ S, c i with hF
  have hsub : F ⊆ dualFam F := by
    intro S hS
    simp only [hF, dualFam, mem_filter, mem_univ, true_and, not_le] at hS ⊢
    have := Finset.sum_add_sum_compl S c
    linarith
  have h1 : muP (1 / 2) F ≤ 1 / 2 := by
    have e1 := muP_mono (p := 1 / 2) (by norm_num) (by norm_num) hsub
    have e2 := muP_dualFam (1 / 2) F
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at e2
    linarith
  have hBT := bollobas_thomason hp.1 hp.2 (by norm_num) F (isUpperSet_le_sum hc t)
  refine hBT.trans ?_
  have hl : Real.log (1 / 2) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hk : 0 ≤ Real.log p / Real.log (1 / 2) :=
    div_nonneg_of_nonpos (Real.log_nonpos hp.1.le (by linarith [hp.2])) hl.le
  refine (Real.rpow_le_rpow (muP_nonneg (by norm_num) (by norm_num) _) h1 hk).trans (le_of_eq ?_)
  exact Real.rpow_logb (by norm_num) (by norm_num) hp.1

/-- `π(p, t) = p` for `p ∈ (0, 1/2]` and `t ∈ (1/2, 1]` (unconditional). -/
theorem piP_eq_p {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) (1 / 2)) {t : ℝ} (ht : t ∈ Set.Ioc (1 / 2 : ℝ)
    1) :
    piP p t = p := by
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨1, fun _ => 1, fun _ => zero_le_one, by simp, ?_⟩
    have h : (univ.filter fun S : Finset (Fin 1) => t ≤ ∑ i ∈ S, (fun _ => (1 : ℝ)) i) =
        univ.erase ∅ := by
      ext S
      simp only [mem_filter, mem_univ, true_and, mem_erase, and_true, sum_const, nsmul_eq_mul,
        mul_one]
      constructor
      · rintro h rfl
        simp at h
        linarith [ht.1]
      · intro hS
        have : (1 : ℝ) ≤ #S := by exact_mod_cast Finset.card_pos.mpr (nonempty_iff_ne_empty.mpr hS)
        linarith [ht.2]
    rw [h, muP_erase_empty]
    ring
  · rintro q ⟨n, c, hc, hsum, rfl⟩
    exact muP_gt_half_le hp ht.1 n c hc hsum

/-! ## The fractional Erdős Matching Conjecture for three sets -/

section Duality

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `y` is a fractional matching of `A`: `y ≥ 0` and every point has load at most `1`. -/
def IsFracMatching (A : Finset (Finset ι)) (y : Finset ι → ℝ) : Prop :=
  (∀ S ∈ A, 0 ≤ y S) ∧ ∀ i, ∑ S ∈ A with i ∈ S, y S ≤ 1

/-- `w` is a fractional cover of `A`: `w ≥ 0` and every member of `A` has weight at least `1`. -/
def IsFracCover (A : Finset (Finset ι)) (w : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∀ S ∈ A, 1 ≤ ∑ i ∈ S, w i

/-- The fractional matching number `ν*(A) ∈ [0, ∞]` (it is `∞` when `∅ ∈ A`). -/
noncomputable def nuStar (A : Finset (Finset ι)) : ℝ≥0∞ :=
  ⨆ (y : Finset ι → ℝ) (_ : IsFracMatching A y), ENNReal.ofReal (∑ S ∈ A, y S)

/-- The fractional covering number `τ*(A) ∈ [0, ∞]` (it is `∞` when there is no cover). -/
noncomputable def tauStar (A : Finset (Finset ι)) : ℝ≥0∞ :=
  ⨅ (w : ι → ℝ) (_ : IsFracCover A w), ENNReal.ofReal (∑ i, w i)

/-- **Weak duality**: a fractional matching never exceeds a fractional cover. -/
lemma weak_duality {A : Finset (Finset ι)} {y : Finset ι → ℝ} {w : ι → ℝ}
    (hy : IsFracMatching A y) (hw : IsFracCover A w) : ∑ S ∈ A, y S ≤ ∑ i, w i := by
  calc ∑ S ∈ A, y S ≤ ∑ S ∈ A, y S * ∑ i ∈ S, w i := by
        apply Finset.sum_le_sum
        intro S hS
        nlinarith [hy.1 S hS, hw.2 S hS]
    _ = ∑ i, w i * ∑ S ∈ A with i ∈ S, y S := by
        simp_rw [Finset.mul_sum, Finset.sum_filter]
        rw [Finset.sum_comm' (t' := univ) (s' := fun i => A.filter fun S => i ∈ S)
          (by intro S i; simp)]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro S _
        split_ifs <;> ring
    _ ≤ ∑ i, w i := by
        apply Finset.sum_le_sum
        intro i _
        nlinarith [hw.1 i, hy.2 i]

/-- `ν*(A) ≤ τ*(A)`. -/
lemma nuStar_le_tauStar (A : Finset (Finset ι)) : nuStar A ≤ tauStar A :=
  iSup₂_le fun _ hy => le_iInf₂ fun _ hw => ENNReal.ofReal_le_ofReal (weak_duality hy hw)

end Duality

variable {m : ℕ}

/-- A family with `ν*(A) < 3` does not contain `∅` and has no three pairwise disjoint members. -/
lemma noThreeDisjoint_of_nuStar {A : Finset (Finset (Fin m))} (h : nuStar A < 3) : ∅ ∉ A ∧
    NoThreeDisjoint A := by
  -- a fractional matching of total weight 3 is impossible
  have key : ∀ y : Finset (Fin m) → ℝ, IsFracMatching A y → ∑ S ∈ A, y S = 3 → False := by
    intro y hy h3
    have h1 : ENNReal.ofReal (∑ S ∈ A, y S) ≤ nuStar A := le_iSup₂_of_le y hy le_rfl
    rw [h3, ENNReal.ofReal_ofNat] at h1
    exact absurd h (not_lt.mpr h1)
  constructor
  · intro h0
    refine key (fun S => if S = ∅ then 3 else 0) ⟨fun S _ => by dsimp only; split_ifs <;> norm_num,
      fun i => ?_⟩ ?_
    · rw [sum_eq_zero]
      · exact zero_le_one
      · intro S hS
        rw [ite_eq_right]
        rintro rfl
        exact notMem_empty i (mem_filter.mp hS).2
    · rw [sum_ite_eq' A ∅ (fun _ => (3 : ℝ)), ite_eq_left h0]
  · rintro ⟨X, hX, Y, hY, Z, hZ, hXY, hXZ, hYZ, dXY, dXZ, dYZ⟩
    refine key (fun S => (if S = X then 1 else 0) + (if S = Y then 1 else 0) + (if S = Z then 1
      else 0))
      ⟨fun S _ => by dsimp only; split_ifs <;> norm_num, fun i => ?_⟩ ?_
    · rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq', sum_ite_eq']
      simp only [mem_filter, hX, hY, hZ, true_and]
      by_cases a : i ∈ X
      · simp [a, disjoint_left.mp dXY a, disjoint_left.mp dXZ a]
      · by_cases b : i ∈ Y
        · simp [a, b, disjoint_left.mp dYZ b]
        · by_cases c : i ∈ Z <;> simp [a, b, c]
    · rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq', sum_ite_eq', ite_eq_left hX,
      ite_eq_left hY, ite_eq_left hZ]
      norm_num

/-- **The fractional Erdős Matching Conjecture for three sets and all `p ∈ (0,
  1/3]`.**  Every family `A` of subsets of `[m]` with fractional
matching number `ν*(A) < 3` satisfies `μ_p(A) ≤ 1 - (1-p)²`. -/
theorem fractional_emc {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) (1 / 3)) (A : Finset (Finset (Fin m))) (hν
    : nuStar A < 3) :
    muP p A ≤ 1 - (1 - p) ^ 2 :=
  emc_p_le_third m A (noThreeDisjoint_of_nuStar hν).1 (noThreeDisjoint_of_nuStar hν).2 p hp

/-- The same with the fractional covering number: `τ*(A) < 3`. -/
theorem fractional_emc_tau {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) (1 / 3)) (A : Finset (Finset (Fin m)))
    (hτ : tauStar A < 3) :
    muP p A ≤ 1 - (1 - p) ^ 2 := fractional_emc hp A ((nuStar_le_tauStar A).trans_lt hτ)

/-- Sharpness: every 2-star has `ν* ≤ τ* ≤ 2 < 3` and measure exactly `1 - (1-p)²`. -/
theorem fractional_emc_sharp (p : ℝ) {u v : Fin m} (huv : u ≠ v) :
    nuStar (starOn u v) ≤ 2 ∧ tauStar (starOn u v) ≤ 2 ∧ muP p (starOn u v) = 1 - (1 - p) ^ 2 := by
  have h : tauStar (starOn u v) ≤ 2 := by
    have hw : IsFracCover (starOn u v) (fun i => (if i = u then (1 : ℝ) else 0) + if i = v then 1
      else 0) := by
      refine ⟨fun i => by dsimp only; split_ifs <;> norm_num, fun S hS => ?_⟩
      rw [sum_add_distrib, sum_ite_eq', sum_ite_eq']
      rcases mem_starOn.mp hS with h' | h'
      · rw [ite_eq_left h']
        split_ifs <;> norm_num
      · rw [ite_eq_left h']
        split_ifs <;> norm_num
    refine (iInf₂_le _ hw).trans ?_
    rw [sum_add_distrib, sum_ite_eq', sum_ite_eq', ite_eq_left (mem_univ u),
      ite_eq_left (mem_univ v)]
    norm_num
  exact ⟨(nuStar_le_tauStar _).trans h, h, muP_starOn p huv⟩

/-! ## Independent Bernoulli(`p`) variables on an arbitrary probability space -/

section ProbP

open MeasureTheory ProbabilityTheory Filter Topology

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

/-- The event that the variables `ξ_i` form the indicator of `S`. -/
def cell (ξ : Fin n → Ω → ℝ) (S : Finset (Fin n)) : Set Ω :=
  ⋂ i, ξ i ⁻¹' {if i ∈ S then (1 : ℝ) else 0}

lemma measurableSet_cell {ξ : Fin n → Ω → ℝ} (hm : ∀ i, Measurable (ξ i)) (S : Finset (Fin n)) :
    MeasurableSet (cell ξ S) :=
  MeasurableSet.iInter fun i => hm i (measurableSet_singleton _)

lemma measure_cell_p (μ : Measure Ω) {p : ℝ} {ξ : Fin n → Ω → ℝ}
    (hind : iIndepFun ξ μ) (h1 : ∀ i, μ.real {ω | ξ i ω = 1} = p)
    (h0 : ∀ i, μ.real {ω | ξ i ω = 0} = 1 - p) (S : Finset (Fin n)) :
    μ.real (cell ξ S) = p ^ #S * (1 - p) ^ (n - #S) := by
  have h2 : μ (cell ξ S) = ∏ i, μ (ξ i ⁻¹' {if i ∈ S then (1 : ℝ) else 0}) :=
    hind.meas_iInter fun i => ⟨{if i ∈ S then (1 : ℝ) else 0}, measurableSet_singleton _, rfl⟩
  have h3 : ∀ i, μ.real (ξ i ⁻¹' {if i ∈ S then (1 : ℝ) else 0}) = if i ∈ S then p else 1 - p := by
    intro i
    split_ifs
    · exact h1 i
    · exact h0 i
  rw [measureReal_def, h2, ENNReal.toReal_prod]
  simp only [← measureReal_def, h3]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  congr 2
  · simp
  · rw [show (univ.filter fun i => i ∉ S) = Sᶜ by ext; simp, card_compl, Fintype.card_fin]

omit [MeasurableSpace Ω] in
/-- On the cell of `S`, `∑ c_i ξ_i = c(S)`. -/
lemma sum_on_cell {ξ : Fin n → Ω → ℝ} (c : Fin n → ℝ) {S : Finset (Fin n)} {ω : Ω} (hω : ω ∈ cell ξ
    S) :
    ∑ i, c i * ξ i ω = ∑ i ∈ S, c i := by
  have : ∀ i, c i * ξ i ω = if i ∈ S then c i else 0 := by
    intro i
    have e := Set.mem_iInter.mp hω i
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at e
    rw [e]
    split_ifs <;> simp
  simp [this]

omit [MeasurableSpace Ω] in
lemma cell_disjoint (ξ : Fin n → Ω → ℝ) {S S' : Finset (Fin n)} (hne : S ≠ S') :
    Disjoint (cell ξ S) (cell ξ S') := by
  rw [Set.disjoint_left]
  intro ω hω hω'
  apply hne
  ext i
  have e1 := Set.mem_iInter.mp hω i
  have e2 := Set.mem_iInter.mp hω' i
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at e1 e2
  rw [e1] at e2
  by_cases h1 : i ∈ S <;> by_cases h2 : i ∈ S' <;> simp_all

lemma measure_biUnion_cell (μ : Measure Ω) [IsProbabilityMeasure μ] {p : ℝ} {ξ : Fin n → Ω → ℝ}
    (hm : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ μ) (h1 : ∀ i, μ.real {ω | ξ i ω = 1} = p)
    (h0 : ∀ i, μ.real {ω | ξ i ω = 0} = 1 - p) (G : Finset (Finset (Fin n))) :
    μ.real (⋃ S ∈ G, cell ξ S) = muP p G := by
  rw [measureReal_biUnion_finset (fun S _ S' _ h => cell_disjoint ξ h) (fun S _ =>
    measurableSet_cell hm S)]
  exact Finset.sum_congr rfl fun S _ => measure_cell_p μ hind h1 h0 S

/-- For independent Bernoulli(`p`) variables `ξ_i` and a decidable property `D` of a real number,
`P(D(∑ c_i ξ_i)) = μ_p({S : D(c(S))})`. -/
theorem measure_eq_muP (μ : Measure Ω) [IsProbabilityMeasure μ] {p : ℝ} {ξ : Fin n → Ω → ℝ}
    (hm : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ μ) (h1 : ∀ i, μ.real {ω | ξ i ω = 1} = p)
    (h0 : ∀ i, μ.real {ω | ξ i ω = 0} = 1 - p) (c : Fin n → ℝ) (D : ℝ → Prop) [DecidablePred D]
    (hD : MeasurableSet {x | D x}) :
    μ.real {ω | D (∑ i, c i * ξ i ω)} = muP p (univ.filter fun S : Finset (Fin n) => D (∑ i ∈ S,
      c i)) := by
  classical
  set F := univ.filter fun S : Finset (Fin n) => D (∑ i ∈ S, c i) with hF
  set E : Set Ω := {ω | D (∑ i, c i * ξ i ω)} with hE
  have hEm : MeasurableSet E :=
    (Finset.measurable_sum _ fun i _ => (hm i).const_mul (c i)) hD
  have e1 : muP p F ≤ μ.real E := by
    rw [← measure_biUnion_cell μ hm hind h1 h0 F]
    refine measureReal_mono (Set.iUnion₂_subset fun S hS ω hω => ?_)
    rw [hE, Set.mem_ofPred_eq, sum_on_cell c hω]
    exact (mem_filter.mp hS).2
  have e2 : muP p Fᶜ ≤ μ.real Eᶜ := by
    rw [← measure_biUnion_cell μ hm hind h1 h0 Fᶜ]
    refine measureReal_mono (Set.iUnion₂_subset fun S hS ω hω => ?_)
    rw [Set.mem_compl_iff, hE, Set.mem_ofPred_eq, sum_on_cell c hω]
    intro h
    exact mem_compl.mp hS (mem_filter.mpr ⟨mem_univ _, h⟩)
  have e3 := muP_add_compl p F
  have e4 : μ.real Eᶜ = 1 - μ.real E := probReal_compl_eq_one_sub hEm
  linarith

/-- **(LTF), probabilistic form.**  If `ξ₁, …, ξ_n` are independent Bernoulli(`p`) variables on any
  probability space, `0 < p ≤ 1/3`, `w ≥ 0`
and `W = ∑ w_i > 0`, then `P(∑ w_i ξ_i > W/3) ≤ 1 - (1-p)²`. -/
theorem ltf_prob (μ : Measure Ω) [IsProbabilityMeasure μ] {p : ℝ}
    (hp : p ∈ Set.Ioc (0 : ℝ) (1 / 3)) {ξ : Fin n → Ω → ℝ} (hm : ∀ i, Measurable (ξ i))
    (hind : iIndepFun ξ μ) (h1 : ∀ i, μ.real {ω | ξ i ω = 1} = p)
    (h0 : ∀ i, μ.real {ω | ξ i ω = 0} = 1 - p) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hW : 0 < ∑ i, w i) : μ.real {ω | (∑ i, w i) / 3 < ∑ i, w i * ξ i ω} ≤ 1 - (1 - p) ^ 2 := by
  classical
  rw [measure_eq_muP μ hm hind h1 h0 w (fun x => (∑ i, w i) / 3 < x) measurableSet_Ioi]
  convert ltf_all_p hp n w hw hW

/-- **Csóka's bound, probabilistic form**: `P(∑ c_i ξ_i ≥ t) ≤ 1 - (1-p)²` for `p ∈ (0, 1/3]`,
  `t > 1/3`, `c ≥ 0`, `∑ c_i = 1`. -/
theorem csoka_prob (μ : Measure Ω) [IsProbabilityMeasure μ] {p : ℝ}
    (hp : p ∈ Set.Ioc (0 : ℝ) (1 / 3)) {ξ : Fin n → Ω → ℝ} (hm : ∀ i, Measurable (ξ i))
    (hind : iIndepFun ξ μ) (h1 : ∀ i, μ.real {ω | ξ i ω = 1} = p)
    (h0 : ∀ i, μ.real {ω | ξ i ω = 0} = 1 - p) {t : ℝ} (ht : 1 / 3 < t) (c : Fin n → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hsum : ∑ i, c i = 1) :
    μ.real {ω | t ≤ ∑ i, c i * ξ i ω} ≤ 1 - (1 - p) ^ 2 := by
  classical
  rw [measure_eq_muP μ hm hind h1 h0 c (fun x => t ≤ x) measurableSet_Ici]
  convert csoka_le hp ht n c hc hsum

/-- **Csóka's bound for countable sums.**  Let `ξ₁, ξ₂, …` be independent Bernoulli(`p`) variables,
`p ∈ (0, 1/3]`, and `c_i ≥ 0` with `∑ c_i = 1`.  Then `P(∑_{i=1}^∞ c_i ξ_i ≥ t) ≤ 1 - (1-p)²` for
    every `t > 1/3`.  (One
truncation suffices: the tail `∑_{i ≥ n} c_i ξ_i` is at most `∑_{i ≥ n} c_i < t - 1/3`.) -/
theorem csoka_countable (μ : Measure Ω) [IsProbabilityMeasure μ] {p : ℝ}
    (hp : p ∈ Set.Ioc (0 : ℝ) (1 / 3)) {ξ : ℕ → Ω → ℝ} (hm : ∀ i, Measurable (ξ i)) (hind :
      iIndepFun ξ μ)
    (h1 : ∀ i, μ.real {ω | ξ i ω = 1} = p) (h0 : ∀ i, μ.real {ω | ξ i ω = 0} = 1 - p) {t : ℝ} (ht :
      1 / 3 < t)
    {c : ℕ → ℝ} (hc : ∀ i, 0 ≤ c i) (hsum : HasSum c 1) :
    μ.real {ω | t ≤ ∑' i, c i * ξ i ω} ≤ 1 - (1 - p) ^ 2 := by
  -- almost surely every `ξ_i` is 0 or 1
  have h01 : ∀ᵐ ω ∂μ, ∀ i, ξ i ω = 1 ∨ ξ i ω = 0 := by
    rw [ae_all_iff]
    intro i
    have hA : MeasurableSet {ω | ξ i ω = 1} := hm i (measurableSet_singleton 1)
    have hB : MeasurableSet {ω | ξ i ω = 0} := hm i (measurableSet_singleton 0)
    have hd : Disjoint {ω | ξ i ω = 1} {ω | ξ i ω = 0} := by
      rw [Set.disjoint_left]
      intro ω h2 h3
      rw [Set.mem_ofPred_eq] at h2 h3
      rw [h2] at h3
      exact one_ne_zero h3
    have h2 : μ.real ({ω | ξ i ω = 1} ∪ {ω | ξ i ω = 0}) = 1 := by
      rw [measureReal_union hd hB, h1, h0]
      ring
    have h3 : μ.real ({ω | ξ i ω = 1} ∪ {ω | ξ i ω = 0})ᶜ = 0 := by
      rw [probReal_compl_eq_one_sub (hA.union hB), h2, sub_self]
    exact (measureReal_eq_zero_iff).mp h3
  -- choose the truncation
  obtain ⟨n, hn⟩ : ∃ n, 1 - ∑ i ∈ range n, c i < t - 1 / 3 ∧ 0 < ∑ i ∈ range n, c i := by
    have h2 := hsum.tendsto_sum_nat
    have h3 : ∀ᶠ n in atTop, max (1 - (t - 1 / 3)) 0 < ∑ i ∈ range n, c i :=
      h2.eventually (lt_mem_nhds (max_lt (by linarith) one_pos))
    obtain ⟨n, hn⟩ := h3.exists
    have h4 := (max_lt_iff.mp hn)
    exact ⟨n, by linarith [h4.1], h4.2⟩
  have hWn : ∑ i : Fin n, c i = ∑ i ∈ range n, c i := Fin.sum_univ_eq_sum_range c n
  have h := ltf_prob μ hp (ξ := fun i : Fin n => ξ i) (fun i => hm i) (hind.precomp
    Fin.val_injective)
    (fun i => h1 i) (fun i => h0 i) (fun i : Fin n => c i) (fun i => hc i) (by rw [hWn]; exact hn.2)
  refine le_trans ?_ h
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [h01] with ω hω hωt
  have hωt' : t ≤ ∑' i, c i * ξ i ω := hωt
  have hb : ∀ i, 0 ≤ c i * ξ i ω ∧ c i * ξ i ω ≤ c i := by
    intro i
    rcases hω i with h2 | h2 <;> rw [h2] <;> constructor <;> simp [hc i]
  have hs : Summable fun i => c i * ξ i ω := Summable.of_nonneg_of_le (fun i => (hb i).1) (fun i =>
    (hb i).2) hsum.summable
  have e1 := hs.sum_add_tsum_nat_add n
  have e2 := hsum.summable.sum_add_tsum_nat_add n
  rw [hsum.tsum_eq] at e2
  have e3 : ∑' i, c (i + n) * ξ (i + n) ω ≤ ∑' i, c (i + n) :=
    Summable.tsum_le_tsum (fun i => (hb (i + n)).2) ((summable_nat_add_iff n).mpr hs)
      ((summable_nat_add_iff n).mpr hsum.summable)
  have e4 : ∑ i : Fin n, c i * ξ i ω = ∑ i ∈ range n, c i * ξ i ω := Fin.sum_univ_eq_sum_range (fun
    i => c i * ξ i ω) n
  have e5 : ∑ i ∈ range n, c i ≤ 1 := sum_le_hasSum _ (fun i _ => hc i) hsum
  change (∑ i : Fin n, c i) / 3 < ∑ i : Fin n, c i * ξ i ω
  rw [hWn, e4]
  linarith [hn.1]

end ProbP

end FullEMC
