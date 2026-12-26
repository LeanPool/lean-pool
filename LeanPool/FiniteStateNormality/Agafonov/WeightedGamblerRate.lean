/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.WeightedGambler
public import LeanPool.FiniteStateNormality.Agafonov.WeightedRecurrent

/-! Weighted log capital, bottom-component reduction, and the normal-input dichotomy. -/

@[expose] public section


namespace Agafonov
open Filter Topology
open scoped BigOperators
noncomputable section
namespace WeightedGambler
variable {b : ℕ} {α : LetterDistribution b} {Q : Type*}

open Classical in
theorem log_capital_eq_pathReward (G : WeightedGambler α Q) (hG : G.Positive)
    (q : Q) (w : List (Fin b)) :
    Real.log (G.capital q w) = G.machine.pathReward (fun q a => Real.log (G.factor q a)) q w := by
  induction w generalizing q with
  | nil => simp [capital]
  | cons a w ih =>
    rw [capital, Real.log_mul (ne_of_gt (hG q a)) (ne_of_gt (G.capital_pos hG _ _)), ih]
    rfl

open Classical in
/-- Positive survival and every-normal state-letter frequencies exclude zero wagers in a
strongly connected machine. The frequencies and stationary law are derived, not assumed. -/
theorem positive_of_survival [Finite Q] (G : WeightedGambler α Q)
    (hα : α.FullSupport) (hM : ∀ q r, G.machine.Reaches q r)
    {x : ℕ → Fin b} (hx : IsWeightedNormal α x)
    (hc : ∀ n, 0 < G.capital G.start (prefixList x n)) : G.Positive := by
  classical
  let := Fintype.ofFinite Q
  obtain ⟨π, _, hp, _, hf⟩ := G.machine.exists_normal_stateLetter_frequencies α hα hM
  intro q a
  obtain ⟨n, hn⟩ := count_unbounded_of_frequency_pos _ (mul_pos (hp q) (hα a))
    (hf x hx G.start q a) 1
  have hn' : 0 < G.machine.stateLetterCount x G.start q a n := by omega
  unfold Selector.stateLetterCount at hn'
  obtain ⟨i, hi, hia⟩ := Finset.sum_pos_iff.mp hn'
  have he : G.run G.start (prefixList x i) = q ∧ x i = a := by
    by_contra h
    simp [h] at hia
  have hs := hc (i + 1)
  rw [G.capital_prefix_succ, he.1, he.2] at hs
  exact (mul_pos_iff_of_pos_left (hc i)).mp hs

open Classical in
/-- The exact stationary weighted log rate, with the stationary law constructed internally. -/
theorem exists_log_rate [Fintype Q] (G : WeightedGambler α Q) (hα : α.FullSupport)
    (hM : ∀ q r, G.machine.Reaches q r) (hG : G.Positive)
    {x : ℕ → Fin b} (hx : IsWeightedNormal α x) :
    ∃ π : Q → ℝ,
      FiniteMarkov.IsStationary (G.machine.transitionMatrix α) π ∧ (∀ q, 0 < π q) ∧
      Tendsto (fun n : ℕ => Real.log (G.capital G.start (prefixList x n)) / n)
        atTop (𝓝 (∑ q, π q * ∑ a, α.prob a * Real.log (G.factor q a))) := by
  classical
  obtain ⟨π, hπ, hp, _, _, _⟩ := G.machine.exists_stationary_cesaro α hα hM
  refine ⟨π, hπ, hp, ?_⟩
  simpa only [G.log_capital_eq_pathReward hG, Selector.stationaryRewardMean] using
    G.machine.normal_pathReward_tendsto α hα hM hπ hx
      (fun q a => Real.log (G.factor q a)) G.start

open Classical in
/-- Every nonneutral recurrent state contributes strictly negative stationary log return. -/
theorem negative_log_rate [Finite Q] (G : WeightedGambler α Q) (hα : α.FullSupport)
    (hM : ∀ q r, G.machine.Reaches q r) (hG : G.Positive)
    {x : ℕ → Fin b} (hx : IsWeightedNormal α x)
    (hbad : ∃ q a, G.factor q a ≠ 1) :
    ∃ L : ℝ, L < 0 ∧
      Tendsto (fun n : ℕ => Real.log (G.capital G.start (prefixList x n)) / n) atTop (𝓝 L) := by
  classical
  let := Fintype.ofFinite Q
  obtain ⟨π, _, hp, ht⟩ := G.exists_log_rate hα hM hG hx
  refine ⟨_, ?_, ht⟩
  obtain ⟨q, a, ha⟩ := hbad
  apply Finset.sum_neg'
  · intro r _
    exact mul_nonpos_of_nonneg_of_nonpos (hp r).le (G.meanLog_nonpos r (hG r))
  · exact ⟨q, Finset.mem_univ _, mul_neg_of_pos_of_neg (hp q)
      (G.meanLog_neg hα q (hG q) ⟨a, ha⟩)⟩

open Classical in
/-- Restrict the original capital process to states reachable from a specified root. -/
def restrict (G : WeightedGambler α Q) (root : Q) :
    WeightedGambler α {q : Q // G.machine.Reaches root q} where
  step q a := ⟨G.step q a, q.property.trans ⟨[a], rfl⟩⟩
  start := ⟨root, Selector.Reaches.refl _ _⟩
  factor q a := G.factor q a
  factor_nonneg q a := G.factor_nonneg q a
  fair q := G.fair q

open Classical in
@[simp] theorem restrict_capital (G : WeightedGambler α Q) (root : Q)
    (q : {q : Q // G.machine.Reaches root q}) (w : List (Fin b)) :
    (G.restrict root).capital q w = G.capital q.val w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => exact congrArg (G.factor q.val a * ·) (ih _)

open Classical in
theorem restrict_start_capital (G : WeightedGambler α Q) (root : Q) (w : List (Fin b)) :
    (G.restrict root).capital (G.restrict root).start w = G.capital root w :=
  G.restrict_capital root _ w

open Classical in
theorem restrict_stronglyConnected (G : WeightedGambler α Q) {root : Q}
    (hr : G.machine.ClosedState root) :
    ∀ q r, (G.restrict root).machine.Reaches q r :=
  G.machine.reachableSelector_stronglyConnected hr

open Classical in
/-- Neutral factors leave capital exactly one, for every finite word. -/
theorem capital_eq_one (G : WeightedGambler α Q) (hG : ∀ q a, G.factor q a = 1)
    (q : Q) (w : List (Fin b)) : G.capital q w = 1 := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => simp [capital, hG, ih]

open Classical in
/-- A finite initial capital changes normalized log capital only by a vanishing term. -/
theorem log_rate_of_tail (G : WeightedGambler α Q) (x : ℕ → Fin b)
    (hc : ∀ n, 0 < G.capital G.start (prefixList x n)) (s : ℕ) {L : ℝ}
    (ht : Tendsto (fun n : ℕ =>
      Real.log (G.capital (G.run G.start (prefixList x s))
        (prefixList (fun i => x (s + i)) n)) / n) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => Real.log (G.capital G.start (prefixList x n)) / n) atTop (𝓝 L) := by
  let C := Real.log (G.capital G.start (prefixList x s))
  have htail (n : ℕ) : 0 < G.capital (G.run G.start (prefixList x s))
      (prefixList (fun i => x (s + i)) n) := by
    have h := hc (s + n)
    rw [prefix_add, G.capital_append] at h
    exact (mul_pos_iff_of_pos_left (hc s)).mp h
  have hC : Tendsto (fun n : ℕ => C / (n + s : ℕ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat C).comp (tendsto_add_atTop_nat s)
  have hratio : Tendsto (fun n : ℕ => (n : ℝ) / (n + s : ℕ)) atTop (𝓝 1) := by
    simpa only [Nat.cast_add] using tendsto_natCast_div_add_atTop (s : ℝ)
  have hlim := hC.add (ht.mul hratio)
  simp only [mul_one, zero_add] at hlim
  apply (tendsto_add_atTop_iff_nat s).mp
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [Nat.add_comm n s, prefix_add, G.capital_append,
    Real.log_mul (ne_of_gt (hc s)) (ne_of_gt (htail n))]
  dsimp [C]
  rw [add_div]
  congr 1
  field_simp

open Classical in
/-- Negative normalized log capital implies an eventual exponential bound with no prefactor. -/
theorem exponentialLoss_of_log_rate (G : WeightedGambler α Q) (x : ℕ → Fin b)
    (hc : ∀ n, 0 < G.capital G.start (prefixList x n)) {L : ℝ} (hL : L < 0)
    (ht : Tendsto (fun n : ℕ => Real.log (G.capital G.start (prefixList x n)) / n)
      atTop (𝓝 L)) : G.ExponentialLoss x := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (show L < L / 2 by linarith)))
  refine ⟨Real.exp (L / 2), Real.exp_pos _, ?_, max N 1, fun n hn => ?_⟩
  · simpa using Real.exp_lt_exp.mpr (show L / 2 < 0 by linarith)
  · have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have he := Real.exp_lt_exp.mpr ((div_lt_iff₀ hnR).mp (hN n (by omega)))
    rw [Real.exp_log (hc n), mul_comm, Real.exp_natCast_mul] at he
    exact he.le

open Classical in
/-- Full-support weighted Schnorr--Stimm loss dichotomy, allowing zero factors,
transient-only betting, and arbitrary finite transition graphs. -/
theorem schnorr_stimm_dichotomy [Finite Q] (G : WeightedGambler α Q)
    (hα : α.FullSupport) {x : ℕ → Fin b} (hx : IsWeightedNormal α x) :
    G.EventuallyConstant x ∨ G.ExponentialLoss x := by
  classical
  let := Fintype.ofFinite Q
  by_cases hz : ∃ s, G.capital G.start (prefixList x s) = 0
  · obtain ⟨s, hs⟩ := hz
    exact Or.inl ⟨s, fun n hn => (G.eventual_zero_of_zero_prefix x s hs n hn).trans hs.symm⟩
  have hc (n : ℕ) : 0 < G.capital G.start (prefixList x n) :=
    lt_of_le_of_ne (G.capital_nonneg _ _) (Ne.symm (fun h => hz ⟨n, h⟩))
  obtain ⟨s, hs⟩ := G.machine.weightedNormal_reaches_closedState α hα hx
  let root := G.run G.start (prefixList x s)
  let H := G.restrict root
  let y := fun i => x (s + i)
  have hy : IsWeightedNormal α y := (isWeightedNormal_shift_iff α x s).mpr hx
  have hM : ∀ q r, H.machine.Reaches q r := G.restrict_stronglyConnected hs
  have hcap (n : ℕ) : 0 < H.capital H.start (prefixList y n) := by
    have h := hc (s + n)
    rw [prefix_add, G.capital_append] at h
    simpa only [H, restrict_start_capital, root, y] using (mul_pos_iff_of_pos_left (hc s)).mp h
  have hH : H.Positive := H.positive_of_survival hα hM hy hcap
  by_cases hbad : ∃ q a, H.factor q a ≠ 1
  · obtain ⟨L, hL, ht⟩ := H.negative_log_rate hα hM hH hy hbad
    refine Or.inr (G.exponentialLoss_of_log_rate x hc hL (G.log_rate_of_tail x hc s ?_))
    simpa only [H, restrict_start_capital, root, y] using ht
  · have hneutral : ∀ q a, H.factor q a = 1 := by simpa only [not_exists, not_not] using hbad
    refine Or.inl ⟨s, fun n hn => ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [prefix_add, G.capital_append]
    have he := H.capital_eq_one hneutral H.start (prefixList y d)
    have he' : G.capital root (prefixList y d) = 1 := by
      simpa only [H, restrict_start_capital] using he
    rw [he', mul_one]

end WeightedGambler
end
end Agafonov
