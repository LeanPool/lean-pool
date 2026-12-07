/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.LimitProfiles
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.FiniteLimitUtilities

/-!
# Empirical finite-block observables

Finite observables of sliding block laws are identified with ordinary window
averages.  Coordinatewise convergence of a limit profile then gives convergence
of every such observable, and agreement of the observable on every possible
limit profile forces convergence on the full cutoff sequence.  These are the
finite-observable and all-subsequences steps in the proof of Kamae (1973),
statement (4.9), pp. 142–147.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open Filter Topology
open scoped BigOperators

noncomputable section

/-- The empirical average of a real observable on length-`q` words.  This is the
finite-block observable used in the local-correction averaging step of Kamae
(1973), statement (4.9), pp. 142–147. -/
noncomputable def empiricalObservable
    {C : Type*} [Fintype C] [DecidableEq C]
    (x : ℕ → C) (N q : ℕ) (F : (Fin q → C) → ℝ) : ℝ :=
  ∑ w : Fin q → C, empiricalLaw x N q w * F w

/-- The length-`q` word beginning at the physical start `i`.  This is the
sliding-window carrier used in Kamae (1973), statement (4.9), pp. 142–147. -/
private def empiricalWindow {C : Type*}
    (x : ℕ → C) (i q : ℕ) : Fin q → C :=
  fun r => x (i + r.val)

/-- Adding one start to a sliding count contributes exactly the word observed at
that new start.  This is the finite reindexing step for Kamae (1973), statement
(4.9), pp. 142–147. -/
private theorem wordCount_tuple_succ
    {C : Type*} [DecidableEq C]
    (x : ℕ → C) {q : ℕ} (w : Fin q → C) (N : ℕ) :
    wordCount x (List.ofFn w) (N + 1) =
      wordCount x (List.ofFn w) N +
        if w = empiricalWindow x N q then 1 else 0 := by
  (simp [wordCount, List.range_succ, prefixList, eq_comm]; rfl)

/-- Summing weighted word counts over all words equals summing the observable
over all physical starts.  This is the finite partition of starts used in
Kamae (1973), statement (4.9), pp. 142–147. -/
private theorem weighted_wordCount_eq_windowSum
    {C : Type*} [Fintype C] [DecidableEq C]
    (x : ℕ → C) (N q : ℕ) (F : (Fin q → C) → ℝ) :
    (∑ w : Fin q → C,
      (wordCount x (List.ofFn w) N : ℝ) * F w) =
      ∑ i ∈ Finset.range N, F (empiricalWindow x i q) := by
  classical
  induction N with
  | zero =>
      simp [wordCount]
  | succ N ih =>
      calc
        (∑ w : Fin q → C,
            (wordCount x (List.ofFn w) (N + 1) : ℝ) * F w) =
            (∑ w : Fin q → C,
              (wordCount x (List.ofFn w) N : ℝ) * F w) +
              ∑ w : Fin q → C,
                ((if w = empiricalWindow x N q then 1 else 0 : ℕ) : ℝ) * F w := by
          simp_rw [wordCount_tuple_succ]
          simp only [Nat.cast_add, add_mul, Finset.sum_add_distrib]
        _ = (∑ i ∈ Finset.range N, F (empiricalWindow x i q)) +
              F (empiricalWindow x N q) := by
          rw [ih]
          simp
        _ = ∑ i ∈ Finset.range (N + 1), F (empiricalWindow x i q) := by
          rw [Finset.sum_range_succ]

/-- A finite empirical observable is exactly the normalized sliding-window
average of that observable.  This is the finite reindexing identity used in
Kamae (1973), statement (4.9), pp. 142–147. -/
theorem empiricalObservable_eq_windowAverage
    {C : Type*} [Fintype C] [DecidableEq C]
    (x : ℕ → C) (N q : ℕ) (F : (Fin q → C) → ℝ) :
    empiricalObservable x N q F =
      (∑ i ∈ Finset.range N, F (fun r => x (i + r.val))) / (N : ℝ) := by
  classical
  unfold empiricalObservable empiricalLaw
  simp only [div_eq_mul_inv]
  calc
    (∑ w : Fin q → C,
        ((wordCount x (List.ofFn w) N : ℝ) * (N : ℝ)⁻¹) * F w) =
        (∑ w : Fin q → C,
          (wordCount x (List.ofFn w) N : ℝ) * F w) * (N : ℝ)⁻¹ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro w _
      ring
    _ = (∑ i ∈ Finset.range N, F (empiricalWindow x i q)) *
          (N : ℝ)⁻¹ := by
      rw [weighted_wordCount_eq_windowSum]
    _ = (∑ i ∈ Finset.range N, F (fun r => x (i + r.val))) /
          (N : ℝ) := by
      rw [div_eq_mul_inv]
      rfl

/-- Along a block-law limit profile, every fixed finite observable converges to
its expectation under the limiting block law.  This is the finite-simplex
passage in Kamae (1973), statement (4.9), pp. 142–147. -/
theorem empiricalObservable_tendsto_of_limitProfile
    {C : Type*} [Fintype C] [DecidableEq C]
    (x : ℕ → C) {S : Set ℕ} {μ : BlockFamily C}
    (hμ : IsLimitProfile x S μ)
    (q : ℕ) (F : (Fin q → C) → ℝ) :
    Filter.Tendsto (fun N => empiricalObservable x N q F)
      (Filter.atTop ⊓ Filter.principal S)
      (𝓝 (∑ w : Fin q → C, μ.law q w * F w)) := by
  simpa only [empiricalObservable] using
    (finiteWeightedSum_tendsto F (fun w => hμ.2 q w))

/-- If every empirical limit profile gives the same expectation to a fixed
finite observable, then the full sequence of empirical observable averages
converges to that value.  This is the all-subsequences criterion in Kamae
(1973), statement (4.9), pp. 142–147. -/
theorem empiricalObservable_tendsto_of_all_limitProfiles
    {C : Type*} [Fintype C] [DecidableEq C]
    (x : ℕ → C) (q : ℕ) (F : (Fin q → C) → ℝ) (a : ℝ)
    (hlimit : ∀ (S : Set ℕ) (μ : BlockFamily C),
      IsLimitProfile x S μ →
        (∑ w : Fin q → C, μ.law q w * F w) = a) :
    Filter.Tendsto (fun N => empiricalObservable x N q F)
      Filter.atTop (𝓝 a) := by
  classical
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  by_contra htail
  push Not at htail
  let bad : Set ℕ :=
    {N | ε ≤ dist (empiricalObservable x N q F) a}
  have hfrequent : ∃ᶠ N : ℕ in Filter.atTop, N ∈ bad := by
    rw [Filter.frequently_atTop]
    intro M
    obtain ⟨N, hMN, hN⟩ := htail M
    exact ⟨N, hMN, by simpa [bad] using hN⟩
  have hbadInfinite : bad.Infinite := by
    rw [Set.infinite_iff_frequently_cofinite, Nat.cofinite_eq_atTop]
    exact hfrequent
  obtain ⟨S, hSsub, μ, hμ⟩ :=
    Agafonov.exists_isLimitProfile_subset x bad hbadInfinite
  have hobservable :=
    empiricalObservable_tendsto_of_limitProfile x hμ q F
  have hvalue := hlimit S μ hμ
  rw [hvalue] at hobservable
  have hnear :
      ∀ᶠ N : ℕ in Filter.atTop ⊓ Filter.principal S,
        dist (empiricalObservable x N q F) a < ε :=
    Metric.tendsto_nhds.mp hobservable ε hε
  have hfar :
      ∀ᶠ N : ℕ in Filter.atTop ⊓ Filter.principal S,
        ε ≤ dist (empiricalObservable x N q F) a := by
    exact eventually_inf_principal.2 <|
      Filter.Eventually.of_forall fun N hNS => by
        simpa [bad] using hSsub hNS
  have hne :
      (Filter.atTop ⊓ Filter.principal S).NeBot := by
    rw [← Nat.cofinite_eq_atTop]
    exact hμ.1.cofinite_inf_principal_neBot
  let : NeBot (Filter.atTop ⊓ Filter.principal S) := hne
  obtain ⟨N, hNnear, hNfar⟩ := (hnear.and hfar).exists
  exact (not_lt_of_ge hNfar) hNnear

end

end Agafonov.Kamae1973
