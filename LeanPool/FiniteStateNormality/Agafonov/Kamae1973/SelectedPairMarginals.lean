/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.ShiftedNormalProfiles
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.CappedGapZeroEntropy

/-!
# Marginals of selected-letter and capped-gap profiles

The selected-clock pair process records the one-step-shifted normal letter and
the capped selector gap.  Finite summation over either coordinate identifies the
corresponding projected empirical law.  These are the marginal reductions used
in Kamae (1973), statement (4.9), pp. 142–147.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open Filter Topology
open scoped BigOperators

noncomputable section

/-- The selected-clock pair of the shifted normal letter and the capped gap,
as used in Kamae (1973), statement (4.9), pp. 142–147. -/
def selectedPair {b : ℕ} (τ : ℕ → ℕ) (L : ℕ)
    (y : ℕ → Fin b) (j : ℕ) : Fin b × Fin (L + 1) :=
  (y (j + 1), cappedGap τ L j)

private def profileWindow {C : Type*} (x : ℕ → C) (i n : ℕ) : Fin n → C :=
  fun r => x (i + r)

private def profileHit {C : Type*} [DecidableEq C] (x : ℕ → C)
    {n : ℕ} (w : Fin n → C) (i : ℕ) : ℕ :=
  if w = profileWindow x i n then 1 else 0

private theorem wordCount_ofFn_succ_aux {C : Type*} [DecidableEq C]
    (x : ℕ → C) {n : ℕ} (w : Fin n → C) (N : ℕ) :
    wordCount x (List.ofFn w) (N + 1) =
      wordCount x (List.ofFn w) N + profileHit x w N := by
  (simp [wordCount, List.range_succ, prefixList, eq_comm]; rfl)

private theorem pairHit_fst_sum
    {A B : Type*} [Finite A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (z : ℕ → A × B) {n : ℕ} (u : Fin n → A) (i : ℕ) :
    (∑ v : Fin n → B, profileHit z (fun r => (u r, v r)) i) =
      profileHit (fun k => (z k).1) u i := by
  classical
  let := Fintype.ofFinite A
  by_cases hu : u = profileWindow (fun k => (z k).1) i n
  · have hpair (v : Fin n → B) :
        (fun r => (u r, v r)) = profileWindow z i n ↔
          v = profileWindow (fun k => (z k).2) i n := by
      constructor
      · intro h
        funext r
        have hr := congrArg Prod.snd (congrFun h r)
        simpa [profileWindow] using hr
      · intro hv
        funext r
        apply Prod.ext
        · have hr := congrFun hu r
          simpa [profileWindow] using hr
        · have hr := congrFun hv r
          simpa [profileWindow] using hr
    calc
      (∑ v : Fin n → B, profileHit z (fun r => (u r, v r)) i) =
          ∑ v : Fin n → B,
            if v = profileWindow (fun k => (z k).2) i n then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro v _
        simp only [profileHit, hpair v]
      _ = 1 := by
        simp
      _ = profileHit (fun k => (z k).1) u i := by
        simp [profileHit, hu]
  · have hpair_ne (v : Fin n → B) :
        (fun r => (u r, v r)) ≠ profileWindow z i n := by
      intro h
      apply hu
      funext r
      have hr := congrArg Prod.fst (congrFun h r)
      simpa [profileWindow] using hr
    calc
      (∑ v : Fin n → B, profileHit z (fun r => (u r, v r)) i) =
          ∑ _v : Fin n → B, 0 := by
        apply Finset.sum_congr rfl
        intro v _
        rw [profileHit, ite_eq_right (hpair_ne v)]
      _ = 0 := by
        simp
      _ = profileHit (fun k => (z k).1) u i := by
        simp [profileHit, hu]

private theorem pairHit_snd_sum
    {A B : Type*} [Fintype A] [Finite B]
    [DecidableEq A] [DecidableEq B]
    (z : ℕ → A × B) {n : ℕ} (v : Fin n → B) (i : ℕ) :
    (∑ u : Fin n → A, profileHit z (fun r => (u r, v r)) i) =
      profileHit (fun k => (z k).2) v i := by
  classical
  let := Fintype.ofFinite B
  by_cases hv : v = profileWindow (fun k => (z k).2) i n
  · have hpair (u : Fin n → A) :
        (fun r => (u r, v r)) = profileWindow z i n ↔
          u = profileWindow (fun k => (z k).1) i n := by
      constructor
      · intro h
        funext r
        have hr := congrArg Prod.fst (congrFun h r)
        simpa [profileWindow] using hr
      · intro hu
        funext r
        apply Prod.ext
        · have hr := congrFun hu r
          simpa [profileWindow] using hr
        · have hr := congrFun hv r
          simpa [profileWindow] using hr
    calc
      (∑ u : Fin n → A, profileHit z (fun r => (u r, v r)) i) =
          ∑ u : Fin n → A,
            if u = profileWindow (fun k => (z k).1) i n then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro u _
        simp only [profileHit, hpair u]
      _ = 1 := by
        simp
      _ = profileHit (fun k => (z k).2) v i := by
        simp [profileHit, hv]
  · have hpair_ne (u : Fin n → A) :
        (fun r => (u r, v r)) ≠ profileWindow z i n := by
      intro h
      apply hv
      funext r
      have hr := congrArg Prod.snd (congrFun h r)
      simpa [profileWindow] using hr
    calc
      (∑ u : Fin n → A, profileHit z (fun r => (u r, v r)) i) =
          ∑ _u : Fin n → A, 0 := by
        apply Finset.sum_congr rfl
        intro u _
        rw [profileHit, ite_eq_right (hpair_ne u)]
      _ = 0 := by
        simp
      _ = profileHit (fun k => (z k).2) v i := by
        simp [profileHit, hv]

private theorem pairWordCount_fst_sum
    {A B : Type*} [Finite A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (z : ℕ → A × B) (N n : ℕ) (u : Fin n → A) :
    (∑ v : Fin n → B,
        wordCount z (List.ofFn fun r => (u r, v r)) N) =
      wordCount (fun k => (z k).1) (List.ofFn u) N := by
  classical
  let := Fintype.ofFinite A
  induction N with
  | zero =>
      simp [wordCount]
  | succ N ih =>
      simp_rw [wordCount_ofFn_succ_aux]
      rw [Finset.sum_add_distrib, ih, pairHit_fst_sum]

private theorem pairWordCount_snd_sum
    {A B : Type*} [Fintype A] [Finite B]
    [DecidableEq A] [DecidableEq B]
    (z : ℕ → A × B) (N n : ℕ) (v : Fin n → B) :
    (∑ u : Fin n → A,
        wordCount z (List.ofFn fun r => (u r, v r)) N) =
      wordCount (fun k => (z k).2) (List.ofFn v) N := by
  classical
  let := Fintype.ofFinite B
  induction N with
  | zero =>
      simp [wordCount]
  | succ N ih =>
      simp_rw [wordCount_ofFn_succ_aux]
      rw [Finset.sum_add_distrib, ih, pairHit_snd_sum]

private theorem pairEmpiricalLaw_fst_sum
    {A B : Type*} [Finite A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (z : ℕ → A × B) (N n : ℕ) (u : Fin n → A) :
    (∑ v : Fin n → B,
        empiricalLaw z N n (fun r => (u r, v r))) =
      empiricalLaw (fun k => (z k).1) N n u := by
  classical
  let := Fintype.ofFinite A
  simp only [empiricalLaw, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Nat.cast_sum, pairWordCount_fst_sum]

private theorem pairEmpiricalLaw_snd_sum
    {A B : Type*} [Fintype A] [Finite B]
    [DecidableEq A] [DecidableEq B]
    (z : ℕ → A × B) (N n : ℕ) (v : Fin n → B) :
    (∑ u : Fin n → A,
        empiricalLaw z N n (fun r => (u r, v r))) =
      empiricalLaw (fun k => (z k).2) N n v := by
  classical
  let := Fintype.ofFinite B
  simp only [empiricalLaw, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Nat.cast_sum, pairWordCount_snd_sum]

/-- Every limit profile of the selected pair has Bernoulli first marginal.  This
is the normal-coordinate marginal in Kamae (1973), statement (4.9),
pp. 142–147. -/
theorem selectedPair_profile_fst
    {b : ℕ} (P : LetterDistribution b)
    (τ : ℕ → ℕ) (L : ℕ) (y : ℕ → Fin b)
    (hy : IsWeightedNormal P y)
    {S : Set ℕ} {ν : BlockFamily (Fin b × Fin (L + 1))}
    (hν : IsLimitProfile (selectedPair τ L y) S ν) :
    ∀ n : ℕ, ν.fst n = fun w : Fin n → Fin b =>
      ∏ i : Fin n, P.prob (w i) := by
  classical
  let : NeBot (atTop ⊓ Filter.principal S) := by
    rw [← Nat.cofinite_eq_atTop]
    exact hν.1.cofinite_inf_principal_neBot
  intro n
  funext u
  have hjoint :
      Tendsto
        (fun N : ℕ =>
          ∑ v : Fin n → Fin (L + 1),
            empiricalLaw (selectedPair τ L y) N n
              (fun i => (u i, v i)))
        (atTop ⊓ Filter.principal S)
        (𝓝 (ν.fst n u)) := by
    have hsum :=
      tendsto_finsetSum
        (Finset.univ : Finset (Fin n → Fin (L + 1)))
        (fun v _ => hν.2 n (fun i => (u i, v i)))
    simpa [BlockFamily.fst] using hsum
  have hmarg :
      Tendsto
        (fun N : ℕ => empiricalLaw (fun j => y (j + 1)) N n u)
        (atTop ⊓ Filter.principal S)
        (𝓝 (ν.fst n u)) := by
    simpa only [pairEmpiricalLaw_fst_sum, selectedPair] using hjoint
  have hnormal :
      Tendsto
        (fun N : ℕ => empiricalLaw (fun j => y (j + 1)) N n u)
        (atTop ⊓ Filter.principal S)
        (𝓝 (∏ i : Fin n, P.prob (u i))) := by
    exact
      (weightedNormal_empiricalLaw_tendsto
        (weightedNormal_shift hy 1) n u).mono_left inf_le_left
  exact tendsto_nhds_unique hmarg hnormal

/-- The second marginal of a selected-pair profile is, after restriction to an
infinite subset, an actual capped-gap limit profile.  This is the gap-coordinate
marginal in Kamae (1973), statement (4.9), pp. 142–147. -/
theorem selectedPair_profile_snd
    {b : ℕ} (τ : ℕ → ℕ) (L : ℕ) (y : ℕ → Fin b)
    {S : Set ℕ} {ν : BlockFamily (Fin b × Fin (L + 1))}
    (hν : IsLimitProfile (selectedPair τ L y) S ν) :
    ∃ S' : Set ℕ, S' ⊆ S ∧ S'.Infinite ∧
      ∃ μ : BlockFamily (Fin (L + 1)),
        IsLimitProfile (cappedGap τ L) S' μ ∧
        ∀ n : ℕ, ν.snd n = μ.law n := by
  classical
  obtain ⟨S', hsub, μ, hμ⟩ :=
    exists_isLimitProfile_subset (cappedGap τ L) S hν.1
  have hν' : IsLimitProfile (selectedPair τ L y) S' ν :=
    isLimitProfile_of_subset (selectedPair τ L y) ν hν hsub hμ.1
  refine ⟨S', hsub, hμ.1, μ, hμ, ?_⟩
  let : NeBot (atTop ⊓ Filter.principal S') := by
    rw [← Nat.cofinite_eq_atTop]
    exact hμ.1.cofinite_inf_principal_neBot
  intro n
  funext v
  have hjoint :
      Tendsto
        (fun N : ℕ =>
          ∑ u : Fin n → Fin b,
            empiricalLaw (selectedPair τ L y) N n
              (fun i => (u i, v i)))
        (atTop ⊓ Filter.principal S')
        (𝓝 (ν.snd n v)) := by
    have hsum :=
      tendsto_finsetSum
        (Finset.univ : Finset (Fin n → Fin b))
        (fun u _ => hν'.2 n (fun i => (u i, v i)))
    simpa [BlockFamily.snd] using hsum
  have hmarg :
      Tendsto
        (fun N : ℕ => empiricalLaw (cappedGap τ L) N n v)
        (atTop ⊓ Filter.principal S')
        (𝓝 (ν.snd n v)) := by
    simpa only [pairEmpiricalLaw_snd_sum, selectedPair] using hjoint
  exact tendsto_nhds_unique hmarg (hμ.2 n v)

end

end Agafonov.Kamae1973
