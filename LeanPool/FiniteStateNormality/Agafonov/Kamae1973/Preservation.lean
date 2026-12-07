/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.SelectorFrequency
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.ZeroEntropyDisjoint
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.LimitProfiles
public import Mathlib.Data.Nat.Nth
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
# Preservation assembly for Kamae's selector lemma

This file assembles finite joint and selector limit profiles, identifies their
marginals, applies zero-entropy disjointness, and invokes the finite selector
frequency theorem from T. Kamae, *Subsequences of normal sequences*, Israel J.
Math. 16 (1973), Lemma 4.1, p. 141.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open Filter Topology
open scoped BigOperators

noncomputable section

private def marginalWindow {C : Type*} (x : ℕ → C) (i n : ℕ) : Fin n → C :=
  fun j => x (i + j)

private def marginalHit {C : Type*} [DecidableEq C] (x : ℕ → C)
    {n : ℕ} (w : Fin n → C) (i : ℕ) : ℕ :=
  if w = marginalWindow x i n then 1 else 0

private theorem wordCount_ofFn_succ_marginal {C : Type*} [DecidableEq C]
    (x : ℕ → C) {n : ℕ} (w : Fin n → C) (N : ℕ) :
    wordCount x (List.ofFn w) (N + 1) =
      wordCount x (List.ofFn w) N + marginalHit x w N := by
  (simp [wordCount, List.range_succ, marginalHit, prefixList, eq_comm]; rfl)

private theorem pair_word_eq_window_iff
    {A B : Type*} (x : ℕ → A) (y : ℕ → B)
    {n : ℕ} (u : Fin n → A) (v : Fin n → B) (N : ℕ) :
    (fun i => (u i, v i)) =
        marginalWindow (fun k => (x k, y k)) N n ↔
      u = marginalWindow x N n ∧ v = marginalWindow y N n := by
  constructor
  · intro h
    constructor
    · funext i
      have hi := congrFun h i
      simpa [marginalWindow] using congrArg Prod.fst hi
    · funext i
      have hi := congrFun h i
      simpa [marginalWindow] using congrArg Prod.snd hi
  · rintro ⟨hu, hv⟩
    subst u
    subst v
    rfl

private theorem sum_pairHit_fst
    {A B : Type*} [Fintype B] [DecidableEq A] [DecidableEq B]
    (x : ℕ → A) (y : ℕ → B) {n : ℕ} (u : Fin n → A) (N : ℕ) :
    ∑ v : Fin n → B,
        marginalHit (fun k => (x k, y k)) (fun i => (u i, v i)) N =
      marginalHit x u N := by
  classical
  simp only [marginalHit]
  simp_rw [pair_word_eq_window_iff]
  by_cases hu : u = marginalWindow x N n
  · simp [hu]
  · simp [hu]

private theorem sum_pairHit_snd
    {A B : Type*} [Fintype A] [DecidableEq A] [DecidableEq B]
    (x : ℕ → A) (y : ℕ → B) {n : ℕ} (v : Fin n → B) (N : ℕ) :
    ∑ u : Fin n → A,
        marginalHit (fun k => (x k, y k)) (fun i => (u i, v i)) N =
      marginalHit y v N := by
  classical
  simp only [marginalHit]
  simp_rw [pair_word_eq_window_iff]
  by_cases hv : v = marginalWindow y N n
  · simp [hv]
  · simp [hv]

private theorem sum_wordCount_pair_fst
    {A B : Type*} [Fintype B] [DecidableEq A] [DecidableEq B]
    (x : ℕ → A) (y : ℕ → B) (N : ℕ) {n : ℕ} (u : Fin n → A) :
    (∑ v : Fin n → B,
      wordCount (fun k => (x k, y k))
        (List.ofFn (fun i => (u i, v i))) N) =
      wordCount x (List.ofFn u) N := by
  classical
  induction N with
  | zero => simp [wordCount]
  | succ N ih =>
      simp_rw [wordCount_ofFn_succ_marginal]
      rw [Finset.sum_add_distrib, ih, sum_pairHit_fst x y u N]

private theorem sum_wordCount_pair_snd
    {A B : Type*} [Fintype A] [DecidableEq A] [DecidableEq B]
    (x : ℕ → A) (y : ℕ → B) (N : ℕ) {n : ℕ} (v : Fin n → B) :
    (∑ u : Fin n → A,
      wordCount (fun k => (x k, y k))
        (List.ofFn (fun i => (u i, v i))) N) =
      wordCount y (List.ofFn v) N := by
  classical
  induction N with
  | zero => simp [wordCount]
  | succ N ih =>
      simp_rw [wordCount_ofFn_succ_marginal]
      rw [Finset.sum_add_distrib, ih, sum_pairHit_snd x y v N]

private theorem empiricalLaw_pair_fst
    {A B : Type*} [Fintype B] [DecidableEq A] [DecidableEq B]
    (x : ℕ → A) (y : ℕ → B) (N n : ℕ) (u : Fin n → A) :
    (∑ v : Fin n → B,
      empiricalLaw (fun k => (x k, y k)) N n (fun i => (u i, v i))) =
      empiricalLaw x N n u := by
  classical
  simp only [empiricalLaw, div_eq_mul_inv]
  rw [← Finset.sum_mul]
  have hcount :
      (∑ v : Fin n → B,
        (wordCount (fun k => (x k, y k))
          (List.ofFn (fun i => (u i, v i))) N : ℝ)) =
        (wordCount x (List.ofFn u) N : ℝ) := by
    rw [← Nat.cast_sum, sum_wordCount_pair_fst x y N u]
  rw [hcount]

private theorem empiricalLaw_pair_snd
    {A B : Type*} [Fintype A] [DecidableEq A] [DecidableEq B]
    (x : ℕ → A) (y : ℕ → B) (N n : ℕ) (v : Fin n → B) :
    (∑ u : Fin n → A,
      empiricalLaw (fun k => (x k, y k)) N n (fun i => (u i, v i))) =
      empiricalLaw y N n v := by
  classical
  simp only [empiricalLaw, div_eq_mul_inv]
  rw [← Finset.sum_mul]
  have hcount :
      (∑ u : Fin n → A,
        (wordCount (fun k => (x k, y k))
          (List.ofFn (fun i => (u i, v i))) N : ℝ)) =
        (wordCount y (List.ofFn v) N : ℝ) := by
    rw [← Nat.cast_sum, sum_wordCount_pair_snd x y N v]
  rw [hcount]

private theorem tendsto_fintype_sum_assembly
    {ι : Type*} [Fintype ι] {f : ℕ → ι → ℝ} {g : ι → ℝ}
    (h : ∀ i, Tendsto (fun k => f k i) atTop (𝓝 (g i))) :
    Tendsto (fun k => ∑ i, f k i) atTop (𝓝 (∑ i, g i)) := by
  simpa using
    tendsto_finsetSum (Finset.univ : Finset ι) (fun i _ => h i)

private theorem weightedNormal_empirical_tendsto
    {b : ℕ} (P : LetterDistribution b) {x : ℕ → Fin b}
    (hx : IsWeightedNormal P x) (n : ℕ) (u : Fin n → Fin b) :
    Tendsto (fun N => empiricalLaw x N n u) atTop
      (𝓝 (∏ i : Fin n, P.prob (u i))) := by
  simpa only [empiricalLaw, wordCount_fin_eq_blockCount,
    LetterDistribution.wordMass_ofFn] using hx (List.ofFn u)

private theorem joint_limit_first_marginal
    {b : ℕ} (P : LetterDistribution b) (x : ℕ → Fin b)
    (t : ℕ → Bool) (cut : ℕ → ℕ)
    (ν : BlockFamily (Fin b × Bool))
    (hx : IsWeightedNormal P x) (hcut : Tendsto cut atTop atTop)
    (hjoint : ∀ n z,
      Tendsto
        (fun k => empiricalLaw (fun i => (x i, t i)) (cut k) n z)
        atTop (𝓝 (ν.law n z))) :
    ∀ n, ν.fst n = fun u : Fin n → Fin b => ∏ i, P.prob (u i) := by
  classical
  intro n
  funext u
  have hsum :
      Tendsto
        (fun k => ∑ v : Fin n → Bool,
          empiricalLaw (fun i => (x i, t i)) (cut k) n
            (fun i => (u i, v i)))
        atTop
        (𝓝 (∑ v : Fin n → Bool, ν.law n (fun i => (u i, v i)))) := by
    exact tendsto_fintype_sum_assembly
      (fun v => hjoint n (fun i => (u i, v i)))
  have hν :
      Tendsto (fun k => empiricalLaw x (cut k) n u) atTop
        (𝓝 (ν.fst n u)) := by
    have heq :
        (fun k => ∑ v : Fin n → Bool,
          empiricalLaw (fun i => (x i, t i)) (cut k) n
            (fun i => (u i, v i))) =
          fun k => empiricalLaw x (cut k) n u := by
      funext k
      exact empiricalLaw_pair_fst x t (cut k) n u
    rw [heq] at hsum
    change Tendsto (fun k => empiricalLaw x (cut k) n u) atTop
      (𝓝 (ν.fst n u)) at hsum
    exact hsum
  have hP :
      Tendsto (fun k => empiricalLaw x (cut k) n u) atTop
        (𝓝 (∏ i : Fin n, P.prob (u i))) := by
    exact (weightedNormal_empirical_tendsto P hx n u).comp hcut
  exact tendsto_nhds_unique hν hP

private theorem joint_limit_second_marginal
    {b : ℕ} (x : ℕ → Fin b) (t : ℕ → Bool) (cut : ℕ → ℕ)
    (ν : BlockFamily (Fin b × Bool)) (μ : BlockFamily Bool)
    (hjoint : ∀ n z,
      Tendsto
        (fun k => empiricalLaw (fun i => (x i, t i)) (cut k) n z)
        atTop (𝓝 (ν.law n z)))
    (hselector : ∀ n v,
      Tendsto (fun k => empiricalLaw t (cut k) n v)
        atTop (𝓝 (μ.law n v))) :
    ∀ n, ν.snd n = μ.law n := by
  classical
  intro n
  funext v
  have hsum :
      Tendsto
        (fun k => ∑ u : Fin n → Fin b,
          empiricalLaw (fun i => (x i, t i)) (cut k) n
            (fun i => (u i, v i)))
        atTop
        (𝓝 (∑ u : Fin n → Fin b, ν.law n (fun i => (u i, v i)))) := by
    exact tendsto_fintype_sum_assembly
      (fun u => hjoint n (fun i => (u i, v i)))
  have hν :
      Tendsto (fun k => empiricalLaw t (cut k) n v) atTop
        (𝓝 (ν.snd n v)) := by
    have heq :
        (fun k => ∑ u : Fin n → Fin b,
          empiricalLaw (fun i => (x i, t i)) (cut k) n
            (fun i => (u i, v i))) =
          fun k => empiricalLaw t (cut k) n v := by
      funext k
      exact empiricalLaw_pair_snd x t (cut k) n v
    rw [heq] at hsum
    change Tendsto (fun k => empiricalLaw t (cut k) n v) atTop
      (𝓝 (ν.snd n v)) at hsum
    exact hsum
  exact tendsto_nhds_unique hν (hselector n v)

private theorem limitProfile_tendsto_along
    {C : Type*} [Fintype C] [DecidableEq C]
    (x : ℕ → C) {S : Set ℕ} (μ : BlockFamily C)
    (hprofile : IsLimitProfile x S μ)
    (cut : ℕ → ℕ) (hcut : StrictMono cut) (hmem : ∀ k, cut k ∈ S)
    (n : ℕ) (w : Fin n → C) :
    Tendsto (fun k => empiricalLaw x (cut k) n w) atTop
      (𝓝 (μ.law n w)) := by
  have hto : Tendsto cut atTop (atTop ⊓ Filter.principal S) := by
    rw [tendsto_inf, tendsto_principal]
    exact ⟨hcut.tendsto_atTop, Eventually.of_forall hmem⟩
  exact (hprofile.2 n w).comp hto

private theorem infinite_subset_reenumeration
    (τ ψ : ℕ → ℕ) (hτ : StrictMono τ)
    {S : Set ℕ} (hS : S.Infinite)
    (hsub : S ⊆ Set.range (fun k => τ (ψ k))) :
    ∃ χ : ℕ → ℕ,
      StrictMono (fun k => ψ (χ k)) ∧
      ∀ k, τ (ψ (χ k)) ∈ S := by
  classical
  have hset : {N : ℕ | N ∈ S}.Infinite := by simpa using hS
  let enum : ℕ → ℕ := Nat.nth (fun N => N ∈ S)
  have henum_mono : StrictMono enum := Nat.nth_strictMono hset
  have henum_mem (k : ℕ) : enum k ∈ S := by
    dsimp [enum]
    exact Nat.nth_mem_of_infinite hset k
  have hex (k : ℕ) : ∃ j, τ (ψ j) = enum k := hsub (henum_mem k)
  choose χ hχ using hex
  refine ⟨χ, ?_, ?_⟩
  · intro i j hij
    apply (hτ.lt_iff_lt).mp
    rw [hχ i, hχ j]
    exact henum_mono hij
  · intro k
    rw [hχ k]
    exact henum_mem k

private theorem preservation_of_selected_frequency
    (hfrequency :
      ∀ {b : ℕ} (P : LetterDistribution b) (x : ℕ → Fin b)
        (τ ψ : ℕ → ℕ) (_hτ : StrictMono τ) (_hψ : StrictMono ψ)
        (_hgrowth : HasLinearGrowth τ)
        (μ : BlockFamily Bool) (ν : BlockFamily (Fin b × Bool)),
        (∀ n z,
          Tendsto
            (fun k => empiricalLaw
              (fun i => (x i, rangeIndicator τ i)) (τ (ψ k)) n z)
            atTop (𝓝 (ν.law n z))) →
        (∀ n v,
          Tendsto
            (fun k => empiricalLaw (rangeIndicator τ) (τ (ψ k)) n v)
            atTop (𝓝 (μ.law n v))) →
        (∀ n, ν.law n = BlockFamily.prod P μ n) →
        ∀ w : List (Fin b),
          Tendsto
            (fun k =>
              (blockCount (fun i => x (τ i)) w (ψ k) : ℝ) / (ψ k : ℝ))
            atTop (𝓝 (P.wordMass w))) :
    PreservationStatement := by
  intro b P τ hτ hgrowth hfour
  change IsCompletelyDeterministic (rangeIndicator τ) at hfour
  change ∀ x : ℕ → Fin b, IsWeightedNormal P x →
    IsWeightedNormal P (fun n => x (τ n))
  intro x hx
  change ∀ w : List (Fin b),
    Tendsto
      (fun n => (blockCount (fun i => x (τ i)) w n : ℝ) / (n : ℝ))
      atTop (𝓝 (P.wordMass w))
  intro w
  apply Filter.tendsto_of_subseq_tendsto
  intro φ hφ
  obtain ⟨σ, _hσ, hψraw⟩ :=
    Filter.strictMono_subseq_of_tendsto_atTop hφ
  let ψ : ℕ → ℕ := φ ∘ σ
  have hψ : StrictMono ψ := by simpa [ψ] using hψraw
  let cut : ℕ → ℕ := fun k => τ (ψ k)
  have hcut : StrictMono cut := by
    dsimp [cut]
    exact hτ.comp hψ
  let initialSet : Set ℕ := Set.range cut
  have hinitial : initialSet.Infinite :=
    Set.infinite_range_of_injective hcut.injective
  let joint : ℕ → Fin b × Bool :=
    fun i => (x i, rangeIndicator τ i)
  obtain ⟨jointSet, hjointSub, ν, hν⟩ :=
    Agafonov.exists_isLimitProfile_subset joint initialSet hinitial
  obtain ⟨finalSet, hfinalSub, μ, hμ⟩ :=
    Agafonov.exists_isLimitProfile_subset
      (rangeIndicator τ) jointSet hν.1
  have hνfinal : IsLimitProfile joint finalSet ν :=
    Agafonov.isLimitProfile_of_subset
      joint ν hν hfinalSub hμ.1
  have hfinalInitial : finalSet ⊆ initialSet :=
    hfinalSub.trans hjointSub
  have hfinalRange : finalSet ⊆ Set.range (fun k => τ (ψ k)) := by
    simpa [initialSet, cut] using hfinalInitial
  obtain ⟨χ, hψχ, hcutmemRaw⟩ :=
    infinite_subset_reenumeration τ ψ hτ hμ.1 hfinalRange
  let ψfinal : ℕ → ℕ := fun k => ψ (χ k)
  have hψfinal : StrictMono ψfinal := by
    simpa [ψfinal] using hψχ
  have hcutfinal : StrictMono (fun k => τ (ψfinal k)) :=
    hτ.comp hψfinal
  have hcutmem : ∀ k, τ (ψfinal k) ∈ finalSet := by
    intro k
    simpa [ψfinal] using hcutmemRaw k
  have hjoint : ∀ n z,
      Tendsto
        (fun k => empiricalLaw
          (fun i => (x i, rangeIndicator τ i)) (τ (ψfinal k)) n z)
        atTop (𝓝 (ν.law n z)) := by
    intro n z
    simpa [joint] using
      limitProfile_tendsto_along joint ν hνfinal
        (fun k => τ (ψfinal k)) hcutfinal hcutmem n z
  have hselector : ∀ n v,
      Tendsto
        (fun k => empiricalLaw (rangeIndicator τ) (τ (ψfinal k)) n v)
        atTop (𝓝 (μ.law n v)) := by
    intro n v
    exact limitProfile_tendsto_along
      (rangeIndicator τ) μ hμ
      (fun k => τ (ψfinal k)) hcutfinal hcutmem n v
  have hcut_tendsto :
      Tendsto (fun k => τ (ψfinal k)) atTop atTop :=
    hcutfinal.tendsto_atTop
  have hfst : ∀ n, ν.fst n =
      fun u : Fin n → Fin b => ∏ i, P.prob (u i) :=
    joint_limit_first_marginal P x (rangeIndicator τ)
      (fun k => τ (ψfinal k)) ν hx hcut_tendsto hjoint
  have hsnd : ∀ n, ν.snd n = μ.law n :=
    joint_limit_second_marginal x (rangeIndicator τ)
      (fun k => τ (ψfinal k)) ν μ hjoint hselector
  have hzero : μ.entropyRate = 0 := hfour finalSet μ hμ
  have hproduct : ∀ n, ν.law n = BlockFamily.prod P μ n :=
    zeroEntropy_disjoint P μ ν hfst hsnd hzero
  have hselected := hfrequency P x τ ψfinal hτ hψfinal hgrowth
    μ ν hjoint hselector hproduct w
  refine ⟨σ ∘ χ, ?_⟩
  simpa [ψ, ψfinal, Function.comp_apply] using hselected

/-- Under linear growth, complete determinism of the selector indicator preserves
`P`-weighted normality. This is the finite-block assembly of Kamae (1973),
Lemma 4.1, p. 141. -/
theorem preservation : PreservationStatement :=
  preservation_of_selected_frequency selected_frequency_of_product_profile

end
end Agafonov.Kamae1973
