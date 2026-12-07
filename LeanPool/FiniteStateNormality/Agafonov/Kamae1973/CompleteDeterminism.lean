/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.FiniteEntropy
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.ZeroEntropyDisjoint
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.LimitProfiles
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.Statements
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Order.Filter.AtTopBot.Finite
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Order.Filter.Finite
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Complete determinism and finite block entropy

The file proves a finite-block characterization of complete determinism for the
formalization of T. Kamae, *Subsequences of normal sequences*, Israel J. Math. 16 (1973):
a 0-1 sequence is completely deterministic (every empirical limit profile has entropy rate
zero) exactly when for every `ε > 0` some block length `n ≥ 1` has limsup empirical block
entropy per symbol below `ε`. Its compactness step is expressed with factorial block lengths: if
  no common block
length has small entropy on all limit profiles, one chooses increasingly late empirical
cutoffs whose first finitely many factorial block entropies stay uniformly positive, then
takes one more limit profile.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open Filter Topology
open scoped BigOperators

noncomputable section

private theorem blockEntropy_nonneg {C : Type*} [Fintype C]
    (μ : BlockFamily C) (n : ℕ) :
    0 ≤ μ.blockEntropy n :=
  finiteLawEntropy_nonneg (μ.law n) (μ.nonneg n) (μ.normalized n)

private theorem blockEntropy_zero {C : Type*} [Fintype C]
    (μ : BlockFamily C) :
    μ.blockEntropy 0 = 0 := by
  classical
  unfold BlockFamily.blockEntropy finiteLawEntropy
  have h := μ.normalized 0
  rw [Fintype.sum_unique] at h ⊢
  simp [h]

private theorem blockEntropy_mul_le {C : Type*} [Fintype C]
    (μ : BlockFamily C) (m k : ℕ) :
    μ.blockEntropy (m * k) ≤ (k : ℝ) * μ.blockEntropy m := by
  induction k with
  | zero =>
      simp [blockEntropy_zero]
  | succ k ih =>
      rw [Nat.mul_succ]
      calc
        μ.blockEntropy (m * k + m) ≤
            μ.blockEntropy (m * k) + μ.blockEntropy m :=
          blockEntropy_subadditive μ (m * k) m
        _ ≤ (k : ℝ) * μ.blockEntropy m + μ.blockEntropy m := by
          linarith
        _ = ((k + 1 : ℕ) : ℝ) * μ.blockEntropy m := by
          rw [Nat.cast_succ]
          ring

private theorem blockEntropy_ratio_mul_le {C : Type*} [Fintype C]
    (μ : BlockFamily C) {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    μ.blockEntropy (m * k) / ((m * k : ℕ) : ℝ) ≤
      μ.blockEntropy m / (m : ℝ) := by
  have hmk := blockEntropy_mul_le μ m k
  have hmReal : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hkReal : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [Nat.cast_mul]
  calc
    μ.blockEntropy (m * k) / ((m : ℝ) * (k : ℝ)) ≤
        ((k : ℝ) * μ.blockEntropy m) / ((m : ℝ) * (k : ℝ)) :=
      (div_le_div_iff_of_pos_right (mul_pos hmReal hkReal)).2 hmk
    _ = μ.blockEntropy m / (m : ℝ) := by
      field_simp [ne_of_gt hmReal, ne_of_gt hkReal]

private theorem blockEntropy_ratio_le_of_dvd {C : Type*} [Fintype C]
    (μ : BlockFamily C) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hdiv : m ∣ n) :
    μ.blockEntropy n / (n : ℝ) ≤ μ.blockEntropy m / (m : ℝ) := by
  rcases hdiv with ⟨k, rfl⟩
  have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  exact blockEntropy_ratio_mul_le μ hm hk

/-- For every stationary block family, positive-length entropy per symbol converges
to the infimum defining the entropy rate. This is the Fekete step for block entropy. -/
theorem entropyRate_tendsto {C : Type*} [Fintype C]
    (μ : BlockFamily C) :
    Tendsto
      (fun k : ℕ => μ.blockEntropy (k + 1) / ((k + 1 : ℕ) : ℝ))
      atTop (𝓝 μ.entropyRate) := by
  simpa only [BlockFamily.entropyRate] using
    tendsto_div_of_subadditive
      (fun n => μ.blockEntropy n)
      (blockEntropy_nonneg μ)
      (blockEntropy_subadditive μ)

private theorem entropyRate_nonneg {C : Type*} [Fintype C]
    (μ : BlockFamily C) :
    0 ≤ μ.entropyRate := by
  unfold BlockFamily.entropyRate
  apply le_ciInf
  intro k
  exact div_nonneg (blockEntropy_nonneg μ (k + 1)) (Nat.cast_nonneg _)

private theorem entropyRate_le_blockEntropy_ratio {C : Type*} [Fintype C]
    (μ : BlockFamily C) {n : ℕ} (hn : 1 ≤ n) :
    μ.entropyRate ≤ μ.blockEntropy n / (n : ℝ) := by
  let f : ℕ → ℝ := fun k =>
    μ.blockEntropy (k + 1) / ((k + 1 : ℕ) : ℝ)
  have hf_nonneg : ∀ k, 0 ≤ f k := by
    intro k
    exact div_nonneg (blockEntropy_nonneg μ (k + 1)) (Nat.cast_nonneg _)
  have hf_bdd : BddBelow (Set.range f) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact hf_nonneg k
  have hle := ciInf_le hf_bdd (n - 1)
  have hn_cancel : n - 1 + 1 = n := Nat.sub_add_cancel hn
  simpa only [BlockFamily.entropyRate, f, hn_cancel] using hle

/-- Shannon entropy is continuous on the finite simplex of laws indexed by
`Fin n → C`. This is the continuity input of the limsup identity. -/
theorem finiteLawEntropy_continuous {C : Type*} [Fintype C] (n : ℕ) :
    Continuous
      (fun p : (Fin n → C) → ℝ => finiteLawEntropy p) := by
  classical
  unfold finiteLawEntropy
  fun_prop

private noncomputable def empiricalEntropyRatio
    (t : ℕ → Bool) (n N : ℕ) : ℝ :=
  finiteLawEntropy (empiricalLaw t N n) / (n : ℝ)

private theorem finiteLawEntropy_le_card {D : Type*} [Fintype D]
    (p : D → ℝ) (h0 : ∀ d, 0 ≤ p d) :
    finiteLawEntropy p ≤ (Fintype.card D : ℝ) := by
  classical
  unfold finiteLawEntropy
  calc
    (∑ d : D, Real.negMulLog (p d)) ≤ ∑ _d : D, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro d _
      exact (Real.negMulLog_le_one_sub_self (h0 d)).trans
        (sub_le_self 1 (h0 d))
    _ = (Fintype.card D : ℝ) := by simp

private theorem empiricalEntropyRatio_nonneg
    (t : ℕ → Bool) {n : ℕ} (_hn : 1 ≤ n) (N : ℕ) :
    0 ≤ empiricalEntropyRatio t n N := by
  have hentropy : 0 ≤ finiteLawEntropy (empiricalLaw t N n) := by
    by_cases hN : N = 0
    · subst N
      have hzero : empiricalLaw t 0 n = fun _ => 0 := by
        funext w
        simp [empiricalLaw, wordCount]
      rw [hzero]
      simp [finiteLawEntropy]
    · exact finiteLawEntropy_nonneg
        (empiricalLaw t N n)
        (empiricalLaw_nonneg t N n)
        (empiricalLaw_sum_eq_one t (Nat.pos_of_ne_zero hN) n)
  exact div_nonneg hentropy (Nat.cast_nonneg n)

private theorem empiricalEntropyRatio_le_bound
    (t : ℕ → Bool) {n : ℕ} (hn : 1 ≤ n) (N : ℕ) :
    empiricalEntropyRatio t n N ≤
      (Fintype.card (Fin n → Bool) : ℝ) / (n : ℝ) := by
  have hnpos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one hn
  have hnReal : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hnpos
  apply (div_le_div_iff_of_pos_right hnReal).2
  exact finiteLawEntropy_le_card
    (empiricalLaw t N n) (empiricalLaw_nonneg t N n)

private theorem empiricalEntropyRatio_boundedAbove
    (t : ℕ → Bool) {n : ℕ} (hn : 1 ≤ n) :
    atTop.IsBoundedUnder (· ≤ ·) (empiricalEntropyRatio t n) := by
  apply isBoundedUnder_of_eventually_le
  exact Eventually.of_forall (empiricalEntropyRatio_le_bound t hn)

private theorem empiricalEntropyRatio_boundedBelow
    (t : ℕ → Bool) {n : ℕ} (hn : 1 ≤ n) :
    atTop.IsBoundedUnder (· ≥ ·) (empiricalEntropyRatio t n) := by
  apply isBoundedUnder_of_eventually_ge
  exact Eventually.of_forall (empiricalEntropyRatio_nonneg t hn)

private theorem neBot_atTop_inf_principal {S : Set ℕ}
    (hS : S.Infinite) :
    (atTop ⊓ Filter.principal S).NeBot := by
  rw [← Nat.cofinite_eq_atTop]
  exact hS.cofinite_inf_principal_neBot

private theorem tendsto_atTop_inf_principal_range
    {α : Type*} [TopologicalSpace α] {f : ℕ → α} {a : α}
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    (hlim : Tendsto (fun k => f (ψ k)) atTop (𝓝 a)) :
    Tendsto f (atTop ⊓ Filter.principal (Set.range ψ)) (𝓝 a) := by
  rw [Filter.tendsto_def]
  intro U hU
  have hcomp := hlim.eventually hU
  rcases eventually_atTop.1 hcomp with ⟨K, hK⟩
  have htail : Set.Ici (ψ K) ∈ atTop := Ici_mem_atTop (ψ K)
  have htail' : Set.Ici (ψ K) ∈ atTop ⊓ Filter.principal (Set.range ψ) :=
    mem_inf_of_left htail
  have hrange : Set.range ψ ∈ atTop ⊓ Filter.principal (Set.range ψ) :=
    mem_inf_of_right (Filter.mem_principal_self (Set.range ψ))
  refine Filter.mem_of_superset (Filter.inter_mem htail' hrange) ?_
  rintro N ⟨hN, hNr⟩
  rcases hNr with ⟨k, rfl⟩
  exact hK k ((hψ.le_iff_le).mp hN)

private theorem tendsto_empiricalEntropyRatio_of_profile
    {t : ℕ → Bool} {S : Set ℕ} {μ : BlockFamily Bool}
    (hμ : IsLimitProfile t S μ) (n : ℕ) :
    Tendsto (empiricalEntropyRatio t n)
      (atTop ⊓ Filter.principal S)
      (𝓝 (μ.blockEntropy n / (n : ℝ))) := by
  have hlaw : Tendsto (fun N : ℕ => empiricalLaw t N n)
      (atTop ⊓ Filter.principal S) (𝓝 (μ.law n)) :=
    tendsto_pi_nhds.2 (hμ.2 n)
  have hentropy : Tendsto
      (fun N : ℕ => finiteLawEntropy (empiricalLaw t N n))
      (atTop ⊓ Filter.principal S)
      (𝓝 (finiteLawEntropy (μ.law n))) :=
    ((finiteLawEntropy_continuous (C := Bool) n).tendsto (μ.law n)).comp hlaw
  change Tendsto (fun N : ℕ => finiteLawEntropy (empiricalLaw t N n) / (n : ℝ))
    (atTop ⊓ Filter.principal S) (𝓝 (finiteLawEntropy (μ.law n) / (n : ℝ)))
  exact hentropy.div_const _

private theorem exists_limsup_subsequence
    (t : ℕ → Bool) {n : ℕ} (hn : 1 ≤ n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k => empiricalEntropyRatio t n (φ k)) atTop
        (𝓝 (limsup (empiricalEntropyRatio t n) atTop)) := by
  let u : ℕ → ℝ := empiricalEntropyRatio t n
  have hupper : atTop.IsBoundedUnder (· ≤ ·) u := by
    simpa only [u] using empiricalEntropyRatio_boundedAbove t hn
  have hlower : atTop.IsBoundedUnder (· ≥ ·) u := by
    simpa only [u] using empiricalEntropyRatio_boundedBelow t hn
  have hcluster : MapClusterPt (limsup u atTop) atTop u := by
    change ClusterPt (Filter.limsSup (Filter.map u atTop))
      (Filter.map u atTop)
    exact ClusterPt.limsSup hlower.isCobounded_flip hupper
  obtain ⟨φ, hφ, hlim⟩ := hcluster.tendsto_subseq
  exact ⟨φ, hφ, hlim⟩

/-- For a fixed positive block length, the limsup empirical entropy per symbol is
attained by a limit profile and dominates the same block entropy of every limit profile.
This is the limsup/max identity behind the finite-block form of complete determinism. -/
theorem limsup_empiricalEntropyRatio_eq_max_limitProfile
    (t : ℕ → Bool) {n : ℕ} (hn : 1 ≤ n) :
    ∃ (S : Set ℕ) (μ : BlockFamily Bool),
      IsLimitProfile t S μ ∧
      limsup
          (fun N : ℕ =>
            finiteLawEntropy (empiricalLaw t N n) / (n : ℝ))
          atTop = μ.blockEntropy n / (n : ℝ) ∧
      ∀ (R : Set ℕ) (ν : BlockFamily Bool),
        IsLimitProfile t R ν →
          ν.blockEntropy n / (n : ℝ) ≤ μ.blockEntropy n / (n : ℝ) := by
  obtain ⟨φ, hφ, hφlim⟩ := exists_limsup_subsequence t hn
  have hrange : (Set.range φ).Infinite :=
    Set.infinite_range_of_injective hφ.injective
  obtain ⟨S, hSsub, μ, hμ⟩ :=
    exists_isLimitProfile_subset t (Set.range φ) hrange
  have hlimRange : Tendsto (empiricalEntropyRatio t n)
      (atTop ⊓ Filter.principal (Set.range φ))
      (𝓝 (limsup (empiricalEntropyRatio t n) atTop)) :=
    tendsto_atTop_inf_principal_range hφ hφlim
  have hlimS : Tendsto (empiricalEntropyRatio t n)
      (atTop ⊓ Filter.principal S)
      (𝓝 (limsup (empiricalEntropyRatio t n) atTop)) :=
    hlimRange.mono_left
      (inf_le_inf le_rfl (Filter.principal_mono.mpr hSsub))
  let : NeBot (atTop ⊓ Filter.principal S) :=
    neBot_atTop_inf_principal hμ.1
  have hprofileLimit := tendsto_empiricalEntropyRatio_of_profile hμ n
  have heqPrivate :
      limsup (empiricalEntropyRatio t n) atTop =
        μ.blockEntropy n / (n : ℝ) :=
    tendsto_nhds_unique hlimS hprofileLimit
  have heq :
      limsup
          (fun N : ℕ =>
            finiteLawEntropy (empiricalLaw t N n) / (n : ℝ))
          atTop = μ.blockEntropy n / (n : ℝ) := by
    exact heqPrivate
  refine ⟨S, μ, hμ, heq, ?_⟩
  intro R ν hν
  let : NeBot (atTop ⊓ Filter.principal R) :=
    neBot_atTop_inf_principal hν.1
  have hνlim := tendsto_empiricalEntropyRatio_of_profile hν n
  have hclusterRestricted :
      MapClusterPt (ν.blockEntropy n / (n : ℝ))
        (atTop ⊓ Filter.principal R) (empiricalEntropyRatio t n) :=
    hνlim.mapClusterPt
  have hclusterGlobal :
      MapClusterPt (ν.blockEntropy n / (n : ℝ))
        atTop (empiricalEntropyRatio t n) :=
    hclusterRestricted.mono inf_le_left
  have hle :
      ν.blockEntropy n / (n : ℝ) ≤
        limsup (empiricalEntropyRatio t n) atTop := by
    exact hclusterGlobal.clusterPt.le_limsSup
      (empiricalEntropyRatio_boundedAbove t hn)
  exact hle.trans_eq heqPrivate

private def factorialLength (k : ℕ) : ℕ :=
  Nat.factorial (k + 1)

private theorem factorialLength_pos (k : ℕ) :
    0 < factorialLength k :=
  Nat.factorial_pos _

private theorem factorialLength_one_le (k : ℕ) :
    1 ≤ factorialLength k :=
  factorialLength_pos k

private theorem factorialLength_dvd {j k : ℕ} (hjk : j ≤ k) :
    factorialLength j ∣ factorialLength k := by
  unfold factorialLength
  exact Nat.factorial_dvd_factorial (Nat.add_le_add_right hjk 1)

private theorem exists_uniform_profile_entropy_small
    (t : ℕ → Bool) (hCD : IsCompletelyDeterministic t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 1 ≤ n ∧
      ∀ (S : Set ℕ) (μ : BlockFamily Bool),
        IsLimitProfile t S μ → μ.blockEntropy n / (n : ℝ) < ε := by
  classical
  by_contra huniform
  have hbad : ∀ n : ℕ, 1 ≤ n →
      ∃ (S : Set ℕ) (μ : BlockFamily Bool),
        IsLimitProfile t S μ ∧ ε ≤ μ.blockEntropy n / (n : ℝ) := by
    intro n hn
    by_contra hnone
    apply huniform
    refine ⟨n, hn, ?_⟩
    intro S μ hμ
    by_contra hnot
    exact hnone ⟨S, μ, hμ, le_of_not_gt hnot⟩
  choose S μ hprofile hlarge using fun k =>
    hbad (factorialLength k) (factorialLength_one_le k)
  have hgoodEventually (k : ℕ) :
      ∀ᶠ N in atTop ⊓ Filter.principal (S k),
        ∀ j ∈ Finset.range (k + 1),
          ε / 2 < empiricalEntropyRatio t (factorialLength j) N := by
    rw [Filter.eventually_all_finset]
    intro j hj
    have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hratio :
        (μ k).blockEntropy (factorialLength k) /
            (factorialLength k : ℝ) ≤
          (μ k).blockEntropy (factorialLength j) /
            (factorialLength j : ℝ) :=
      blockEntropy_ratio_le_of_dvd (μ k)
        (factorialLength_pos j) (factorialLength_pos k)
        (factorialLength_dvd hjk)
    have htarget :
        ε / 2 < (μ k).blockEntropy (factorialLength j) /
          (factorialLength j : ℝ) := by
      have hεj := (hlarge k).trans hratio
      linarith
    exact (tendsto_empiricalEntropyRatio_of_profile
      (hprofile k) (factorialLength j)).eventually
        (Ioi_mem_nhds htarget)
  have hexistsCutoff (k B : ℕ) :
      ∃ N : ℕ, B ≤ N ∧ N ∈ S k ∧
        ∀ j ∈ Finset.range (k + 1),
          ε / 2 < empiricalEntropyRatio t (factorialLength j) N := by
    let : NeBot (atTop ⊓ Filter.principal (S k)) :=
      neBot_atTop_inf_principal (hprofile k).1
    have hge : ∀ᶠ N in atTop ⊓ Filter.principal (S k), B ≤ N :=
      mem_inf_of_left (eventually_ge_atTop B)
    have hmem : ∀ᶠ N in atTop ⊓ Filter.principal (S k), N ∈ S k :=
      mem_inf_of_right (Filter.mem_principal_self (S k))
    exact (hge.and (hmem.and (hgoodEventually k))).exists
  let pick : ℕ → ℕ → ℕ := fun k B =>
    Classical.choose (hexistsCutoff k B)
  have hpick (k B : ℕ) :
      B ≤ pick k B ∧ pick k B ∈ S k ∧
        ∀ j ∈ Finset.range (k + 1),
          ε / 2 < empiricalEntropyRatio t (factorialLength j) (pick k B) := by
    simpa only [pick] using Classical.choose_spec (hexistsCutoff k B)
  let cutoff : ℕ → ℕ := fun k =>
    Nat.rec (pick 0 1)
      (fun k previous => pick (k + 1) (previous + 1)) k
  have hcut_zero : cutoff 0 = pick 0 1 := by rfl
  have hcut_succ (k : ℕ) :
      cutoff (k + 1) = pick (k + 1) (cutoff k + 1) := by rfl
  have hcut_good : ∀ k : ℕ,
      ∀ j ∈ Finset.range (k + 1),
        ε / 2 < empiricalEntropyRatio t (factorialLength j) (cutoff k) := by
    intro k
    cases k with
    | zero =>
        rw [hcut_zero]
        exact (hpick 0 1).2.2
    | succ k =>
        rw [hcut_succ]
        exact (hpick (k + 1) (cutoff k + 1)).2.2
  have hcut_step (k : ℕ) : cutoff k < cutoff (k + 1) := by
    rw [hcut_succ]
    exact Nat.lt_of_succ_le (hpick (k + 1) (cutoff k + 1)).1
  have hcut_mono : StrictMono cutoff :=
    strictMono_nat_of_lt_succ hcut_step
  have hrange : (Set.range cutoff).Infinite :=
    Set.infinite_range_of_injective hcut_mono.injective
  obtain ⟨T, hTsub, ν, hν⟩ :=
    exists_isLimitProfile_subset t (Set.range cutoff) hrange
  have hfactorialLower (j : ℕ) :
      ε / 2 ≤ ν.blockEntropy (factorialLength j) /
        (factorialLength j : ℝ) := by
    let : NeBot (atTop ⊓ Filter.principal T) :=
      neBot_atTop_inf_principal hν.1
    have hlim := tendsto_empiricalEntropyRatio_of_profile hν (factorialLength j)
    have heventually :
        ∀ᶠ N in atTop ⊓ Filter.principal T,
          ε / 2 ≤ empiricalEntropyRatio t (factorialLength j) N := by
      have htail :
          ∀ᶠ N in atTop ⊓ Filter.principal T, cutoff j ≤ N :=
        mem_inf_of_left (eventually_ge_atTop (cutoff j))
      have hmem : ∀ᶠ N in atTop ⊓ Filter.principal T, N ∈ T :=
        mem_inf_of_right (Filter.mem_principal_self T)
      filter_upwards [htail, hmem] with N hN hNT
      rcases hTsub hNT with ⟨k, rfl⟩
      have hjk : j ≤ k := (hcut_mono.le_iff_le).mp hN
      exact (hcut_good k j
        (Finset.mem_range.2 (Nat.lt_succ_of_le hjk))).le
    exact ge_of_tendsto hlim heventually
  have hall (k : ℕ) :
      ε / 2 ≤ ν.blockEntropy (k + 1) / ((k + 1 : ℕ) : ℝ) := by
    have hdiv : k + 1 ∣ factorialLength k := by
      unfold factorialLength
      exact Nat.dvd_factorial (Nat.succ_pos k) le_rfl
    have hratio := blockEntropy_ratio_le_of_dvd ν
      (Nat.succ_pos k) (factorialLength_pos k) hdiv
    exact (hfactorialLower k).trans hratio
  have hrate : ε / 2 ≤ ν.entropyRate := by
    unfold BlockFamily.entropyRate
    exact le_ciInf hall
  have hzero := hCD T ν hν
  have hcontra : ε / 2 ≤ 0 := by
    simpa only [hzero] using hrate
  linarith

/-- Complete determinism is equivalent to the existence, for every positive tolerance,
of one positive block length whose limsup empirical entropy per symbol is below that
tolerance. -/
theorem completelyDeterministic_iff : CompletelyDeterministicIffStatement := by
  unfold CompletelyDeterministicIffStatement
  intro t
  constructor
  · intro hCD ε hε
    obtain ⟨n, hn, huniform⟩ :=
      exists_uniform_profile_entropy_small t hCD hε
    obtain ⟨S, μ, hμ, hmax, _⟩ :=
      limsup_empiricalEntropyRatio_eq_max_limitProfile t hn
    refine ⟨n, hn, ?_⟩
    rw [hmax]
    exact huniform S μ hμ
  · intro hfinite S μ hμ
    by_contra hne
    have hpos : 0 < μ.entropyRate :=
      lt_of_le_of_ne (entropyRate_nonneg μ) (Ne.symm hne)
    obtain ⟨n, hn, hlimsup⟩ := hfinite μ.entropyRate hpos
    obtain ⟨R, ν, hν, hmax, hgreat⟩ :=
      limsup_empiricalEntropyRatio_eq_max_limitProfile t hn
    have hratele := entropyRate_le_blockEntropy_ratio μ hn
    have hprofilele := hgreat S μ hμ
    have hstrict : μ.entropyRate < μ.entropyRate := calc
      μ.entropyRate ≤ μ.blockEntropy n / (n : ℝ) := hratele
      _ ≤ ν.blockEntropy n / (n : ℝ) := hprofilele
      _ = limsup
          (fun N : ℕ =>
            finiteLawEntropy (empiricalLaw t N n) / (n : ℝ)) atTop := hmax.symm
      _ < μ.entropyRate := hlimsup
    exact lt_irrefl _ hstrict

end

end Agafonov.Kamae1973
