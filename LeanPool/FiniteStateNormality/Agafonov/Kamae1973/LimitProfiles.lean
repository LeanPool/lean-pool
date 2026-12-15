/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.EmpiricalLaw
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Nth
public import Mathlib.Logic.Encodable.Pi
public import Mathlib.Topology.MetricSpace.PiNat
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.UnitInterval

/-!
# Limit profiles of finite block laws

Compactness of the countable product of unit intervals gives coordinatewise convergent
subsequences of finite block laws.  Applied to empirical laws along an infinite set of
cutoffs, this produces a stationary consistent limit profile on an infinite subset.
-/

@[expose] public section



namespace Agafonov

open Filter Topology
open scoped BigOperators

noncomputable section

private abbrev BlockCoordinate (C : Type*) := Σ n : ℕ, Fin n → C

private abbrev BlockCube (C : Type*) := BlockCoordinate C → unitInterval

/-- A finite sum of coordinatewise convergent real sequences converges to the sum of
its coordinate limits. -/
private theorem tendsto_fintype_sum {ι : Type*} [Fintype ι]
    {f : ℕ → ι → ℝ} {g : ι → ℝ}
    (h : ∀ i, Tendsto (fun k => f k i) atTop (nhds (g i))) :
    Tendsto (fun k => ∑ i, f k i) atTop (nhds (∑ i, g i)) := by
  simpa using
    (tendsto_finsetSum (Finset.univ : Finset ι) (fun i _ => h i))

/-- Every coordinate of a finite block probability law is at most one. -/
private theorem BlockFamily.law_le_one {C : Type*} [Fintype C]
    (μ : BlockFamily C) (n : ℕ) (w : Fin n → C) :
    μ.law n w ≤ 1 := by
  classical
  rw [← μ.normalized n]
  exact Finset.single_le_sum
    (fun v _ => μ.nonneg n v) (Finset.mem_univ w)

/-- A sequence of arrays indexed by all finite words, with every coordinate in the unit
interval, has a single strictly increasing subsequence converging at every coordinate. -/
private theorem exists_coordinatewise_subseq {C : Type*} [Finite C]
    (a : ℕ → (n : ℕ) → (Fin n → C) → ℝ)
    (ha : ∀ k n w, a k n w ∈ Set.Icc (0 : ℝ) 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ q : (n : ℕ) → (Fin n → C) → ℝ,
        (∀ n w, q n w ∈ Set.Icc (0 : ℝ) 1) ∧
        ∀ n w, Tendsto (fun k => a (φ k) n w) atTop (nhds (q n w)) := by
  classical
  let := Fintype.ofFinite C
  let : Encodable C := Fintype.toEncodable C
  let u : ℕ → BlockCube C := fun k z => ⟨a k z.1 z.2, ha k z.1 z.2⟩
  have hcompact : IsCompact (Set.univ : Set (BlockCube C)) := isCompact_univ
  let : MetricSpace (BlockCube C) := PiCountable.metricSpace
  obtain ⟨v, _hv_mem, φ, hφ, hv⟩ :=
    hcompact.tendsto_subseq (x := u) (fun k => Set.mem_univ (u k))
  refine ⟨φ, hφ, fun n w => (v ⟨n, w⟩ : ℝ), ?_, ?_⟩
  · intro n w
    exact (v ⟨n, w⟩).property
  · intro n w
    have hvcoord :
        Tendsto (fun k => u (φ k) ⟨n, w⟩) atTop (nhds (v ⟨n, w⟩)) := by
      have h := (tendsto_pi_nhds.1 hv) ⟨n, w⟩
      simpa [Function.comp_apply] using h
    have hval := (continuous_subtype_val.tendsto (v ⟨n, w⟩)).comp hvcoord
    change Tendsto (Subtype.val ∘ fun k => u (φ k) ⟨n, w⟩) atTop
      (nhds (v ⟨n, w⟩ : ℝ))
    exact hval

/-- Convergence along a strictly increasing enumeration is the same convergence on the
filter obtained by restricting `atTop` to the range of that enumeration. -/
private theorem tendsto_atTop_inf_principal_range
    {α : Type*} [TopologicalSpace α] {f : ℕ → α} {a : α} {ψ : ℕ → ℕ}
    (hψ : StrictMono ψ)
    (hlim : Tendsto (fun k => f (ψ k)) atTop (nhds a)) :
    Tendsto f (atTop ⊓ Filter.principal (Set.range ψ)) (nhds a) := by
  rw [Filter.tendsto_def]
  intro U hU
  have hcomp := hlim.eventually hU
  rcases (eventually_atTop.1 hcomp) with ⟨K, hK⟩
  have htail : Set.Ici (ψ K) ∈ atTop := Ici_mem_atTop (ψ K)
  have htail' : Set.Ici (ψ K) ∈ atTop ⊓ Filter.principal (Set.range ψ) :=
    mem_inf_of_left htail
  have hrange : Set.range ψ ∈ atTop ⊓ Filter.principal (Set.range ψ) :=
    mem_inf_of_right (Filter.mem_principal_self (Set.range ψ))
  refine Filter.mem_of_superset (Filter.inter_mem htail' hrange) ?_
  rintro N ⟨hN, hNr⟩
  rcases hNr with ⟨k, rfl⟩
  exact hK k ((hψ.le_iff_le).mp hN)

/-- At a positive cutoff, every empirical block mass is at most one. -/
private theorem empiricalLaw_le_one_of_pos {C : Type*} [Finite C] [DecidableEq C]
    (x : ℕ → C) {N : ℕ} (hN : 0 < N) (n : ℕ) (w : Fin n → C) :
    empiricalLaw x N n w ≤ 1 := by
  classical
  let := Fintype.ofFinite C
  rw [← empiricalLaw_sum_eq_one x hN n]
  exact Finset.single_le_sum
    (fun v _ => empiricalLaw_nonneg x N n v) (Finset.mem_univ w)

/-- Every sequence of finite block families has a subsequence converging at every block
coordinate to another finite block family. -/
theorem BlockFamily.exists_subseq_tendsto {C : Type*} [Fintype C] (ν : ℕ → BlockFamily C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ μ : BlockFamily C,
      ∀ (n : ℕ) (w : Fin n → C),
        Filter.Tendsto (fun k => (ν (φ k)).law n w) Filter.atTop
          (nhds (μ.law n w)) := by
  classical
  obtain ⟨φ, hφ, q, hq, hlim⟩ :=
    exists_coordinatewise_subseq
      (fun k n w => (ν k).law n w)
      (fun k n w => ⟨(ν k).nonneg n w, (ν k).law_le_one n w⟩)
  let μ : BlockFamily C :=
    { law := q
      nonneg := fun n w => (hq n w).1
      normalized := by
        intro n
        have hsum :
            Tendsto (fun k => ∑ w, (ν (φ k)).law n w) atTop
              (nhds (∑ w, q n w)) :=
          tendsto_fintype_sum (fun w => hlim n w)
        have hone :
            Tendsto (fun k => ∑ w, (ν (φ k)).law n w) atTop
              (nhds (1 : ℝ)) := by
          have heq :
              (fun k => ∑ w, (ν (φ k)).law n w) = fun _ : ℕ => (1 : ℝ) := by
            funext k
            exact (ν (φ k)).normalized n
          rw [heq]
          exact tendsto_const_nhds
        exact tendsto_nhds_unique hsum hone
      prefix_consistent := by
        intro n w
        have hleft :
            Tendsto (fun k => ∑ c, (ν (φ k)).law (n + 1) (Fin.snoc w c)) atTop
              (nhds (∑ c, q (n + 1) (Fin.snoc w c))) :=
          tendsto_fintype_sum (fun c => hlim (n + 1) (Fin.snoc w c))
        have hsame :
            Tendsto (fun k => ∑ c, (ν (φ k)).law (n + 1) (Fin.snoc w c)) atTop
              (nhds (q n w)) := by
          have heq :
              (fun k => ∑ c, (ν (φ k)).law (n + 1) (Fin.snoc w c)) =
                fun k => (ν (φ k)).law n w := by
            funext k
            exact (ν (φ k)).prefix_consistent n w
          rw [heq]
          exact hlim n w
        exact tendsto_nhds_unique hleft hsame
      shift_invariant := by
        intro n w
        have hleft :
            Tendsto (fun k => ∑ c, (ν (φ k)).law (n + 1) (Fin.cons c w)) atTop
              (nhds (∑ c, q (n + 1) (Fin.cons c w))) :=
          tendsto_fintype_sum (fun c => hlim (n + 1) (Fin.cons c w))
        have hsame :
            Tendsto (fun k => ∑ c, (ν (φ k)).law (n + 1) (Fin.cons c w)) atTop
              (nhds (q n w)) := by
          have heq :
              (fun k => ∑ c, (ν (φ k)).law (n + 1) (Fin.cons c w)) =
                fun k => (ν (φ k)).law n w := by
            funext k
            exact (ν (φ k)).shift_invariant n w
          rw [heq]
          exact hlim n w
        exact tendsto_nhds_unique hleft hsame }
  refine ⟨φ, hφ, μ, ?_⟩
  intro n w
  change Tendsto (fun k => (ν (φ k)).law n w) atTop (nhds (q n w))
  exact hlim n w

/-- Every infinite set of cutoffs has an infinite subset along which the empirical block
laws converge to a stationary consistent block family. -/
theorem exists_isLimitProfile_subset {C : Type*} [Fintype C] [DecidableEq C]
    (x : ℕ → C) (S : Set ℕ) (hS : S.Infinite) :
    ∃ S' : Set ℕ, S' ⊆ S ∧ ∃ μ : BlockFamily C, IsLimitProfile x S' μ := by
  classical
  have hset : {N : ℕ | N ∈ S}.Infinite := by simpa using hS
  let enum : ℕ → ℕ := Nat.nth (fun N => N ∈ S)
  have henum_mono : StrictMono enum := Nat.nth_strictMono hset
  have henum_mem (k : ℕ) : enum k ∈ S := by
    dsimp [enum]
    exact Nat.nth_mem_of_infinite hset k
  let cut : ℕ → ℕ := fun k => enum (k + 1)
  have hcut_mono : StrictMono cut := by
    intro a b hab
    exact henum_mono (Nat.add_lt_add_right hab 1)
  have hcut_mem (k : ℕ) : cut k ∈ S := henum_mem (k + 1)
  have hcut_pos (k : ℕ) : 0 < cut k := by
    dsimp [cut]
    exact (Nat.zero_le (enum 0)).trans_lt (henum_mono (Nat.succ_pos k))
  obtain ⟨φ, hφ, q, hq, hraw⟩ :=
    exists_coordinatewise_subseq
      (fun k n w => empiricalLaw x (cut k) n w)
      (fun k n w =>
        ⟨empiricalLaw_nonneg x (cut k) n w,
          empiricalLaw_le_one_of_pos x (hcut_pos k) n w⟩)
  let ψ : ℕ → ℕ := cut ∘ φ
  have hψ_mono : StrictMono ψ := hcut_mono.comp hφ
  have hψ_mem (k : ℕ) : ψ k ∈ S := hcut_mem (φ k)
  have hψ_pos (k : ℕ) : 0 < ψ k := hcut_pos (φ k)
  have hlim (n : ℕ) (w : Fin n → C) :
      Tendsto (fun k => empiricalLaw x (ψ k) n w) atTop (nhds (q n w)) := by
    simpa [ψ, Function.comp_apply] using hraw n w
  let μ : BlockFamily C :=
    { law := q
      nonneg := fun n w => (hq n w).1
      normalized := by
        intro n
        have hsum :
            Tendsto (fun k => ∑ w, empiricalLaw x (ψ k) n w) atTop
              (nhds (∑ w, q n w)) :=
          tendsto_fintype_sum (fun w => hlim n w)
        have hone :
            Tendsto (fun k => ∑ w, empiricalLaw x (ψ k) n w) atTop
              (nhds (1 : ℝ)) := by
          have heq :
              (fun k => ∑ w, empiricalLaw x (ψ k) n w) = fun _ : ℕ => (1 : ℝ) := by
            funext k
            exact empiricalLaw_sum_eq_one x (hψ_pos k) n
          rw [heq]
          exact tendsto_const_nhds
        exact tendsto_nhds_unique hsum hone
      prefix_consistent := by
        intro n w
        have hleft :
            Tendsto
              (fun k => ∑ c, empiricalLaw x (ψ k) (n + 1) (Fin.snoc w c)) atTop
              (nhds (∑ c, q (n + 1) (Fin.snoc w c))) :=
          tendsto_fintype_sum (fun c => hlim (n + 1) (Fin.snoc w c))
        have hsame :
            Tendsto
              (fun k => ∑ c, empiricalLaw x (ψ k) (n + 1) (Fin.snoc w c)) atTop
              (nhds (q n w)) := by
          have heq :
              (fun k => ∑ c, empiricalLaw x (ψ k) (n + 1) (Fin.snoc w c)) =
                fun k => empiricalLaw x (ψ k) n w := by
            funext k
            exact empiricalLaw_prefix_consistent x (ψ k) n w
          rw [heq]
          exact hlim n w
        exact tendsto_nhds_unique hleft hsame
      shift_invariant := by
        intro n w
        have hleft :
            Tendsto
              (fun k => ∑ c, empiricalLaw x (ψ k) (n + 1) (Fin.cons c w)) atTop
              (nhds (∑ c, q (n + 1) (Fin.cons c w))) :=
          tendsto_fintype_sum (fun c => hlim (n + 1) (Fin.cons c w))
        have hdiff := hleft.sub (hlim n w)
        have hrecip :
            Tendsto (fun k => (1 : ℝ) / (ψ k : ℝ)) atTop (nhds 0) :=
          tendsto_one_div_atTop_nhds_zero_nat.comp hψ_mono.tendsto_atTop
        have habs :
            Tendsto
              (fun k =>
                |(∑ c, empiricalLaw x (ψ k) (n + 1) (Fin.cons c w)) -
                  empiricalLaw x (ψ k) n w|)
              atTop (nhds 0) := by
          exact squeeze_zero (fun _ => abs_nonneg _)
            (fun k => empiricalLaw_shift_error x (hψ_pos k) n w) hrecip
        have hzero :
            Tendsto
              (fun k =>
                (∑ c, empiricalLaw x (ψ k) (n + 1) (Fin.cons c w)) -
                  empiricalLaw x (ψ k) n w)
              atTop (nhds 0) := by
          apply (tendsto_zero_iff_abs_tendsto_zero _).2
          change Tendsto
            (fun k =>
              |(∑ c, empiricalLaw x (ψ k) (n + 1) (Fin.cons c w)) -
                empiricalLaw x (ψ k) n w|)
            atTop (nhds 0)
          exact habs
        have heq : (∑ c, q (n + 1) (Fin.cons c w)) - q n w = 0 :=
          tendsto_nhds_unique hdiff hzero
        exact sub_eq_zero.mp heq }
  refine ⟨Set.range ψ, ?_, μ, ?_⟩
  · rintro N ⟨k, rfl⟩
    exact hψ_mem k
  · refine ⟨Set.infinite_range_of_injective hψ_mono.injective, ?_⟩
    intro n w
    change Tendsto (fun N => empiricalLaw x N n w)
      (atTop ⊓ Filter.principal (Set.range ψ)) (nhds (q n w))
    exact tendsto_atTop_inf_principal_range hψ_mono (hlim n w)

/-- Restricting a limit profile to an infinite subset preserves every coordinate limit. -/
theorem isLimitProfile_of_subset {C : Type*} [Fintype C] [DecidableEq C]
    (x : ℕ → C) {S S' : Set ℕ} (μ : BlockFamily C)
    (h : IsLimitProfile x S μ) (hsub : S' ⊆ S) (hS' : S'.Infinite) :
    IsLimitProfile x S' μ := by
  refine ⟨hS', ?_⟩
  intro n w
  exact (h.2 n w).mono_left
    (inf_le_inf le_rfl (Filter.principal_mono.mpr hsub))

end

end Agafonov
