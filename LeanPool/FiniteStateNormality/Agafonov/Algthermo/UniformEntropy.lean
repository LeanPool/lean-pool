/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
public import Mathlib.Basic.Real.Basic
public import LeanPool.FiniteStateNormality.Agafonov.Algthermo.EnvelopeOrder

/-! # A uniform block test from the profile entropy bound
This construction supports the Lutz–Nandakumar–Pulari entropy formulas
in Theorem 5.1, as used in §3 of *Partition functions of finite-state
energies and loss of normality*.
-/

@[expose] public section



namespace Agafonov.Algthermo
open Filter Topology

/-- Compactness at all block lengths and divisibility monotonicity turn a
strict entropy-rate ceiling on every profile into one eventually small
empirical block ratio. -/
theorem eventually_small_block_ratio {P : Type*}
    (E : ℕ → ℕ → ℝ) (B : P → ℕ → ℝ) (prof : Set ℕ → P → Prop)
    (extract : ∀ S : Set ℕ, S.Infinite →
      ∃ T, T ⊆ S ∧ ∃ p, prof T p)
    (infset : ∀ T p, prof T p → T.Infinite)
    (converges : ∀ T p, prof T p → ∀ m,
      Tendsto (E m) (atTop ⊓ Filter.principal T) (𝓝 (B p m)))
    (divides : ∀ p j k, 0 < j → 0 < k → j ∣ k → B p k ≤ B p j)
    {cap low high : ℝ} (hcl : cap < low) (hlh : low < high)
    (rates : ∀ T p, prof T p → (⨅ j : ℕ, B p (j+1)) ≤ cap) :
    ∃ m : ℕ, 0 < m ∧ ∀ᶠ N : ℕ in atTop, E m N < high := by
  classical
  by_cases existsSmall : ∃ m : ℕ, 0 < m ∧ ∀ᶠ N : ℕ in atTop, E m N < high
  · exact existsSmall
  · exfalso
    let K := fun k : ℕ => Nat.factorial (k+1)
    have Kpos (k : ℕ) : 0 < K k := Nat.factorial_pos _
    have largeProfile (k : ℕ) : ∃ T p, prof T p ∧ high ≤ B p (K k) := by
      let S : Set ℕ := {N | high ≤ E (K k) N}
      have SI : S.Infinite := by
        apply Set.not_finite.mp
        intro sf
        apply existsSmall
        refine ⟨K k,Kpos k,?_⟩
        have hl : ∀ᶠ N : ℕ in atTop, N ∉ S := by
          rw [← Nat.cofinite_eq_atTop]
          apply Filter.mem_cofinite.mpr
          change (Sᶜ)ᶜ.Finite
          simpa only [compl_compl] using sf
        exact hl.mono (fun N h => lt_of_not_ge h)
      obtain ⟨T, sub, p, hp⟩ := extract S SI
      let : NeBot (atTop ⊓ Filter.principal T) :=
        Nat.cofinite_eq_atTop ▸ (infset T p hp).cofinite_inf_principal_neBot
      have hm : ∀ᶠ N : ℕ in atTop ⊓ Filter.principal T, N ∈ T :=
        mem_inf_of_right (Filter.mem_principal_self T)
      exact ⟨T,p,hp,ge_of_tendsto (converges T p hp (K k)) (hm.mono (fun _ h => sub h))⟩
    have cofinal (k L : ℕ) : ∃ N, L ≤ N ∧ ∀ j ≤ k, low ≤ E (K j) N := by
      obtain ⟨T,p,hp, hh⟩ := largeProfile k
      let : NeBot (atTop ⊓ Filter.principal T) :=
        Nat.cofinite_eq_atTop ▸ (infset T p hp).cofinite_inf_principal_neBot
      have hgood : ∀ᶠ N : ℕ in atTop ⊓ Filter.principal T,
          ∀ j ∈ Finset.range (k+1), low < E (K j) N := by
        rw [Filter.eventually_all_finset]
        intro j hj
        have hdiv : K j ∣ K k := Nat.factorial_dvd_factorial
          (Finset.mem_range.mp hj)
        exact (converges T p hp (K j)).eventually (Ioi_mem_nhds
          (hlh.trans_le (hh.trans (divides p _ _ (Kpos j) (Kpos k) hdiv))))
      have ht : ∀ᶠ N : ℕ in atTop ⊓ Filter.principal T, L ≤ N :=
        mem_inf_of_left (eventually_ge_atTop L)
      obtain ⟨N,hN,hG⟩ := (ht.and hgood).exists
      exact ⟨N,hN,fun j hj => (hG j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).le⟩
    obtain ⟨c, hc, good⟩ := exists_increasing_cutoffs (Good := fun j N => low ≤ E (K j) N) cofinal
    obtain ⟨T, sub, p, hp⟩ := extract (Set.range c) (Set.infinite_range_of_injective hc.injective)
    let : NeBot (atTop ⊓ Filter.principal T) :=
      Nat.cofinite_eq_atTop ▸ (infset T p hp).cofinite_inf_principal_neBot
    have hK (j : ℕ) : low ≤ B p (K j) := by
      have hm : ∀ᶠ N : ℕ in atTop ⊓ Filter.principal T, N ∈ T :=
        mem_inf_of_right (Filter.mem_principal_self T)
      have htail : ∀ᶠ N : ℕ in atTop ⊓ Filter.principal T, c j ≤ N :=
        mem_inf_of_left (eventually_ge_atTop (c j))
      apply ge_of_tendsto (converges T p hp (K j))
      filter_upwards [hm,htail] with N hN ht
      obtain ⟨k,rfl⟩ := sub hN
      exact good j k (hc.le_iff_le.mp ht)
    have hrate : low ≤ ⨅ j : ℕ, B p (j+1) := by
      apply le_ciInf
      intro j
      exact (hK j).trans (divides p _ _ (Nat.succ_pos j) (Kpos j)
        (Nat.dvd_factorial (Nat.succ_pos j) le_rfl))
    exact (not_le_of_gt hcl) (hrate.trans (rates T p hp))

end Agafonov.Algthermo
