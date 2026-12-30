/-
Copyright (c) 2026 danil179. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: danil179
-/
module

public import Mathlib.GroupTheory.Perm.Centralizer
public import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Bound
public import LeanPool.GraphCounting.GraphCount

/-!
# Tier 2: grouping the Burnside sum by cycle type

We identify the period-based cycle multiplicities `cycleMult σ` of `Bridge.lean` with Mathlib's
cycle type (`Equiv.Perm.partition`), and use Mathlib's count of permutations of a given cycle
type (`Equiv.Perm.card_of_cycleType_mul_eq`) to obtain the Redfield–Pólya partition formula

  `numGraphs α = ∑_{λ ⊢ |α|} 2^{c(λ)} / z_λ`,   `z_λ = ∏_k k^{m_k} · m_k!`,

which is the starting point of Theorem 1.1 and of the Section 4 algorithm of the Gemini document.
-/

@[expose] public section

open Finset Function Equiv
open scoped Nat

namespace GraphProof

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ### Periods versus Mathlib's cycle factors -/

/-- The period of a moved point is the size of its cycle. -/
theorem per_eq_card_cycleOf (σ : Perm α) {x : α} (hx : x ∈ σ.supportFinset) :
    per σ x = #(σ.cycleOf x).supportFinset := by
  have hcyc := σ.isCycleOn_supportFinset_cycleOf x
  have hmem : x ∈ (σ.cycleOf x).supportFinset :=
    Perm.mem_supportFinset_cycleOf_iff.mpr ⟨Perm.SameCycle.refl σ x, hx⟩
  apply Nat.dvd_antisymm
  · exact (pow_apply_eq_self_iff σ x _).mp ((hcyc.pow_apply_eq hmem).mpr dvd_rfl)
  · exact (hcyc.pow_apply_eq hmem).mp ((pow_apply_eq_self_iff σ x _).mpr dvd_rfl)

omit [Fintype α] [DecidableEq α] in
theorem per_eq_one_iff (σ : Perm α) (x : α) : per σ x = 1 ↔ σ x = x := by
  rw [per, minimalPeriod_eq_one_iff_isFixedPt]
  rfl

/-- For `k ≥ 2`, the points on `k`-cycles number `k` times the count of `k` in the cycle type. -/
theorem ptsOn_eq_mul_count (σ : Perm α) {k : ℕ} (hk : 2 ≤ k) :
    ptsOn σ k = k * σ.cycleType.count k := by
  set T := σ.cycleFactorsFinset.filter (fun c => #c.supportFinset = k) with hT
  have hcount : σ.cycleType.count k = #T := by
    rw [Perm.cycleType_def, Multiset.count_map, Finset.card_def, hT, Finset.filter_val]
    congr 1
    exact Multiset.filter_congr (fun c _ => eq_comm)
  have H : ∀ x ∈ univ.filter (fun u => per σ u = k), σ.cycleOf x ∈ T := by
    intro x hx
    rw [mem_filter] at hx
    have hxs : x ∈ σ.supportFinset := by
      rw [Perm.mem_supportFinset_iff]
      intro h
      have := (per_eq_one_iff σ x).mpr h
      omega
    rw [hT, mem_filter]
    exact ⟨Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hxs,
      by rw [← per_eq_card_cycleOf σ hxs]; exact hx.2⟩
  rw [ptsOn, card_eq_sum_card_fiberwise H, hcount, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun c hc => ?_
  rw [hT, mem_filter] at hc
  have hfib : (univ.filter (fun u => per σ u = k)).filter (fun x => σ.cycleOf x = c) =
      c.supportFinset := by
    ext x
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨-, rfl⟩
      have hxs : x ∈ σ.supportFinset := Perm.cycleOf_mem_cycleFactorsFinset_iff.mp hc.1
      exact Perm.mem_supportFinset_cycleOf_iff.mpr ⟨Perm.SameCycle.refl σ x, hxs⟩
    · intro hx
      have hcx := Perm.cycle_is_cycleOf hx hc.1
      have hxs : x ∈ σ.supportFinset := by
        rw [← Perm.cycleOf_mem_cycleFactorsFinset_iff, ← hcx]
        exact hc.1
      refine ⟨?_, hcx.symm⟩
      rw [per_eq_card_cycleOf σ hxs, ← hcx]
      exact hc.2
  rw [hfib, hc.2]

/-- Points of period `1` are the fixed points. -/
theorem ptsOn_one (σ : Perm α) : ptsOn σ 1 = Fintype.card α - #σ.supportFinset := by
  have h : univ.filter (fun u => per σ u = 1) = (σ.supportFinset)ᶜ := by
    ext x
    simp [per_eq_one_iff, Perm.mem_supportFinset_iff]
  rw [ptsOn, h, card_compl]

/-- `cycleMult σ k` is the number of parts equal to `k` in Mathlib's `σ.partition`. -/
theorem cycleMult_eq_count (σ : Perm α) (k : ℕ) :
    cycleMult σ k = σ.partition.parts.count k := by
  rw [Perm.parts_partition, Multiset.count_add, Multiset.count_replicate]
  by_cases h2 : 2 ≤ k
  · rw [cycleMult, ptsOn_eq_mul_count σ h2, Nat.mul_div_cancel_left _ (by omega),
      ite_eq_right (by omega), add_zero]
  · have hnot : σ.cycleType.count k = 0 :=
      Multiset.count_eq_zero.mpr (fun h => h2 (Perm.two_le_of_mem_cycleType h))
    rw [hnot, zero_add]
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · simp [cycleMult]
    · simp [cycleMult, ptsOn_one]

/-! ### Grouping by partition -/

/-- `n! · g_n = ∑_{λ ⊢ n} #{σ : type λ} · 2^{c(λ)}`. -/
theorem numGraphs_mul_factorial_partition :
    numGraphs α * (Fintype.card α)! =
      ∑ p : (Fintype.card α).Partition,
        #(univ.filter (fun σ : Perm α => σ.partition = p)) *
          2 ^ cClassical (Fintype.card α) (fun k => p.parts.count k) := by
  rw [numGraphs_mul_factorial]
  have hm : ∀ σ : Perm α, cycleMult σ = fun k => σ.partition.parts.count k :=
    fun σ => funext (cycleMult_eq_count σ)
  simp_rw [hm]
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := Perm.partition)
    (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_congr rfl (g := fun _ => 2 ^ cClassical (Fintype.card α) (fun k => p.parts.count k))
    (fun σ hσ => by rw [(mem_filter.mp hσ).2]), sum_const, smul_eq_mul]

/-! ### Counting permutations of a given type -/

/-- `z_λ = ∏_k k^{m_k} · m_k!`, the centralizer order of a permutation of type `λ`. -/
def zPart {n : ℕ} (p : n.Partition) : ℕ :=
  ∏ k ∈ range (n + 1), k ^ p.parts.count k * (p.parts.count k)!

/-- The parts `≥ 2` of `λ`, plus `n − (their sum)` ones. -/
theorem parts_eq_filter_add_replicate {n : ℕ} (p : n.Partition) :
    p.parts = p.parts.filter (2 ≤ ·) +
      Multiset.replicate (n - (p.parts.filter (2 ≤ ·)).sum) 1 := by
  have hone : p.parts.filter (fun a => ¬ 2 ≤ a) =
      Multiset.replicate (Multiset.card (p.parts.filter (fun a => ¬ 2 ≤ a))) 1 := by
    rw [Multiset.eq_replicate]
    refine ⟨rfl, fun b hb => ?_⟩
    rw [Multiset.mem_filter] at hb
    have := p.parts_pos hb.1
    omega
  have hsplit := Multiset.filter_add_not (fun a => 2 ≤ a) p.parts
  have hsum : (p.parts.filter (2 ≤ ·)).sum +
      Multiset.card (p.parts.filter (fun a => ¬ 2 ≤ a)) = n := by
    have h := p.parts_sum
    rw [← hsplit, Multiset.sum_add, hone, Multiset.sum_replicate, smul_eq_mul, mul_one] at h
    exact h
  conv_lhs => rw [← hsplit]
  rw [hone]
  congr 2
  omega

/-- A permutation has type `λ` iff its cycle type is the parts `≥ 2` of `λ`. -/
theorem partition_eq_iff_cycleType (σ : Perm α) (p : (Fintype.card α).Partition) :
    σ.partition = p ↔ σ.cycleType = p.parts.filter (2 ≤ ·) := by
  constructor
  · rintro rfl
    exact Perm.filter_parts_partition_eq_cycleType.symm
  · intro h
    apply Nat.Partition.ext
    rw [Perm.parts_partition, ← Perm.sum_cycleType, h]
    exact (parts_eq_filter_add_replicate p).symm

/-- `z_λ = (n − s)! · ∏(parts ≥ 2) · ∏_{a} (count a)!`, Mathlib's normalisation. -/
theorem zPart_eq {n : ℕ} (p : n.Partition) :
    zPart p = (n - (p.parts.filter (2 ≤ ·)).sum)! * (p.parts.filter (2 ≤ ·)).prod *
      ∏ a ∈ (p.parts.filter (2 ≤ ·)).toFinset, ((p.parts.filter (2 ≤ ·)).count a)! := by
  set m := p.parts.filter (2 ≤ ·) with hm
  set r := n - m.sum with hr
  have hp := parts_eq_filter_add_replicate p
  rw [← hm, ← hr] at hp
  have hcount : ∀ k, p.parts.count k = m.count k + if k = 1 then r else 0 := by
    intro k
    rw [hp, Multiset.count_add, Multiset.count_replicate]
    congr 1
    by_cases h : k = 1 <;> simp [h, eq_comm]
  have hm2 : ∀ a ∈ m, 2 ≤ a := fun a ha => (Multiset.mem_filter.mp ha).2
  have hmle : ∀ a ∈ m, a ≤ n := fun a ha => p.le_of_mem_parts (Multiset.mem_filter.mp ha).1
  have hsub : m.toFinset ⊆ (range (n + 2)).erase 1 := by
    intro a ha
    rw [Multiset.mem_toFinset] at ha
    have := hm2 a ha
    have := hmle a ha
    simp only [mem_erase, mem_range]
    omega
  have h1mem : 1 ∈ range (n + 2) := by
    rw [mem_range]
    omega
  have hext : zPart p = ∏ k ∈ range (n + 2), k ^ p.parts.count k * (p.parts.count k)! := by
    rw [zPart, prod_range_succ _ (n + 1)]
    have h0 : p.parts.count (n + 1) = 0 :=
      Multiset.count_eq_zero.mpr (fun h => by have := p.le_of_mem_parts h; omega)
    rw [h0, pow_zero, Nat.factorial_zero, mul_one, mul_one]
  -- the k = 1 factor is r!, the others are k^{count k m} (count k m)!
  rw [hext, ← mul_prod_erase _ _ h1mem]
  have hfac1 : (1 : ℕ) ^ p.parts.count 1 * (p.parts.count 1)! = r ! := by
    rw [one_pow, one_mul, hcount 1, ite_eq_left rfl,
      Multiset.count_eq_zero.mpr (fun h => by have := hm2 1 h; omega), zero_add]
  rw [hfac1, mul_assoc]
  congr 1
  have hrest : ∀ k ∈ (range (n + 2)).erase 1,
      k ^ p.parts.count k * (p.parts.count k)! = k ^ m.count k * (m.count k)! := by
    intro k hk
    rw [hcount k, ite_eq_right (mem_erase.mp hk).1, add_zero]
  rw [prod_congr rfl hrest, prod_mul_distrib]
  congr 1
  · rw [Finset.prod_multiset_count m]
    symm
    apply prod_subset hsub
    intro k _ hk
    rw [Multiset.mem_toFinset, ← Multiset.count_eq_zero] at hk
    rw [hk, pow_zero]
  · symm
    apply prod_subset hsub
    intro k _ hk
    rw [Multiset.mem_toFinset, ← Multiset.count_eq_zero] at hk
    rw [hk, Nat.factorial_zero]

/-- **There are exactly `n!/z_λ` permutations of type `λ`.** -/
theorem card_partition_mul_zPart (p : (Fintype.card α).Partition) :
    #(univ.filter (fun σ : Perm α => σ.partition = p)) * zPart p = (Fintype.card α)! := by
  have hset : univ.filter (fun σ : Perm α => σ.partition = p) =
      univ.filter (fun σ : Perm α => σ.cycleType = p.parts.filter (2 ≤ ·)) := by
    ext σ
    simp only [mem_filter, mem_univ, true_and, partition_eq_iff_cycleType]
  have hcond : (p.parts.filter (2 ≤ ·)).sum ≤ Fintype.card α ∧
      ∀ a ∈ p.parts.filter (2 ≤ ·), 2 ≤ a := by
    refine ⟨?_, fun a ha => (Multiset.mem_filter.mp ha).2⟩
    have := congrArg Multiset.sum (parts_eq_filter_add_replicate p)
    rw [p.parts_sum, Multiset.sum_add] at this
    omega
  have h := Perm.card_of_cycleType_mul_eq (α := α) (p.parts.filter (2 ≤ ·))
  rw [ite_eq_left hcond] at h
  rw [hset, zPart_eq, ← h]

/-! ### The Redfield–Pólya partition formula -/

omit [DecidableEq α] in
/-- **`g_n = ∑_{λ ⊢ n} 2^{c(λ)} / z_λ`**: the number of simple graphs on `α` up to isomorphism. -/
theorem numGraphs_eq_sum_partitions :
    (numGraphs α : ℚ) = ∑ p : (Fintype.card α).Partition,
      (2 : ℚ) ^ cClassical (Fintype.card α) (fun k => p.parts.count k) / zPart p := by
  classical
  have hfact : ((Fintype.card α)! : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hmain := congrArg (Nat.cast : ℕ → ℚ) (numGraphs_mul_factorial_partition (α := α))
  push_cast at hmain
  apply mul_right_cancel₀ hfact
  rw [hmain, sum_mul]
  refine sum_congr rfl fun p _ => ?_
  have hc := congrArg (Nat.cast : ℕ → ℚ) (card_partition_mul_zPart (α := α) p)
  push_cast at hc
  have hz : (zPart p : ℚ) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hc
    exact hfact hc.symm
  rw [← hc]
  field_simp

/-- The same formula for `n` labelled vertices. -/
theorem numGraphs_fin_eq_sum_partitions (n : ℕ) :
    (numGraphs (Fin n) : ℚ) = ∑ p : n.Partition,
      (2 : ℚ) ^ cClassical n (fun k => p.parts.count k) / zPart p := by
  have h := numGraphs_eq_sum_partitions (α := Fin n)
  rw [Fintype.card_fin] at h
  exact h

end GraphProof
