/-
Copyright (c) 2026 danil179. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: danil179
-/
module

public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
public import LeanPool.GraphCounting.Spectral

/-!
# Tier 2: the permutation bridge

For a permutation `σ` of a finite type `α`, the cyclic group `⟨σ⟩` acts on the edges of the
complete graph on `α` (unordered pairs of distinct vertices).  We prove that the number of orbits
equals the classical Redfield–Pólya exponent of the cycle type of `σ`:

  `#(edges / ⟨σ⟩) = cClassical |α| m`,  where `m k = #{u : σ-period of u = k} / k`
  is the number of `k`-cycles of `σ` (fixed points counted as `1`-cycles).

Proof outline.
1. Burnside's lemma for `⟨σ⟩ = {σ⁰, …, σ^(L-1)}`, `L = orderOf σ`.
2. `2 · #{edges fixed by τ} = #{(u,v) : u ≠ v, τu = u, τv = v} + #{u : τu ≠ u, τ²u = u}`.
3. Summing over `i < L` with `p_u` the period of `u`:
   `#{i < L : p_u ∣ i, p_v ∣ i} = L / lcm(p_u, p_v)` and
   `#{i < L : p_u ∤ i, p_u ∣ 2i} = [2 ∣ p_u] · L / p_u`.
4. Grouping the points by period and using `j k = gcd(j,k) lcm(j,k)` turns the result into the
   spectral form `∑ gcd(j,k) m_j m_k − D₁ + D₂`, which equals `2 cClassical` by `Spectral.lean`.
-/

@[expose] public section

open Finset Function Equiv

namespace GraphProof

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ### Edges and the action of permutations -/

/-- Edges of the complete graph on `α`: unordered pairs of distinct vertices. -/
abbrev Edge (α : Type*) := {e : Sym2 α // ¬ e.IsDiag}

instance : MulAction (Perm α) (Edge α) where
  smul σ e := ⟨e.val.map σ, by rw [Sym2.isDiag_map σ.injective]; exact e.property⟩
  one_smul e := Subtype.ext (show e.val.map ⇑(1 : Perm α) = e.val by simp)
  mul_smul σ τ e := Subtype.ext (show e.val.map ⇑(σ * τ) = (e.val.map τ).map σ by
    rw [Sym2.map_map]; rfl)

omit [Fintype α] [DecidableEq α] in
theorem edge_smul_val (σ : Perm α) (e : Edge α) : (σ • e).val = e.val.map σ := rfl

/-! ### Counting fixed edges -/

/-- Each non-diagonal element of `Sym2 α` has exactly two ordered representatives. -/
theorem two_mul_card_offDiag_filter (P : Sym2 α → Prop) [DecidablePred P] :
    2 * (univ.filter (fun e : Sym2 α => ¬ e.IsDiag ∧ P e)).card =
      (univ.filter (fun p : α × α => p.1 ≠ p.2 ∧ P s(p.1, p.2))).card := by
  set S := univ.filter (fun p : α × α => p.1 ≠ p.2 ∧ P s(p.1, p.2)) with hS
  set T := univ.filter (fun e : Sym2 α => ¬ e.IsDiag ∧ P e) with hT
  have H : ∀ p ∈ S, (fun p : α × α => s(p.1, p.2)) p ∈ T := by
    intro p hp
    rw [hS, mem_filter] at hp
    rw [hT, mem_filter]
    exact ⟨mem_univ _, fun h => hp.2.1 (Sym2.mk_isDiag_iff.mp h), hp.2.2⟩
  have hfib : ∀ e ∈ T, (S.filter (fun p : α × α => s(p.1, p.2) = e)).card = 2 := by
    intro e he
    revert he
    refine Sym2.ind (fun a b => ?_) e
    intro he
    · rw [hT, mem_filter] at he
      have hab : a ≠ b := fun h => he.2.1 (Sym2.mk_isDiag_iff.mpr h)
      have hset : S.filter (fun p : α × α => s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
        ext ⟨x, y⟩
        simp only [hS, mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨-, h⟩
          exact Sym2.eq_iff.mp h
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨hab, he.2.2⟩, rfl⟩
          · exact ⟨⟨hab.symm, by rw [Sym2.eq_swap]; exact he.2.2⟩, Sym2.eq_swap⟩
      rw [hset, card_pair]
      intro h
      exact hab (Prod.mk.inj h).1
  rw [card_eq_sum_card_fiberwise H, sum_congr rfl hfib, sum_const, smul_eq_mul, mul_comm]

/-- `2 · #{edges fixed by τ} = #{(u,v) : u ≠ v, τu = u, τv = v} + #{u : τu ≠ u, τ(τu) = u}`. -/
theorem two_mul_card_fixed_edges (τ : Perm α) :
    2 * Fintype.card {e : Edge α // τ • e = e} =
      (univ.filter (fun p : α × α => p.1 ≠ p.2 ∧ τ p.1 = p.1 ∧ τ p.2 = p.2)).card +
      (univ.filter (fun u : α => τ u ≠ u ∧ τ (τ u) = u)).card := by
  have h1 : Fintype.card {e : Edge α // τ • e = e} =
      Fintype.card {e : Sym2 α // ¬ e.IsDiag ∧ e.map τ = e} :=
    Fintype.card_congr ((Equiv.subtypeEquivRight (q := fun e : Edge α => e.val.map τ = e.val)
      (fun e => Subtype.ext_iff)).trans (Equiv.subtypeSubtypeEquivSubtypeInter
        (fun e : Sym2 α => ¬ e.IsDiag) (fun e => e.map τ = e)))
  rw [h1, Fintype.card_subtype, two_mul_card_offDiag_filter (fun e => e.map τ = e)]
  have hsplit : univ.filter (fun p : α × α => p.1 ≠ p.2 ∧ s(p.1, p.2).map τ = s(p.1, p.2)) =
      univ.filter (fun p : α × α => p.1 ≠ p.2 ∧ τ p.1 = p.1 ∧ τ p.2 = p.2) ∪
      univ.filter (fun p : α × α => p.1 ≠ p.2 ∧ τ p.1 = p.2 ∧ τ p.2 = p.1) := by
    ext ⟨u, v⟩
    simp only [mem_filter, mem_univ, true_and, mem_union, Sym2.map_mk, Sym2.eq_iff]
    tauto
  have hdisj : Disjoint (univ.filter (fun p : α × α => p.1 ≠ p.2 ∧ τ p.1 = p.1 ∧ τ p.2 = p.2))
      (univ.filter (fun p : α × α => p.1 ≠ p.2 ∧ τ p.1 = p.2 ∧ τ p.2 = p.1)) := by
    rw [disjoint_filter]
    rintro ⟨u, v⟩ - ⟨huv, h1, -⟩ ⟨-, h2, -⟩
    exact huv (h1.symm.trans h2)
  rw [hsplit, card_union_of_disjoint hdisj]
  congr 1
  refine card_nbij' Prod.fst (fun u => (u, τ u)) ?_ ?_ ?_ ?_
  · rintro ⟨u, v⟩ h
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at h ⊢
    obtain ⟨huv, h1, h2⟩ := h
    refine ⟨by rw [h1]; exact huv.symm, by rw [h1, h2]⟩
  · intro u h
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at h ⊢
    exact ⟨fun e => h.1 e.symm, h.2⟩
  · rintro ⟨u, v⟩ h
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at h
    simp [h.2.1]
  · intro u _
    rfl

/-! ### Divisor counting in `[0, L)` -/

theorem card_range_filter_dvd {L d : ℕ} (hd : 0 < d) (hdL : d ∣ L) :
    ((range L).filter (fun i => d ∣ i)).card = L / d := by
  obtain ⟨q, rfl⟩ := hdL
  rw [Nat.mul_div_cancel_left q hd]
  have hset : (range (d * q)).filter (fun i => d ∣ i) =
      (range q).map ⟨(d * ·), mul_right_injective₀ hd.ne'⟩ := by
    ext i
    simp only [mem_filter, mem_range, mem_map, Embedding.coeFn_mk]
    constructor
    · rintro ⟨hi, j, rfl⟩
      exact ⟨j, (Nat.mul_lt_mul_left hd).mp hi, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨(Nat.mul_lt_mul_left hd).mpr hj, dvd_mul_right d j⟩
  rw [hset, card_map, card_range]

theorem card_range_filter_dvd_both {L a b : ℕ} (ha : 0 < a) (hb : 0 < b) (haL : a ∣ L)
    (hbL : b ∣ L) :
    ((range L).filter (fun i => a ∣ i ∧ b ∣ i)).card = L / Nat.lcm a b := by
  have hset : (range L).filter (fun i => a ∣ i ∧ b ∣ i) =
      (range L).filter (fun i => Nat.lcm a b ∣ i) := by
    ext i
    simp only [mem_filter, Nat.lcm_dvd_iff]
  rw [hset, card_range_filter_dvd (Nat.lcm_pos ha hb) (Nat.lcm_dvd haL hbL)]

theorem card_range_filter_half {L p : ℕ} (hp : 0 < p) (hpL : p ∣ L) :
    ((range L).filter (fun i => ¬ p ∣ i ∧ p ∣ 2 * i)).card = if 2 ∣ p then L / p else 0 := by
  split_ifs with heven
  · obtain ⟨q, rfl⟩ := heven
    have hq : 0 < q := by omega
    have hqp : q ∣ 2 * q := Dvd.intro_left 2 rfl
    have hqL : q ∣ L := hqp.trans hpL
    have hset : (range L).filter (fun i => ¬ 2 * q ∣ i ∧ 2 * q ∣ 2 * i) =
        (range L).filter (fun i => q ∣ i) \ (range L).filter (fun i => 2 * q ∣ i) := by
      ext i
      simp only [mem_filter, mem_sdiff, mem_range,
        Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)]
      tauto
    have hsub : (range L).filter (fun i => 2 * q ∣ i) ⊆ (range L).filter (fun i => q ∣ i) := by
      intro i
      simp only [mem_filter]
      exact fun h => ⟨h.1, hqp.trans h.2⟩
    rw [hset, card_sdiff_of_subset hsub, card_range_filter_dvd hq hqL,
      card_range_filter_dvd hp hpL]
    obtain ⟨r, rfl⟩ := hpL
    rw [show 2 * q * r = q * (2 * r) by ring, Nat.mul_div_cancel_left _ hq,
      show q * (2 * r) = 2 * q * r by ring, Nat.mul_div_cancel_left _ hp]
    omega
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro i - ⟨h1, h2⟩
    have hcop : Nat.Coprime p 2 :=
      Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr heven)
    exact h1 ((Nat.Coprime.dvd_mul_left hcop).mp h2)

/-! ### Periods -/

/-- The period of `u` under `σ`: the length of the cycle of `σ` through `u`. -/
noncomputable def per (σ : Perm α) (u : α) : ℕ := minimalPeriod σ u

omit [Fintype α] [DecidableEq α] in
theorem pow_apply_eq_self_iff (σ : Perm α) (u : α) (i : ℕ) : (σ ^ i) u = u ↔ per σ u ∣ i := by
  rw [per, ← isPeriodicPt_iff_minimalPeriod_dvd, IsPeriodicPt, IsFixedPt,
    Equiv.Perm.iterate_eq_pow]

omit [Fintype α] [DecidableEq α] in
theorem per_dvd_orderOf (σ : Perm α) (u : α) : per σ u ∣ orderOf σ :=
  (pow_apply_eq_self_iff σ u _).mp (by rw [pow_orderOf_eq_one, Equiv.Perm.one_apply])

omit [Fintype α] [DecidableEq α] in
theorem per_pos [Finite α] (σ : Perm α) (u : α) : 0 < per σ u :=
  Nat.pos_of_dvd_of_pos (per_dvd_orderOf σ u) (orderOf_pos σ)

omit [Fintype α] [DecidableEq α] in
theorem per_eq_card_orbit (σ : Perm α) (u : α)
    [Fintype (MulAction.orbit (Subgroup.zpowers σ) u)] :
    per σ u = Fintype.card (MulAction.orbit (Subgroup.zpowers σ) u) := by
  rw [per, ← MulAction.minimalPeriod_eq_card]
  rfl

omit [DecidableEq α] in
theorem per_le_card (σ : Perm α) (u : α) : per σ u ≤ Fintype.card α := by
  classical
  rw [per_eq_card_orbit]
  exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective

/-! ### Burnside over `⟨σ⟩ = {σ^i : i < orderOf σ}` -/

omit [Fintype α] [DecidableEq α] in
theorem sum_zpowers_eq [Finite α] {M : Type*} [AddCommMonoid M] (σ : Perm α)
    [Fintype (Subgroup.zpowers σ)] (F : Perm α → M) :
    ∑ g : Subgroup.zpowers σ, F g = ∑ i ∈ range (orderOf σ), F (σ ^ i) := by
  classical
  symm
  refine sum_bij (fun i _ => (⟨σ ^ i, Subgroup.pow_mem _ (Subgroup.mem_zpowers σ) i⟩ :
      Subgroup.zpowers σ)) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro i hi j hj h
    have h' : σ ^ i = σ ^ j := congrArg Subtype.val h
    rwa [pow_inj_mod, Nat.mod_eq_of_lt (mem_range.mp hi), Nat.mod_eq_of_lt (mem_range.mp hj)] at h'
  · intro g _
    obtain ⟨i, hi, hg⟩ := mem_image.mp ((mem_zpowers_iff_mem_range_orderOf).mp g.property)
    exact ⟨i, hi, Subtype.ext hg⟩

/-- Burnside's lemma for `⟨σ⟩` on edges, with fixed edges counted by ordered pairs. -/
theorem burnside_edges (σ : Perm α) :
    2 * Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers σ) (Edge α)) * orderOf σ =
      ∑ i ∈ range (orderOf σ),
        ((univ.filter (fun p : α × α => p.1 ≠ p.2 ∧ (σ ^ i) p.1 = p.1 ∧ (σ ^ i) p.2 = p.2)).card +
         (univ.filter (fun u : α => (σ ^ i) u ≠ u ∧ (σ ^ i) ((σ ^ i) u) = u)).card) := by
  classical
  have hB := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (Subgroup.zpowers σ)
    (Edge α)
  rw [Fintype.card_zpowers] at hB
  rw [Nat.card_eq_fintype_card, mul_assoc, ← hB, mul_sum]
  have hfix : ∀ g : Subgroup.zpowers σ, Fintype.card (MulAction.fixedBy (Edge α) g) =
      Fintype.card {e : Edge α // (g : Perm α) • e = e} := fun g =>
    Fintype.card_congr (Equiv.subtypeEquivRight (fun e => Iff.rfl))
  simp_rw [hfix]
  rw [sum_zpowers_eq σ (fun τ => 2 * Fintype.card {e : Edge α // τ • e = e})]
  exact sum_congr rfl (fun i _ => two_mul_card_fixed_edges (σ ^ i))

omit [Fintype α] [DecidableEq α] in
theorem sum_card_filter_comm {ι κ : Type*} (s : Finset ι) (t : Finset κ) (C : ι → κ → Prop)
    [∀ i k, Decidable (C i k)] :
    ∑ i ∈ s, (t.filter (C i)).card = ∑ k ∈ t, (s.filter (fun i => C i k)).card := by
  simp only [card_filter]
  exact sum_comm

theorem sum_fixed_pairs (σ : Perm α) :
    ∑ i ∈ range (orderOf σ),
        (univ.filter (fun p : α × α => p.1 ≠ p.2 ∧ (σ ^ i) p.1 = p.1 ∧ (σ ^ i) p.2 = p.2)).card =
      ∑ p : α × α, if p.1 ≠ p.2 then orderOf σ / Nat.lcm (per σ p.1) (per σ p.2) else 0 := by
  rw [sum_card_filter_comm (range (orderOf σ)) univ
    (fun i (p : α × α) => p.1 ≠ p.2 ∧ (σ ^ i) p.1 = p.1 ∧ (σ ^ i) p.2 = p.2)]
  refine sum_congr rfl fun p _ => ?_
  split_ifs with hp
  · rw [← card_range_filter_dvd_both (per_pos σ p.1) (per_pos σ p.2) (per_dvd_orderOf σ p.1)
      (per_dvd_orderOf σ p.2)]
    congr 1
    ext i
    simp [hp, pow_apply_eq_self_iff]
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro i _ h
    exact hp h.1

theorem sum_swapped_points (σ : Perm α) :
    ∑ i ∈ range (orderOf σ),
        (univ.filter (fun u : α => (σ ^ i) u ≠ u ∧ (σ ^ i) ((σ ^ i) u) = u)).card =
      ∑ u : α, if 2 ∣ per σ u then orderOf σ / per σ u else 0 := by
  rw [sum_card_filter_comm (range (orderOf σ)) univ
    (fun i u => (σ ^ i) u ≠ u ∧ (σ ^ i) ((σ ^ i) u) = u)]
  refine sum_congr rfl fun u _ => ?_
  rw [← card_range_filter_half (per_pos σ u) (per_dvd_orderOf σ u)]
  congr 1
  ext i
  simp only [mem_filter, mem_range]
  rw [← Equiv.Perm.mul_apply, ← pow_add, ← two_mul, pow_apply_eq_self_iff, ne_eq,
    pow_apply_eq_self_iff]

/-- `2 · #orbits = ∑_{u ≠ v} 1/lcm(p_u, p_v) + ∑_{p_u even} 1/p_u` (over `ℚ`). -/
theorem two_mul_card_orbits_rat (σ : Perm α) :
    (2 * Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers σ) (Edge α)) : ℚ) =
      (∑ p : α × α, if p.1 ≠ p.2 then (1 : ℚ) / Nat.lcm (per σ p.1) (per σ p.2) else 0) +
      ∑ u : α, if 2 ∣ per σ u then (1 : ℚ) / per σ u else 0 := by
  have h := burnside_edges σ
  rw [sum_add_distrib, sum_fixed_pairs, sum_swapped_points] at h
  have hL : (orderOf σ : ℚ) ≠ 0 := by exact_mod_cast (orderOf_pos σ).ne'
  have h' := congrArg (Nat.cast : ℕ → ℚ) h
  push_cast at h'
  apply mul_right_cancel₀ hL
  rw [h', add_mul, sum_mul, sum_mul]
  congr 1
  · refine sum_congr rfl fun p _ => ?_
    split_ifs with hp
    · rw [Nat.cast_div (Nat.lcm_dvd (per_dvd_orderOf σ p.1) (per_dvd_orderOf σ p.2))
        (by exact_mod_cast (Nat.lcm_pos (per_pos σ p.1) (per_pos σ p.2)).ne')]
      field_simp
    · simp
  · refine sum_congr rfl fun u _ => ?_
    split_ifs with hu
    · rw [Nat.cast_div (per_dvd_orderOf σ u) (by exact_mod_cast (per_pos σ u).ne')]
      field_simp
    · simp

/-! ### Cycle multiplicities and grouping by period -/

/-- Number of points lying on `j`-cycles of `σ`. -/
noncomputable def ptsOn (σ : Perm α) (j : ℕ) : ℕ := (univ.filter (fun u => per σ u = j)).card

/-- Number of `j`-cycles of `σ` (fixed points are `1`-cycles). -/
noncomputable def cycleMult (σ : Perm α) (j : ℕ) : ℕ := ptsOn σ j / j

omit [DecidableEq α] in
/-- Each `j`-cycle contributes `j` points, so `j ∣ ptsOn σ j`. -/
theorem dvd_ptsOn (σ : Perm α) (j : ℕ) : j ∣ ptsOn σ j := by
  classical
  rw [ptsOn, card_filter]
  rw [← Fintype.sum_equiv (MulAction.selfEquivSigmaOrbits (Subgroup.zpowers σ) α).symm
    (fun x => if per σ (x.2 : α) = j then 1 else 0) (fun u => if per σ u = j then 1 else 0)
    (fun x => rfl)]
  rw [Fintype.sum_sigma]
  apply Finset.dvd_sum
  intro ω _
  have hc : ∀ y : MulAction.orbit (Subgroup.zpowers σ) ω.out,
      per σ y = Fintype.card (MulAction.orbit (Subgroup.zpowers σ) ω.out) := by
    intro y
    rw [per_eq_card_orbit]
    exact Fintype.card_congr (Set.equivOfEq (MulAction.orbit_eq_iff.mpr y.property))
  simp only [hc, sum_const, card_univ, smul_eq_mul]
  split_ifs with h
  · rw [h]
    exact dvd_mul_right j 1
  · simp

omit [DecidableEq α] in
theorem ptsOn_eq_mul (σ : Perm α) (j : ℕ) : (ptsOn σ j : ℚ) = j * cycleMult σ j := by
  exact_mod_cast (Nat.mul_div_cancel' (dvd_ptsOn σ j)).symm

omit [DecidableEq α] in
/-- Grouping a sum over points by the period. -/
theorem sum_by_period (σ : Perm α) (h : ℕ → ℚ) :
    ∑ u : α, h (per σ u) = ∑ j ∈ Icc 1 (Fintype.card α), (ptsOn σ j : ℚ) * h j := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := Icc 1 (Fintype.card α)) (g := per σ)
    (fun u _ => mem_Icc.mpr ⟨per_pos σ u, per_le_card σ u⟩) (fun u => h (per σ u))]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_congr rfl (g := fun _ => h j) (fun u hu => by rw [(mem_filter.mp hu).2]), sum_const,
    nsmul_eq_mul, ptsOn]

/-! ### The bridge -/

omit [DecidableEq α] in
/-- **The permutation bridge.** The number of orbits of `⟨σ⟩` on the edges of the complete
graph on `α` is the classical Redfield–Pólya exponent of the cycle type of `σ`. -/
theorem card_edgeOrbits_eq_cClassical (σ : Perm α) :
    Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers σ) (Edge α)) =
      cClassical (Fintype.card α) (cycleMult σ) := by
  classical
  have hdiag : ∀ p : α × α, (1 : ℚ) / Nat.lcm (per σ p.1) (per σ p.2) =
      (if p.1 ≠ p.2 then (1 : ℚ) / Nat.lcm (per σ p.1) (per σ p.2) else 0) +
      (if p.1 = p.2 then (1 : ℚ) / per σ p.1 else 0) := by
    intro p
    by_cases h : p.1 = p.2
    · simp [h, Nat.lcm_self]
    · simp [h]
  have hdiag2 : ∑ p : α × α, (if p.1 = p.2 then (1 : ℚ) / per σ p.1 else 0) =
      ∑ u : α, (1 : ℚ) / per σ u := by
    rw [Fintype.sum_prod_type]
    simp
  have hoff : (∑ p : α × α, if p.1 ≠ p.2 then (1 : ℚ) / Nat.lcm (per σ p.1) (per σ p.2) else 0) =
      ∑ p : α × α, (1 : ℚ) / Nat.lcm (per σ p.1) (per σ p.2) - ∑ u : α, (1 : ℚ) / per σ u := by
    rw [sum_congr rfl (fun p _ => hdiag p), sum_add_distrib, hdiag2]
    ring
  have hall : ∑ p : α × α, (1 : ℚ) / Nat.lcm (per σ p.1) (per σ p.2) =
      ∑ j ∈ Icc 1 (Fintype.card α), ∑ k ∈ Icc 1 (Fintype.card α),
        (Nat.gcd j k : ℚ) * ((cycleMult σ j : ℚ) * cycleMult σ k) := by
    rw [Fintype.sum_prod_type]
    have inner : ∀ u : α, ∑ v : α, (1 : ℚ) / Nat.lcm (per σ u) (per σ v) =
        ∑ k ∈ Icc 1 (Fintype.card α), (ptsOn σ k : ℚ) * (1 / Nat.lcm (per σ u) k) :=
      fun u => sum_by_period σ (fun k => (1 : ℚ) / Nat.lcm (per σ u) k)
    simp only [inner]
    rw [sum_by_period σ (fun j => ∑ k ∈ Icc 1 (Fintype.card α),
      (ptsOn σ k : ℚ) * (1 / Nat.lcm j k))]
    refine sum_congr rfl fun j hj => ?_
    rw [mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [ptsOn_eq_mul, ptsOn_eq_mul]
    have hj0 : 0 < j := (mem_Icc.mp hj).1
    have hk0 : 0 < k := (mem_Icc.mp hk).1
    have hl : (Nat.lcm j k : ℚ) ≠ 0 := by exact_mod_cast (Nat.lcm_pos hj0 hk0).ne'
    have hgl : (Nat.gcd j k : ℚ) * Nat.lcm j k = j * k := by exact_mod_cast Nat.gcd_mul_lcm j k
    field_simp
    linear_combination (-(↑(cycleMult σ j) * ↑(cycleMult σ k))) * hgl
  have hsum1 : ∑ u : α, (1 : ℚ) / per σ u = (D (Fintype.card α) (cycleMult σ) 1 : ℚ) := by
    rw [sum_by_period σ (fun j => (1 : ℚ) / j), D, filter_true_of_mem (fun k _ => one_dvd k)]
    push_cast
    refine sum_congr rfl fun j hj => ?_
    have hj1 := (mem_Icc.mp hj).1
    have hj0 : (j : ℚ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
    rw [ptsOn_eq_mul]
    field_simp
  have hsum2 : (∑ u : α, if 2 ∣ per σ u then (1 : ℚ) / per σ u else 0) =
      (D (Fintype.card α) (cycleMult σ) 2 : ℚ) := by
    rw [sum_by_period σ (fun j => if 2 ∣ j then (1 : ℚ) / j else 0), D, sum_filter]
    push_cast
    refine sum_congr rfl fun j hj => ?_
    have hj1 := (mem_Icc.mp hj).1
    have hj0 : (j : ℚ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
    split_ifs
    · rw [ptsOn_eq_mul]
      field_simp
    · simp
  have hspec := spectral_orbit_nat (Fintype.card α) (cycleMult σ)
  rw [sum_totient_mul_D_sq] at hspec
  have hspecQ : (2 * cClassical (Fintype.card α) (cycleMult σ) : ℚ) +
      D (Fintype.card α) (cycleMult σ) 1 =
      ∑ j ∈ Icc 1 (Fintype.card α), ∑ k ∈ Icc 1 (Fintype.card α),
        (Nat.gcd j k : ℚ) * ((cycleMult σ j : ℚ) * cycleMult σ k) +
      D (Fintype.card α) (cycleMult σ) 2 := by
    exact_mod_cast hspec
  have key := two_mul_card_orbits_rat σ
  rw [hoff, hall, hsum1, hsum2] at key
  have hfinal : (Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers σ) (Edge α)) : ℚ) =
      cClassical (Fintype.card α) (cycleMult σ) := by
    linarith
  exact_mod_cast hfinal

end GraphProof
