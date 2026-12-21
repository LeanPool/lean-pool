/-
Copyright (c) 2026 danil179. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: danil179
-/
module

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
public import LeanPool.GraphCounting.CycleType
public import LeanPool.GraphCounting.Factorization

/-!
# Tier 2: correctness of the Section 4 algorithm (stage 1: the decoupled sum)

The algorithm of Section 4.3 computes `n! · g_n = ∑_{λ ⊢ n} (n!/z_λ) 2^{c(λ)}` by splitting every
partition `λ` into its *huge* parts `(U, n]`, its *middle* parts `(A, U]` (grouped into blocks
`C_r` by `Y`-rough part `r`) and its *small* parts `[1, A]`, and by evaluating

  `∑_{λ_h} W_huge(λ_h) · ∑_{λ_m, λ_s} ∏_r W_r(λ_h, λ_m ∩ C_r) · W_small(λ_h, D_{≤A}(λ_m + λ_s),
  λ_s)`,

where every factor only uses the data the dynamic program has at hand: the huge part, one block,
and (for the closing factor) the vector `v = (D_1, …, D_A)` of the non-huge parts.

Stage 1 (this file): `algValue P = n! · g_n`, i.e. the decoupled nested sum is exactly the
Redfield–Pólya sum.  Stage 2 (next): the block-by-block dynamic program evaluates `algValue`, and
the computation modulo primes with CRT reconstruction.
-/

@[expose] public section

open Finset
open scoped Nat

namespace GraphProof

/-- Parameters of the algorithm: `2 ≤ A ≤ U ≤ n` and `U ≤ A · Y`. -/
structure AlgParams where
  /-- The number of vertices. -/
  n : ℕ
  /-- The smoothness cutoff: middle cycle lengths are grouped by their prime factors above `Y`. -/
  Y : ℕ
  /-- The largest middle cycle length; longer cycles form the huge zone. -/
  U : ℕ
  /-- The largest small cycle length; the DP state tracks the divisor counts for `d ≤ A`. -/
  A : ℕ
  hA2 : 2 ≤ A
  hAU : A ≤ U
  hUn : U ≤ n
  hAY : U ≤ A * Y

namespace AlgParams

variable (P : AlgParams)

/-- Small cycle lengths `[1, A]`. -/
def small : Finset ℕ := Icc 1 P.A
/-- Middle cycle lengths `(A, U]`. -/
def middle : Finset ℕ := Ioc P.A P.U
/-- Huge cycle lengths `(U, n]`. -/
def huge : Finset ℕ := Ioc P.U P.n
/-- The `Y`-rough parts occurring in the middle zone. -/
def roughs : Finset ℕ := P.middle.image (roughPart P.Y)
/-- The middle block `C_r`. -/
def block (r : ℕ) : Finset ℕ := P.middle.filter (fun k => roughPart P.Y k = r)

theorem mem_small {k : ℕ} : k ∈ P.small ↔ 1 ≤ k ∧ k ≤ P.A := mem_Icc
theorem mem_middle {k : ℕ} : k ∈ P.middle ↔ P.A < k ∧ k ≤ P.U := mem_Ioc
theorem mem_huge {k : ℕ} : k ∈ P.huge ↔ P.U < k ∧ k ≤ P.n := mem_Ioc
theorem mem_block {r k : ℕ} : k ∈ P.block r ↔ k ∈ P.middle ∧ roughPart P.Y k = r := mem_filter

theorem block_subset (r : ℕ) : P.block r ⊆ P.middle := filter_subset _ _

end AlgParams

/-! ### Multiplicities, centralizer factors, bounded multisets -/

/-- The multiplicity function of a multiset of cycle lengths. -/
def cnt (μ : Multiset ℕ) : ℕ → ℕ := fun k => μ.count k

/-- The part of `z_λ = ∏ k^{m_k} m_k!` coming from the lengths in `s`. -/
def zOn (s : Finset ℕ) (m : ℕ → ℕ) : ℕ := ∏ k ∈ s, k ^ m k * (m k)!

theorem zOn_ne_zero {s : Finset ℕ} (hs : 0 ∉ s) (m : ℕ → ℕ) : zOn s m ≠ 0 := by
  rw [zOn, prod_ne_zero_iff]
  intro k hk
  have hk0 : k ≠ 0 := fun h => hs (h ▸ hk)
  exact mul_ne_zero (pow_ne_zero _ hk0) (Nat.factorial_ne_zero _)

theorem zOn_congr {s : Finset ℕ} {m m' : ℕ → ℕ} (h : ∀ k ∈ s, m k = m' k) :
    zOn s m = zOn s m' := by
  unfold zOn
  exact prod_congr rfl fun k hk => by rw [h k hk]

/-- Multisets with all elements in `s` and sum at most `B` (a finite set). -/
def boundedMS (s : Finset ℕ) (B : ℕ) : Finset (Multiset ℕ) :=
  ((range (B + 1)).biUnion
    (fun t => (univ : Finset (Nat.Partition t)).image Nat.Partition.parts)).filter
    (fun μ => ∀ x ∈ μ, x ∈ s)

theorem mem_boundedMS {s : Finset ℕ} (hs : 0 ∉ s) {B : ℕ} {μ : Multiset ℕ} :
    μ ∈ boundedMS s B ↔ (∀ x ∈ μ, x ∈ s) ∧ μ.sum ≤ B := by
  simp only [boundedMS, mem_filter, mem_biUnion, mem_range, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨⟨t, ht, q, rfl⟩, hmem⟩
    exact ⟨hmem, by rw [q.parts_sum]; omega⟩
  · rintro ⟨hmem, hsum⟩
    refine ⟨⟨μ.sum, by omega, ⟨μ, fun {i} hi => ?_, rfl⟩, rfl⟩, hmem⟩
    have := hmem i hi
    exact Nat.pos_of_ne_zero (fun h => hs (h ▸ this))

theorem count_eq_zero_of_forall_mem {s : Finset ℕ} {μ : Multiset ℕ} (hμ : ∀ x ∈ μ, x ∈ s)
    {k : ℕ} (hk : k ∉ s) : μ.count k = 0 :=
  Multiset.count_eq_zero.mpr fun h => hk (hμ k h)

/-! ### The grouped exponents -/

namespace AlgParams

variable (P : AlgParams)

/-- Huge-zone exponent `½ ∑_{d ∈ (U,n]} φ(d) D_d(λ_h)²`. -/
def hugeExp (mh : ℕ → ℕ) : ℕ := (∑ d ∈ P.huge, d.totient * D P.n mh d ^ 2) / 2

/-- Block exponent `½ ∑_{d ∈ C_r} φ(d) (D_d(λ_h) + D_d(λ_r))²`. -/
def blockExp (r : ℕ) (mh mr : ℕ → ℕ) : ℕ :=
  (∑ d ∈ P.block r, d.totient * (D P.n mh d + D P.n mr d) ^ 2) / 2

/-- Closing exponent `½ (∑_{d ≤ A} φ(d) D_d² + D₂ − D₁)` with `D_d = D_d(λ_h) + v_d`. -/
def smallExp (mh : ℕ → ℕ) (v : ℕ → ℕ) : ℕ :=
  (∑ d ∈ P.small, d.totient * (D P.n mh d + v d) ^ 2 + (D P.n mh 2 + v 2) -
    (D P.n mh 1 + v 1)) / 2

theorem three_le_of_mem_huge {d : ℕ} (hd : d ∈ P.huge) : 3 ≤ d := by
  have := P.hA2; have := P.hAU; rw [mem_huge] at hd; omega

theorem three_le_of_mem_block {r d : ℕ} (hd : d ∈ P.block r) : 3 ≤ d := by
  have := P.hA2; rw [mem_block, mem_middle] at hd; omega

end AlgParams

theorem even_sum_totient_mul_nat (s : Finset ℕ) (hs : ∀ d ∈ s, 3 ≤ d) (X : ℕ → ℕ) :
    Even (∑ d ∈ s, d.totient * X d) :=
  Finset.sum_induction _ Even (fun _ _ ha hb => ha.add hb) Even.zero
    (fun d hd => (totient_even_of_three_le (hs d hd)).mul_right _)

namespace AlgParams

variable (P : AlgParams)

theorem two_mul_hugeExp (mh : ℕ → ℕ) :
    2 * P.hugeExp mh = ∑ d ∈ P.huge, d.totient * D P.n mh d ^ 2 :=
  Nat.two_mul_div_two_of_even
    (even_sum_totient_mul_nat _ (fun _ hd => P.three_le_of_mem_huge hd) _)

theorem two_mul_blockExp (r : ℕ) (mh mr : ℕ → ℕ) :
    2 * P.blockExp r mh mr = ∑ d ∈ P.block r, d.totient * (D P.n mh d + D P.n mr d) ^ 2 :=
  Nat.two_mul_div_two_of_even
    (even_sum_totient_mul_nat _ (fun _ hd => P.three_le_of_mem_block hd) _)

/-- On a block, `D_d` of `blockPart` only sees the block itself. -/
theorem D_blockPart_eq (m : ℕ → ℕ) {r d : ℕ} (hd : d ∈ P.block r) :
    D P.n (blockPart P.Y P.U d m) d = D P.n (restrict m (· ∈ P.block r)) d := by
  rw [mem_block, mem_middle] at hd
  unfold D blockPart restrict
  refine sum_congr rfl fun k hk => ?_
  rw [mem_filter, mem_Icc] at hk
  have hdk : d ≤ k := Nat.le_of_dvd (by omega) hk.2
  have hiff : (k ≤ P.U ∧ roughPart P.Y k = roughPart P.Y d) ↔ k ∈ P.block r := by
    rw [mem_block, mem_middle, hd.2]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨by omega, h1⟩, h2⟩
    · rintro ⟨⟨-, h1⟩, h2⟩; exact ⟨h1, h2⟩
  by_cases h : k ∈ P.block r
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]

/-- **The exponent splits into a huge part, one term per middle block, and a closing term.** -/
theorem exp_split (m : ℕ → ℕ) :
    cClassical P.n m = P.hugeExp (hugePart P.U m) +
      ∑ r ∈ P.roughs, P.blockExp r (hugePart P.U m) (restrict m (· ∈ P.block r)) +
      P.smallExp (hugePart P.U m) (fun d => D P.n (restrict m (fun k => ¬ P.U < k)) d) := by
  have hg := grouped_exponent (N := P.n) (Y := P.Y) (U := P.U) (A := P.A) m P.hA2 P.hAU P.hUn
    P.hAY
  dsimp only at hg
  obtain ⟨hsplit, hevS, -, -⟩ := hg
  set mh := hugePart P.U m with hmh
  set v : ℕ → ℕ := fun d => D P.n (restrict m (fun k => ¬ P.U < k)) d with hv
  have hDm : ∀ d, D P.n m d = D P.n mh d + v d := fun d => D_add_restrict P.n m (P.U < ·) d
  -- huge part
  have hH : (∑ d ∈ Ioc P.U P.n, (d.totient : ℤ) * (D P.n mh d : ℤ) ^ 2) =
      ((2 * P.hugeExp mh : ℕ) : ℤ) := by
    rw [two_mul_hugeExp]; push_cast; rfl
  -- middle part, regrouped by rough part
  have hM : (∑ d ∈ Ioc P.A P.U,
      (d.totient : ℤ) * ((D P.n mh d : ℤ) + D P.n (blockPart P.Y P.U d m) d) ^ 2) =
      ((2 * ∑ r ∈ P.roughs, P.blockExp r mh (restrict m (· ∈ P.block r)) : ℕ) : ℤ) := by
    rw [mul_sum]
    simp_rw [two_mul_blockExp]
    push_cast
    rw [← sum_fiberwise_of_maps_to (s := Ioc P.A P.U) (t := P.roughs) (g := roughPart P.Y)
      (fun d hd => mem_image_of_mem _ hd)]
    refine sum_congr rfl fun r _ => ?_
    refine sum_congr rfl fun d hd => ?_
    have hdb : d ∈ P.block r := hd
    rw [P.D_blockPart_eq m hdb]
  -- small part
  set a := ∑ d ∈ P.small, d.totient * (D P.n mh d + v d) ^ 2 with ha
  have hc_le : D P.n mh 1 + v 1 ≤ a := by
    have h1 : (1 : ℕ) ∈ P.small := by rw [mem_small]; exact ⟨le_rfl, by have := P.hA2; omega⟩
    have hsingle := single_le_sum (f := fun d => d.totient * (D P.n mh d + v d) ^ 2)
      (fun _ _ => Nat.zero_le _) h1
    simp only [Nat.totient_one, one_mul] at hsingle
    exact (Nat.le_self_pow two_ne_zero _).trans hsingle
  have hS : (-D P.n m 1 + D P.n m 2 + ∑ d ∈ Icc 1 P.A, (d.totient : ℤ) * (D P.n m d : ℤ) ^ 2) =
      ((a + (D P.n mh 2 + v 2) - (D P.n mh 1 + v 1) : ℕ) : ℤ) := by
    rw [Nat.cast_sub (by omega), ha]
    simp only [hDm]
    push_cast
    unfold AlgParams.small
    ring
  have hevS' : Even (a + (D P.n mh 2 + v 2) - (D P.n mh 1 + v 1)) := by
    have := hevS
    rw [hS] at this
    exact_mod_cast this
  have hsmall : 2 * P.smallExp mh v = a + (D P.n mh 2 + v 2) - (D P.n mh 1 + v 1) :=
    Nat.two_mul_div_two_of_even hevS'
  rw [hS, hM, hH, ← hsmall] at hsplit
  have : (2 * cClassical P.n m : ℤ) = 2 * ((P.hugeExp mh +
      ∑ r ∈ P.roughs, P.blockExp r mh (restrict m (· ∈ P.block r)) + P.smallExp mh v : ℕ) : ℤ) := by
    rw [hsplit]; push_cast; ring
  have h2 : (cClassical P.n m : ℤ) = ((P.hugeExp mh +
      ∑ r ∈ P.roughs, P.blockExp r mh (restrict m (· ∈ P.block r)) + P.smallExp mh v : ℕ) : ℤ) := by
    linarith
  exact_mod_cast h2

end AlgParams

/-! ### Splitting `z_λ` and the weight -/

namespace AlgParams

variable (P : AlgParams)

theorem zero_notMem_small : 0 ∉ P.small := by rw [mem_small]; omega
theorem zero_notMem_huge : 0 ∉ P.huge := by rw [mem_huge]; omega
theorem zero_notMem_block (r : ℕ) : 0 ∉ P.block r := by rw [mem_block, mem_middle]; omega
theorem zero_notMem_middle : 0 ∉ P.middle := by rw [mem_middle]; omega

/-- `z_λ` splits along the zones and the middle blocks (for `m 0 = 0`). -/
theorem zOn_range_split (m : ℕ → ℕ) (hm0 : m 0 = 0) :
    zOn (range (P.n + 1)) m =
      zOn P.huge m * (∏ r ∈ P.roughs, zOn (P.block r) m) * zOn P.small m := by
  have hset : range (P.n + 1) = insert 0 (P.small ∪ P.middle ∪ P.huge) := by
    ext k
    simp only [mem_range, mem_insert, mem_union, mem_small, mem_middle, mem_huge]
    have := P.hAU; have := P.hUn; omega
  have hd1 : Disjoint P.small P.middle := by
    rw [disjoint_left]; intro k h1 h2; rw [mem_small] at h1; rw [mem_middle] at h2; omega
  have hd2 : Disjoint (P.small ∪ P.middle) P.huge := by
    rw [disjoint_left]; intro k h1 h2
    rw [mem_union, mem_small, mem_middle] at h1; rw [mem_huge] at h2; have := P.hAU; omega
  have h0n : 0 ∉ P.small ∪ P.middle ∪ P.huge := by
    simp only [mem_union, mem_small, mem_middle, mem_huge]; omega
  have hmid : ∏ k ∈ P.middle, k ^ m k * (m k)! = ∏ r ∈ P.roughs, zOn (P.block r) m := by
    unfold zOn block
    exact (prod_fiberwise_of_maps_to (fun k hk => mem_image_of_mem _ hk) _).symm
  unfold zOn
  rw [hset, prod_insert h0n, prod_union hd2, prod_union hd1, hmid, hm0, pow_zero,
    Nat.factorial_zero, one_mul]
  unfold zOn
  ring

/-- **Weight factorization**: `2^{c(λ)}/z_λ` is a product of a huge factor, one factor per
middle block, and a closing factor. -/
theorem weight_factorization (m : ℕ → ℕ) (hm0 : m 0 = 0) :
    (2 : ℚ) ^ cClassical P.n m / zOn (range (P.n + 1)) m =
      ((2 : ℚ) ^ P.hugeExp (hugePart P.U m) / zOn P.huge m) *
      (∏ r ∈ P.roughs, (2 : ℚ) ^ P.blockExp r (hugePart P.U m) (restrict m (· ∈ P.block r)) /
        zOn (P.block r) m) *
      ((2 : ℚ) ^ P.smallExp (hugePart P.U m)
          (fun d => D P.n (restrict m (fun k => ¬ P.U < k)) d) / zOn P.small m) := by
  have hH : (zOn P.huge m : ℚ) ≠ 0 := by exact_mod_cast zOn_ne_zero P.zero_notMem_huge m
  have hS : (zOn P.small m : ℚ) ≠ 0 := by exact_mod_cast zOn_ne_zero P.zero_notMem_small m
  have hB : (∏ r ∈ P.roughs, (zOn (P.block r) m : ℚ)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun r _ => by exact_mod_cast zOn_ne_zero (P.zero_notMem_block r) m
  rw [P.exp_split m, P.zOn_range_split m hm0, prod_div_distrib, prod_pow_eq_pow_sum]
  push_cast
  rw [pow_add, pow_add]
  field_simp

end AlgParams

/-! ### The algorithm's decoupled sum -/

namespace AlgParams

variable (P : AlgParams)

/-- Outer-loop weight of the huge parts `λ_h`: `n! · 2^{E_huge} / z_huge`. -/
noncomputable def hugeW (μh : Multiset ℕ) : ℚ :=
  (P.n ! : ℚ) * 2 ^ P.hugeExp (cnt μh) / zOn P.huge (cnt μh)

/-- Weight of the parts `λ_r` of block `C_r` (an entry of the table `T_r`). -/
noncomputable def blockW (r : ℕ) (μh μr : Multiset ℕ) : ℚ :=
  2 ^ P.blockExp r (cnt μh) (cnt μr) / zOn (P.block r) (cnt μr)

/-- Small parts and closing factor; `v = (D_d)_d` of all non-huge parts. -/
noncomputable def smallW (μh : Multiset ℕ) (v : ℕ → ℕ) (μs : Multiset ℕ) : ℚ :=
  2 ^ P.smallExp (cnt μh) v / zOn P.small (cnt μs)

/-- **The value computed by the Section 4.3 algorithm**: outer loop over the huge parts, then
the middle parts (one factor per block `C_r`), then the small parts with the closing factor,
which depends on the non-huge parts only through `v = (D_1, …, D_A)`. -/
noncomputable def algValue : ℚ :=
  ∑ μh ∈ boundedMS P.huge P.n, P.hugeW μh *
    ∑ μm ∈ boundedMS P.middle P.n, ∑ μs ∈ boundedMS P.small P.n,
      if μh.sum + μm.sum + μs.sum = P.n then
        (∏ r ∈ P.roughs, P.blockW r μh (μm.filter (· ∈ P.block r))) *
          P.smallW μh (fun d => D P.n (cnt (μm + μs)) d) μs
      else 0

/-- The three multisets lie in the huge, middle and small zones. -/
def InZones (μh μm μs : Multiset ℕ) : Prop :=
  (∀ x ∈ μh, x ∈ P.huge) ∧ (∀ x ∈ μm, x ∈ P.middle) ∧ (∀ x ∈ μs, x ∈ P.small)

variable {P}

theorem count_of_huge {μh μm μs : Multiset ℕ} (hz : P.InZones μh μm μs) {k : ℕ}
    (hk : k ∈ P.huge) : (μh + μm + μs).count k = μh.count k := by
  have := P.hAU
  rw [mem_huge] at hk
  rw [Multiset.count_add, Multiset.count_add,
    count_eq_zero_of_forall_mem hz.2.1 (by rw [mem_middle]; omega),
    count_eq_zero_of_forall_mem hz.2.2 (by rw [mem_small]; omega)]
  simp

theorem count_of_middle {μh μm μs : Multiset ℕ} (hz : P.InZones μh μm μs) {k : ℕ}
    (hk : k ∈ P.middle) : (μh + μm + μs).count k = μm.count k := by
  rw [mem_middle] at hk
  rw [Multiset.count_add, Multiset.count_add,
    count_eq_zero_of_forall_mem hz.1 (by rw [mem_huge]; omega),
    count_eq_zero_of_forall_mem hz.2.2 (by rw [mem_small]; omega)]
  simp

theorem count_of_small {μh μm μs : Multiset ℕ} (hz : P.InZones μh μm μs) {k : ℕ}
    (hk : k ∈ P.small) : (μh + μm + μs).count k = μs.count k := by
  have := P.hAU
  rw [mem_small] at hk
  rw [Multiset.count_add, Multiset.count_add,
    count_eq_zero_of_forall_mem hz.1 (by rw [mem_huge]; omega),
    count_eq_zero_of_forall_mem hz.2.1 (by rw [mem_middle]; omega)]
  simp

theorem hugePart_cnt {μh μm μs : Multiset ℕ} (hz : P.InZones μh μm μs) :
    hugePart P.U (cnt (μh + μm + μs)) = cnt μh := by
  funext k
  have := P.hAU; have := P.hUn
  simp only [hugePart, restrict, cnt]
  by_cases hU : P.U < k
  · rw [ite_eq_left hU]
    by_cases hn : k ≤ P.n
    · exact count_of_huge hz (by rw [mem_huge]; exact ⟨hU, hn⟩)
    · rw [Multiset.count_add, Multiset.count_add,
        count_eq_zero_of_forall_mem hz.1 (by rw [mem_huge]; omega),
        count_eq_zero_of_forall_mem hz.2.1 (by rw [mem_middle]; omega),
        count_eq_zero_of_forall_mem hz.2.2 (by rw [mem_small]; omega)]
  · rw [ite_eq_right hU, count_eq_zero_of_forall_mem hz.1 (by rw [mem_huge]; omega)]

theorem restrict_block_cnt {μh μm μs : Multiset ℕ} (hz : P.InZones μh μm μs) (r : ℕ) :
    restrict (cnt (μh + μm + μs)) (· ∈ P.block r) = cnt (μm.filter (· ∈ P.block r)) := by
  funext k
  simp only [restrict, cnt, Multiset.count_filter]
  split_ifs with hk
  · exact count_of_middle hz (P.block_subset r hk)
  · rfl

theorem restrict_low_cnt {μh μm μs : Multiset ℕ} (hz : P.InZones μh μm μs) :
    restrict (cnt (μh + μm + μs)) (fun k => ¬ P.U < k) = cnt (μm + μs) := by
  funext k
  have := P.hAU
  simp only [restrict, cnt]
  by_cases hU : P.U < k
  · rw [ite_eq_right (not_not.mpr hU), Multiset.count_add,
      count_eq_zero_of_forall_mem hz.2.1 (by rw [mem_middle]; omega),
      count_eq_zero_of_forall_mem hz.2.2 (by rw [mem_small]; omega)]
  · rw [ite_eq_left hU, Multiset.count_add, Multiset.count_add, Multiset.count_add,
      count_eq_zero_of_forall_mem hz.1 (by rw [mem_huge]; omega), zero_add]

theorem zOn_block_cnt {μh μm μs : Multiset ℕ} (hz : P.InZones μh μm μs) (r : ℕ) :
    zOn (P.block r) (cnt (μh + μm + μs)) = zOn (P.block r) (cnt (μm.filter (· ∈ P.block r))) :=
  zOn_congr fun k hk => by
    simp only [cnt, Multiset.count_filter, ite_eq_left hk]
    exact count_of_middle hz (P.block_subset r hk)

/-- The weight of a configuration `(λ_h, λ_m, λ_s)` is the product of the algorithm's factors. -/
theorem config_weight {μh μm μs : Multiset ℕ} (hz : P.InZones μh μm μs) :
    (P.n ! : ℚ) * 2 ^ cClassical P.n (cnt (μh + μm + μs)) /
        zOn (range (P.n + 1)) (cnt (μh + μm + μs)) =
      P.hugeW μh * ((∏ r ∈ P.roughs, P.blockW r μh (μm.filter (· ∈ P.block r))) *
        P.smallW μh (fun d => D P.n (cnt (μm + μs)) d) μs) := by
  have hm0 : cnt (μh + μm + μs) 0 = 0 := by
    simp only [cnt, Multiset.count_add]
    rw [count_eq_zero_of_forall_mem hz.1 P.zero_notMem_huge,
      count_eq_zero_of_forall_mem hz.2.1 P.zero_notMem_middle,
      count_eq_zero_of_forall_mem hz.2.2 P.zero_notMem_small]
  rw [mul_div_assoc, P.weight_factorization _ hm0, hugePart_cnt hz, restrict_low_cnt hz,
    zOn_congr (s := P.huge) (m := cnt (μh + μm + μs)) (m' := cnt μh)
      (fun k hk => count_of_huge hz hk),
    zOn_congr (s := P.small) (m := cnt (μh + μm + μs)) (m' := cnt μs)
      (fun k hk => count_of_small hz hk)]
  simp only [restrict_block_cnt hz, zOn_block_cnt hz]
  unfold hugeW blockW smallW
  ring

theorem parts_eq_zones (p : P.n.Partition) :
    p.parts = p.parts.filter (· ∈ P.huge) + p.parts.filter (· ∈ P.middle) +
      p.parts.filter (· ∈ P.small) := by
  ext k
  simp only [Multiset.count_add, Multiset.count_filter]
  by_cases hk : k ∈ p.parts
  · have h1 := p.parts_pos hk
    have h2 := p.le_of_mem_parts hk
    have := P.hAU; have := P.hUn
    simp only [mem_huge, mem_middle, mem_small]
    split_ifs <;> omega
  · rw [Multiset.count_eq_zero.mpr hk]
    simp

/-- Partitions of `n` ↔ configurations `(λ_h, λ_m, λ_s)` in the three zones with total `n`. -/
theorem sum_partitions_eq_zones {M : Type*} [AddCommMonoid M] (F : Multiset ℕ → M) :
    ∑ p : P.n.Partition, F p.parts =
      ∑ μh ∈ boundedMS P.huge P.n, ∑ μm ∈ boundedMS P.middle P.n,
        ∑ μs ∈ boundedMS P.small P.n,
          if μh.sum + μm.sum + μs.sum = P.n then F (μh + μm + μs) else 0 := by
  have hprod : (∑ μh ∈ boundedMS P.huge P.n, ∑ μm ∈ boundedMS P.middle P.n,
        ∑ μs ∈ boundedMS P.small P.n,
          if μh.sum + μm.sum + μs.sum = P.n then F (μh + μm + μs) else 0) =
      ∑ x ∈ (boundedMS P.huge P.n ×ˢ (boundedMS P.middle P.n ×ˢ boundedMS P.small P.n)).filter
          (fun x => x.1.sum + x.2.1.sum + x.2.2.sum = P.n), F (x.1 + x.2.1 + x.2.2) := by
    rw [sum_filter, sum_product]
    refine sum_congr rfl fun μh _ => ?_
    rw [sum_product]
  rw [hprod]
  have hH : ∀ μ : Multiset ℕ, μ ∈ boundedMS P.huge P.n ↔ (∀ x ∈ μ, x ∈ P.huge) ∧ μ.sum ≤ P.n :=
    fun μ => mem_boundedMS P.zero_notMem_huge
  have hM : ∀ μ : Multiset ℕ, μ ∈ boundedMS P.middle P.n ↔
      (∀ x ∈ μ, x ∈ P.middle) ∧ μ.sum ≤ P.n := fun μ => mem_boundedMS P.zero_notMem_middle
  have hS : ∀ μ : Multiset ℕ, μ ∈ boundedMS P.small P.n ↔ (∀ x ∈ μ, x ∈ P.small) ∧ μ.sum ≤ P.n :=
    fun μ => mem_boundedMS P.zero_notMem_small
  refine sum_bij'
    (fun p _ => (p.parts.filter (· ∈ P.huge), p.parts.filter (· ∈ P.middle),
      p.parts.filter (· ∈ P.small)))
    (fun x hx => (⟨x.1 + x.2.1 + x.2.2, fun {i} hi => by
        rw [mem_filter, mem_product, mem_product, hH, hM, hS] at hx
        rw [Multiset.mem_add, Multiset.mem_add] at hi
        rcases hi with (hi | hi) | hi
        · have := hx.1.1.1 i hi; rw [mem_huge] at this; omega
        · have := hx.1.2.1.1 i hi; rw [mem_middle] at this; omega
        · have := hx.1.2.2.1 i hi; rw [mem_small] at this; omega,
      by
        rw [mem_filter] at hx
        rw [Multiset.sum_add, Multiset.sum_add]
        exact hx.2⟩ : P.n.Partition))
    ?_ ?_ ?_ ?_ ?_
  · intro p _
    have hd := parts_eq_zones p
    have hsum : (p.parts.filter (· ∈ P.huge)).sum + (p.parts.filter (· ∈ P.middle)).sum +
        (p.parts.filter (· ∈ P.small)).sum = P.n := by
      rw [← Multiset.sum_add, ← Multiset.sum_add, ← hd, p.parts_sum]
    rw [mem_filter, mem_product, mem_product, hH, hM, hS]
    dsimp only
    refine ⟨⟨⟨fun x hx => (Multiset.mem_filter.mp hx).2, by omega⟩,
      ⟨fun x hx => (Multiset.mem_filter.mp hx).2, by omega⟩,
      ⟨fun x hx => (Multiset.mem_filter.mp hx).2, by omega⟩⟩, hsum⟩
  · intro x _
    exact mem_univ _
  · intro p _
    exact Nat.Partition.ext (parts_eq_zones p).symm
  · intro x hx
    rw [mem_filter, mem_product, mem_product, hH, hM, hS] at hx
    obtain ⟨⟨⟨hxh, -⟩, ⟨hxm, -⟩, ⟨hxs, -⟩⟩, -⟩ := hx
    have := P.hAU
    simp only [Multiset.filter_add]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only
      rw [Multiset.filter_eq_self.mpr hxh,
        Multiset.filter_eq_nil.mpr (fun a ha => by
          have := hxm a ha; rw [mem_middle] at this; rw [mem_huge]; omega),
        Multiset.filter_eq_nil.mpr (fun a ha => by
          have := hxs a ha; rw [mem_small] at this; rw [mem_huge]; omega)]
      simp
    · simp only
      rw [Multiset.filter_eq_nil.mpr (fun a ha => by
          have := hxh a ha; rw [mem_huge] at this; rw [mem_middle]; omega),
        Multiset.filter_eq_self.mpr hxm,
        Multiset.filter_eq_nil.mpr (fun a ha => by
          have := hxs a ha; rw [mem_small] at this; rw [mem_middle]; omega)]
      simp
    · simp only
      rw [Multiset.filter_eq_nil.mpr (fun a ha => by
          have := hxh a ha; rw [mem_huge] at this; rw [mem_small]; omega),
        Multiset.filter_eq_nil.mpr (fun a ha => by
          have := hxm a ha; rw [mem_middle] at this; rw [mem_small]; omega),
        Multiset.filter_eq_self.mpr hxs]
      simp
  · intro p _
    exact congrArg F (parts_eq_zones p)

variable (P)

/-- **Stage 1 of the algorithm's correctness.** The decoupled nested sum evaluated by the
Section 4.3 algorithm equals `n! · g_n`, where `g_n` is the number of simple graphs on `n`
vertices up to isomorphism. -/
theorem algValue_eq : P.algValue = (P.n ! : ℚ) * numGraphs (Fin P.n) := by
  rw [numGraphs_fin_eq_sum_partitions, mul_sum]
  have hF : ∀ p : P.n.Partition,
      (P.n ! : ℚ) * ((2 : ℚ) ^ cClassical P.n (fun k => p.parts.count k) / zPart p) =
        (P.n ! : ℚ) * 2 ^ cClassical P.n (cnt p.parts) / zOn (range (P.n + 1)) (cnt p.parts) := by
    intro p
    rw [mul_div_assoc]
    rfl
  rw [sum_congr rfl (fun p _ => hF p),
    sum_partitions_eq_zones (F := fun μ => (P.n ! : ℚ) * 2 ^ cClassical P.n (cnt μ) /
      zOn (range (P.n + 1)) (cnt μ))]
  unfold algValue
  have hH : ∀ μ : Multiset ℕ, μ ∈ boundedMS P.huge P.n ↔ (∀ x ∈ μ, x ∈ P.huge) ∧ μ.sum ≤ P.n :=
    fun μ => mem_boundedMS P.zero_notMem_huge
  have hM : ∀ μ : Multiset ℕ, μ ∈ boundedMS P.middle P.n ↔
      (∀ x ∈ μ, x ∈ P.middle) ∧ μ.sum ≤ P.n := fun μ => mem_boundedMS P.zero_notMem_middle
  have hS : ∀ μ : Multiset ℕ, μ ∈ boundedMS P.small P.n ↔ (∀ x ∈ μ, x ∈ P.small) ∧ μ.sum ≤ P.n :=
    fun μ => mem_boundedMS P.zero_notMem_small
  refine sum_congr rfl fun μh hμh => ?_
  rw [mul_sum]
  refine sum_congr rfl fun μm hμm => ?_
  rw [mul_sum]
  refine sum_congr rfl fun μs hμs => ?_
  split_ifs with hsum
  · exact (config_weight ⟨((hH μh).mp hμh).1, ((hM μm).mp hμm).1, ((hS μs).mp hμs).1⟩).symm
  · simp

end AlgParams

end GraphProof
