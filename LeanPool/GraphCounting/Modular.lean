/-
Copyright (c) 2026 danil179. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: danil179
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Data.Sym.Card
public import LeanPool.GraphCounting.DP
public import LeanPool.GraphCounting.Primes

/-!
# Tier 2: correctness of the Section 4 algorithm (stage 3: arithmetic mod `q` and CRT)

The Python prototype runs the dynamic program modulo primes `q > n` (all weights `2^e · z⁻¹`
taken mod `q`) and reconstructs `n! · g_n` by the Chinese remainder theorem.

* `factorial_mul_numGraphs`: `n! · g_n = ∑_{λ ⊢ n} (n!/z_λ) · 2^{c(λ)}` in `ℕ`, with `z_λ ∣ n!`.
* `dpValueK_eq_algValueK`, `algValueK_eq_sum`: the dynamic program over any field `K`, with
  weights `2^e · (z : K)⁻¹`, computes `∑_λ n! · 2^{c(λ)} · (z_λ : K)⁻¹`.
* `dpValueK_zmod`: for a prime `q > n`, the DP over `ZMod q` returns `(n! · g_n) mod q`.
* `crt_correct`: a number `x < ∏ q` with these residues for distinct primes `q > n`, where
  `n! · g_n < ∏ q`, equals `n! · g_n`.
-/

@[expose] public section

open Finset
open scoped Nat

namespace GraphProof

/-! ### `n! · g_n` as a sum of integers -/

/-- `z_λ ∣ n!` (from Mathlib's count of permutations of a given cycle type). -/
theorem zPart_dvd_factorial {n : ℕ} (p : n.Partition) : zPart p ∣ n ! := by
  have hcond : (p.parts.filter (2 ≤ ·)).sum ≤ Fintype.card (Fin n) ∧
      ∀ a ∈ p.parts.filter (2 ≤ ·), 2 ≤ a := by
    rw [Fintype.card_fin]
    refine ⟨?_, fun a ha => (Multiset.mem_filter.mp ha).2⟩
    have := congrArg Multiset.sum (parts_eq_filter_add_replicate p)
    rw [p.parts_sum, Multiset.sum_add] at this
    omega
  have h := Equiv.Perm.card_of_cycleType_mul_eq (α := Fin n) (p.parts.filter (2 ≤ ·))
  rw [ite_eq_left hcond, Fintype.card_fin] at h
  rw [zPart_eq]
  exact Dvd.intro_left _ h

/-- **`n! · g_n = ∑_{λ ⊢ n} (n!/z_λ) · 2^{c(λ)}`**, an identity of natural numbers. -/
theorem factorial_mul_numGraphs (n : ℕ) :
    n ! * numGraphs (Fin n) =
      ∑ p : n.Partition, n ! / zPart p * 2 ^ cClassical n (fun k => p.parts.count k) := by
  apply Nat.cast_injective (R := ℚ)
  push_cast
  rw [numGraphs_fin_eq_sum_partitions, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  have hz : (zPart p : ℚ) ≠ 0 := by
    have := Nat.pos_of_dvd_of_pos (zPart_dvd_factorial p) (Nat.factorial_pos n)
    exact_mod_cast this.ne'
  rw [Nat.cast_div (zPart_dvd_factorial p) hz]
  ring

/-! ### The algorithm over an arbitrary field -/

namespace AlgParams

variable (P : AlgParams) (K : Type*) [Field K]

/-- Huge-part weight over `K`. -/
noncomputable def hugeWK (μh : Multiset ℕ) : K :=
  (P.n ! : K) * 2 ^ P.hugeExp (cnt μh) * ((zOn P.huge (cnt μh) : ℕ) : K)⁻¹

/-- Block weight over `K`. -/
noncomputable def blockWK (r : ℕ) (μh μr : Multiset ℕ) : K :=
  2 ^ P.blockExp r (cnt μh) (cnt μr) * ((zOn (P.block r) (cnt μr) : ℕ) : K)⁻¹

/-- Small-part and closing weight over `K`. -/
noncomputable def smallWK (μh : Multiset ℕ) (v : ℕ → ℕ) (μs : Multiset ℕ) : K :=
  2 ^ P.smallExp (cnt μh) v * ((zOn P.small (cnt μs) : ℕ) : K)⁻¹

/-- The decoupled nested sum over `K`. -/
noncomputable def algValueK : K :=
  ∑ μh ∈ boundedMS P.huge P.n, P.hugeWK K μh *
    ∑ μm ∈ boundedMS P.middle P.n, ∑ μs ∈ boundedMS P.small P.n,
      if μh.sum + μm.sum + μs.sum = P.n then
        (∏ r ∈ P.roughs, P.blockWK K r μh (μm.filter (· ∈ P.block r))) *
          P.smallWK K μh (fun d => D P.n (cnt (μm + μs)) d) μs
      else 0

/-- The DP table over `K`. -/
noncomputable def dpTableK (μh : Multiset ℕ) : AddMonoidAlgebra K Key :=
  truncT (P.n - μh.sum)
    ((∏ r ∈ P.roughs, P.tab (P.block r) (P.n - μh.sum) (P.blockWK K r μh)) *
      ∏ k ∈ P.small, P.tab {k} (P.n - μh.sum) (fun μ => ((zOn {k} (cnt μ) : ℕ) : K)⁻¹))

/-- **The dynamic program over `K`** (for `K = ZMod q`: the modular computation). -/
noncomputable def dpValueK : K :=
  ∑ μh ∈ boundedMS P.huge P.n, P.hugeWK K μh *
    readoutT (P.n - μh.sum) (fun v => (2 : K) ^ P.smallExp (cnt μh) v) (P.dpTableK K μh)

/-- The dynamic program computes the decoupled sum, over any field. -/
theorem dpValueK_eq_algValueK : P.dpValueK K = P.algValueK K := by
  unfold dpValueK algValueK
  refine sum_congr rfl fun μh hμh => ?_
  congr 1
  have hμh' := ((mem_boundedMS P.zero_notMem_huge).mp hμh).2
  have h0k : ∀ k ∈ P.small, 0 ∉ ({k} : Finset ℕ) := fun k hk => by
    rw [mem_small] at hk
    rw [mem_singleton]
    omega
  have hmid := P.truncT_prod_tab P.roughs P.block (fun r _ => P.zero_notMem_block r)
    P.block_pairwiseDisjoint (P.n - μh.sum) (fun r => P.blockWK K r μh)
  have hsm := P.truncT_prod_tab P.small (fun k => ({k} : Finset ℕ)) h0k
    P.singleton_pairwiseDisjoint (P.n - μh.sum) (fun k μ => ((zOn {k} (cnt μ) : ℕ) : K)⁻¹)
  rw [P.roughs_biUnion_block] at hmid
  rw [Finset.biUnion_singleton_eq_self] at hsm
  unfold dpTableK
  rw [← truncT_mul_truncT, hmid, hsm, readoutT_truncT le_rfl, tab_mul_tab, map_sum]
  simp_rw [map_sum, readoutT_single]
  have hmidsub := boundedMS_mono P.zero_notMem_middle (Nat.sub_le P.n μh.sum)
  have hsmsub := boundedMS_mono P.zero_notMem_small (Nat.sub_le P.n μh.sum)
  rw [← sum_subset hmidsub]
  · refine sum_congr rfl fun μm hμm => ?_
    rw [← sum_subset hsmsub]
    · refine sum_congr rfl fun μs hμs => ?_
      have hcond : (P.key (μm + μs)).1 = P.n - μh.sum ↔ μh.sum + μm.sum + μs.sum = P.n := by
        rw [key_fst, Multiset.sum_add]
        omega
      by_cases hc : (P.key (μm + μs)).1 = P.n - μh.sum
      · rw [ite_eq_left hc, ite_eq_left (hcond.mp hc)]
        unfold smallWK
        rw [P.smallExp_congr (cnt μh) (v := (P.key (μm + μs)).2)
          (v' := fun d => D P.n (cnt (μm + μs)) d) (fun d _ hd => by simp [key, hd]),
          ← P.zOn_small_eq_prod μs]
        push_cast
        rw [prod_inv_distrib]
        ring
      · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hcond.mpr h))]
    · intro μs hμs hμsn
      rw [ite_eq_right]
      intro h
      apply hμsn
      rw [mem_boundedMS P.zero_notMem_small] at hμs ⊢
      exact ⟨hμs.1, by omega⟩
  · intro μm hμm hμmn
    refine sum_eq_zero fun μs _ => ?_
    rw [ite_eq_right]
    intro h
    apply hμmn
    rw [mem_boundedMS P.zero_notMem_middle] at hμm ⊢
    exact ⟨hμm.1, by omega⟩

/-- The weight of a configuration over `K` is `n! · 2^{c(λ)} · z_λ⁻¹` (no invertibility
hypotheses are needed: `(a b)⁻¹ = a⁻¹ b⁻¹` holds in any field). -/
theorem config_weightK {μh μm μs : Multiset ℕ} (hz : P.InZones μh μm μs) :
    P.hugeWK K μh * ((∏ r ∈ P.roughs, P.blockWK K r μh (μm.filter (· ∈ P.block r))) *
        P.smallWK K μh (fun d => D P.n (cnt (μm + μs)) d) μs) =
      (P.n ! : K) * 2 ^ cClassical P.n (cnt (μh + μm + μs)) *
        ((zOn (range (P.n + 1)) (cnt (μh + μm + μs)) : ℕ) : K)⁻¹ := by
  have hm0 : cnt (μh + μm + μs) 0 = 0 := by
    simp only [cnt, Multiset.count_add]
    rw [count_eq_zero_of_forall_mem hz.1 P.zero_notMem_huge,
      count_eq_zero_of_forall_mem hz.2.1 P.zero_notMem_middle,
      count_eq_zero_of_forall_mem hz.2.2 P.zero_notMem_small]
  rw [P.exp_split, P.zOn_range_split _ hm0, hugePart_cnt hz, restrict_low_cnt hz,
    zOn_congr (s := P.huge) (m := cnt (μh + μm + μs)) (m' := cnt μh)
      (fun k hk => count_of_huge hz hk),
    zOn_congr (s := P.small) (m := cnt (μh + μm + μs)) (m' := cnt μs)
      (fun k hk => count_of_small hz hk)]
  simp only [restrict_block_cnt hz, zOn_block_cnt hz]
  unfold hugeWK blockWK smallWK
  push_cast
  simp only [pow_add, mul_inv, prod_mul_distrib, prod_inv_distrib, prod_pow_eq_pow_sum]
  ring

/-- Over any field, the decoupled sum is `∑_λ n! · 2^{c(λ)} · z_λ⁻¹`. -/
theorem algValueK_eq_sum :
    P.algValueK K = ∑ p : P.n.Partition,
      (P.n ! : K) * 2 ^ cClassical P.n (cnt p.parts) * ((zPart p : ℕ) : K)⁻¹ := by
  have hF : (∑ p : P.n.Partition,
      (P.n ! : K) * 2 ^ cClassical P.n (cnt p.parts) * ((zPart p : ℕ) : K)⁻¹) =
      ∑ p : P.n.Partition, (P.n ! : K) * 2 ^ cClassical P.n (cnt p.parts) *
        ((zOn (range (P.n + 1)) (cnt p.parts) : ℕ) : K)⁻¹ := rfl
  rw [hF, sum_partitions_eq_zones (P := P) (F := fun μ : Multiset ℕ =>
    (P.n ! : K) * 2 ^ cClassical P.n (cnt μ) * ((zOn (range (P.n + 1)) (cnt μ) : ℕ) : K)⁻¹)]
  unfold algValueK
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
  · exact P.config_weightK K ⟨((hH μh).mp hμh).1, ((hM μm).mp hμm).1, ((hS μs).mp hμs).1⟩
  · simp

/-- For a prime `q > n`, the decoupled sum over `ZMod q` is `(n! · g_n) mod q`. -/
theorem algValueK_zmod (q : ℕ) [Fact q.Prime] (hq : P.n < q) :
    P.algValueK (ZMod q) = ((P.n ! * numGraphs (Fin P.n) : ℕ) : ZMod q) := by
  rw [algValueK_eq_sum, factorial_mul_numGraphs, Nat.cast_sum]
  refine sum_congr rfl fun p _ => ?_
  have hdvd := zPart_dvd_factorial p
  have hz : ((zPart p : ℕ) : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hqz
    have := (Nat.Prime.dvd_factorial (Fact.out : q.Prime)).mp (hqz.trans hdvd)
    omega
  push_cast
  rw [Nat.cast_div hdvd hz]
  change _ = _ / _ * 2 ^ cClassical P.n (cnt p.parts)
  ring

/-- **The modular dynamic program is correct**: for every prime `q > n`, the DP over `ZMod q`
returns `(n! · g_n) mod q`. -/
theorem dpValueK_zmod (q : ℕ) [Fact q.Prime] (hq : P.n < q) :
    P.dpValueK (ZMod q) = ((P.n ! * numGraphs (Fin P.n) : ℕ) : ZMod q) := by
  rw [dpValueK_eq_algValueK, algValueK_zmod P q hq]

end AlgParams

/-! ### Chinese remainder reconstruction -/

/-- Congruence modulo each of finitely many distinct primes gives congruence modulo their
product. -/
theorem modEq_prod_of_primes (qs : Finset ℕ) (hqs : ∀ q ∈ qs, q.Prime) {a b : ℕ}
    (h : ∀ q ∈ qs, a ≡ b [MOD q]) : a ≡ b [MOD ∏ q ∈ qs, q] := by
  induction qs using Finset.induction_on with
  | empty => simp [Nat.modEq_one]
  | insert q qs hq ih =>
    rw [prod_insert hq]
    have hcop : Nat.Coprime q (∏ r ∈ qs, r) := Nat.coprime_prod_right_iff.mpr fun r hr =>
      (Nat.coprime_primes (hqs q (mem_insert_self _ _)) (hqs r (mem_insert_of_mem hr))).mpr
        (fun h => hq (h ▸ hr))
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
      ⟨h q (mem_insert_self _ _), ih (fun r hr => hqs r (mem_insert_of_mem hr))
        (fun r hr => h r (mem_insert_of_mem hr))⟩

namespace AlgParams

variable (P : AlgParams)

/-- **Correctness of the CRT reconstruction.** Let `qs` be distinct primes `> n` with
`n! · g_n < ∏ q`.  If `x < ∏ q` agrees modulo every `q ∈ qs` with the output of the modular
dynamic program, then `x = n! · g_n`. -/
theorem crt_correct (qs : Finset ℕ) (hqs : ∀ q ∈ qs, q.Prime ∧ P.n < q) (x : ℕ)
    (hx : x < ∏ q ∈ qs, q) (hN : P.n ! * numGraphs (Fin P.n) < ∏ q ∈ qs, q)
    (hres : ∀ q (hq : q ∈ qs), haveI := Fact.mk (hqs q hq).1;
      (x : ZMod q) = P.dpValueK (ZMod q)) :
    x = P.n ! * numGraphs (Fin P.n) := by
  have hmod : ∀ q ∈ qs, x ≡ P.n ! * numGraphs (Fin P.n) [MOD q] := by
    intro q hq
    have := Fact.mk (hqs q hq).1
    have h := hres q hq
    rw [P.dpValueK_zmod q (hqs q hq).2] at h
    exact (ZMod.natCast_eq_natCast_iff _ _ q).mp h
  have hprod := modEq_prod_of_primes qs (fun q hq => (hqs q hq).1) hmod
  rw [Nat.ModEq, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hN] at hprod
  exact hprod

end AlgParams

/-! ### The bound `n! · g_n ≤ 2^{n²}` and CRT with a plain bound on the primes -/

/-- There are exactly `2^{C(|α|,2)}` labelled simple graphs on `α`. -/
theorem card_simpleGraph (α : Type*) [Fintype α] :
    Nat.card (SimpleGraph α) = 2 ^ (Fintype.card α).choose 2 := by
  classical
  rw [Nat.card_congr graphEquivEdgeSets, Nat.card_eq_fintype_card, Fintype.card_set]
  congr 1
  convert Sym2.card_subtype_not_diag

/-- **`g_n ≤ 2^{C(n,2)}`**: there are at most as many isomorphism classes as labelled graphs. -/
theorem numGraphs_le (α : Type*) [Fintype α] :
    numGraphs α ≤ 2 ^ (Fintype.card α).choose 2 := by
  classical
  rw [← card_simpleGraph]
  exact Nat.card_le_card_of_surjective
    (Quotient.mk (MulAction.orbitRel (Equiv.Perm α) (SimpleGraph α))) Quotient.mk_surjective

theorem numGraphs_fin_le (n : ℕ) : numGraphs (Fin n) ≤ 2 ^ n.choose 2 := by
  simpa using numGraphs_le (Fin n)

/-- `n! ≤ 2^{C(n,2)}`, since `k ≤ 2^{k-1}`. -/
theorem factorial_le_two_pow_choose (n : ℕ) : n ! ≤ 2 ^ n.choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hc : (n + 1).choose 2 = n + n.choose 2 := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.choose_succ_succ', Nat.choose_one_right]
    rw [Nat.factorial_succ, hc, pow_add]
    exact Nat.mul_le_mul (Nat.lt_two_pow_self) ih

/-- **`n! · g_n ≤ 2^{n²}`** (the bound used to choose the CRT primes). -/
theorem factorial_mul_numGraphs_le (n : ℕ) : n ! * numGraphs (Fin n) ≤ 2 ^ (n * n) := by
  have h3 : 2 * n.choose 2 ≤ n * n := by
    rw [← two_mul_choose_two_add n]
    exact Nat.le_add_right _ _
  calc n ! * numGraphs (Fin n) ≤ 2 ^ n.choose 2 * 2 ^ n.choose 2 :=
        Nat.mul_le_mul (factorial_le_two_pow_choose n) (numGraphs_fin_le n)
    _ = 2 ^ (2 * n.choose 2) := by rw [← pow_add, two_mul]
    _ ≤ 2 ^ (n * n) := Nat.pow_le_pow_right (by norm_num) h3

namespace AlgParams

variable (P : AlgParams)

/-- **CRT reconstruction with a plain bound on the primes.** Let `qs` be distinct primes `> n`
whose product exceeds `2^{n²}`.  If `x < ∏ q` agrees modulo every `q ∈ qs` with the output of the
modular dynamic program, then `x = n! · g_n`. -/
theorem crt_correct_of_bound (qs : Finset ℕ) (hqs : ∀ q ∈ qs, q.Prime ∧ P.n < q) (x : ℕ)
    (hx : x < ∏ q ∈ qs, q) (hbound : 2 ^ (P.n * P.n) < ∏ q ∈ qs, q)
    (hres : ∀ q (hq : q ∈ qs), haveI := Fact.mk (hqs q hq).1;
      (x : ZMod q) = P.dpValueK (ZMod q)) :
    x = P.n ! * numGraphs (Fin P.n) :=
  P.crt_correct qs hqs x hx ((factorial_mul_numGraphs_le P.n).trans_lt hbound) hres

/-- End-to-end CRT correctness instantiated with the explicit prime set `crtPrimes n`
(primes in `(n, 2n³+3]`, whose product exceeds `2^(n²)` by `prod_crtPrimes_gt`).
No prime set is assumed: the moduli are constructed. -/
theorem crt_correct_of_crtPrimes (x : ℕ) (hx : x < ∏ q ∈ crtPrimes P.n, q)
    (hres : ∀ q (hq : q ∈ crtPrimes P.n), haveI := Fact.mk (mem_crtPrimes.mp hq).2.2;
      (x : ZMod q) = P.dpValueK (ZMod q)) :
    x = P.n ! * numGraphs (Fin P.n) :=
  P.crt_correct_of_bound (crtPrimes P.n)
    (fun q hq => ⟨(mem_crtPrimes.mp hq).2.2, (mem_crtPrimes.mp hq).1⟩) x hx
    (by simpa [sq] using prod_crtPrimes_gt P.n) hres

end AlgParams

end GraphProof
