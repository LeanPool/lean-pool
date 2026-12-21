/-
Copyright (c) 2026 danil179. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: danil179
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Defs
public import LeanPool.GraphCounting.Algorithm

/-!
# Tier 2: correctness of the Section 4 algorithm (stage 2: the dynamic program)

A DP table is a finitely supported function on states `(s, v)` — `s` the sum of the parts
processed so far, `v d = D_d` for `d ≤ A` — i.e. an element of the additive monoid algebra
`K[ℕ × (ℕ → ℕ)]`.  Multiplication of tables is the DP's convolution (entries with the same state
are merged automatically), `truncT N` drops the states with `s > N` (as the Python prototype does
after every step), and `readoutT N g` reads the entries with `s = N`, weighted by the closing
factor `g v`.

* `truncT_prod_tab`: after truncation, the product of the tables of pairwise disjoint blocks is
  the table of their union, weighted by the product of the block weights.
* `dpValue_eq_algValue`: the dynamic program (tables `T_r` for the middle blocks, one table per
  small part `k`, truncation, readout) computes `algValue`, hence `n! · g_n`.
-/

@[expose] public section

open Finset
open scoped Nat

namespace GraphProof

/-- DP states `(s, v)`. -/
abbrev Key := ℕ × (ℕ → ℕ)

section Tables

variable {K : Type*} [CommSemiring K]

/-- Truncation: keep the states with `s ≤ N`. -/
noncomputable def truncT (N : ℕ) : AddMonoidAlgebra K Key →+ AddMonoidAlgebra K Key where
  toFun X := AddMonoidAlgebra.ofCoeff (X.coeff.filter (fun k => k.1 ≤ N))
  map_zero' := by
    rw [← AddMonoidAlgebra.coeff_inj]
    simp only [AddMonoidAlgebra.coeff_zero]
    exact Finsupp.filter_zero _
  map_add' X Y := by
    rw [← AddMonoidAlgebra.coeff_inj, AddMonoidAlgebra.coeff_add, Finsupp.filter_add]
    rfl

/-- Readout: the entries with `s = N`, weighted by `g v`. -/
noncomputable def readoutT (N : ℕ) (g : (ℕ → ℕ) → K) : AddMonoidAlgebra K Key →+ K where
  toFun X := X.coeff.sum (fun k c => if k.1 = N then c * g k.2 else 0)
  map_zero' := by simp
  map_add' X Y := by
    rw [AddMonoidAlgebra.coeff_add]
    exact Finsupp.sum_add_index' (fun k => by simp) (fun k c d => by split_ifs <;> ring)

theorem truncT_single (N : ℕ) (k : Key) (c : K) :
    truncT N (AddMonoidAlgebra.single k c) =
      if k.1 ≤ N then AddMonoidAlgebra.single k c else 0 := by
  rw [← AddMonoidAlgebra.coeff_inj]
  change (Finsupp.single k c).filter (fun k => k.1 ≤ N) = _
  split_ifs with h
  · rw [Finsupp.filter_single_of_pos (fun k : Key => k.1 ≤ N) h]
    rfl
  · rw [Finsupp.filter_single_of_neg (fun k : Key => k.1 ≤ N) h]
    simp

theorem readoutT_single (N : ℕ) (g : (ℕ → ℕ) → K) (k : Key) (c : K) :
    readoutT N g (AddMonoidAlgebra.single k c) = if k.1 = N then c * g k.2 else 0 := by
  change (Finsupp.single k c).sum (fun k c => if k.1 = N then c * g k.2 else 0) = _
  rw [Finsupp.sum_single_index (by simp)]

/-- Intermediate truncations do not change the truncated product. -/
theorem truncT_mul_truncT (N : ℕ) (X Y : AddMonoidAlgebra K Key) :
    truncT N (truncT N X * truncT N Y) = truncT N (X * Y) := by
  induction X using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add X₁ X₂ h₁ h₂ => simp only [map_add, add_mul, h₁, h₂]
  | single a c =>
    induction Y using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add Y₁ Y₂ h₁ h₂ => simp only [map_add, mul_add, h₁, h₂]
    | single b d =>
      rw [truncT_single N a, truncT_single N b, AddMonoidAlgebra.single_mul_single,
        truncT_single N (a + b)]
      by_cases ha : a.1 ≤ N
      · by_cases hb : b.1 ≤ N
        · rw [ite_eq_left ha, ite_eq_left hb, AddMonoidAlgebra.single_mul_single, truncT_single]
        · rw [ite_eq_left ha, ite_eq_right hb, mul_zero, map_zero,
            ite_eq_right (by simp only [Prod.fst_add]; omega)]
      · rw [ite_eq_right ha, zero_mul, map_zero, ite_eq_right (by simp only [Prod.fst_add]; omega)]

/-- Reading out at `s = N` ignores truncation at any `M ≥ N`. -/
theorem readoutT_truncT {N M : ℕ} (h : N ≤ M) (g : (ℕ → ℕ) → K) (X : AddMonoidAlgebra K Key) :
    readoutT N g (truncT M X) = readoutT N g X := by
  induction X using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add X Y hX hY => simp only [map_add, hX, hY]
  | single k c =>
    rw [truncT_single]
    split_ifs with hk
    · rfl
    · rw [map_zero, readoutT_single, ite_eq_right (by omega)]

end Tables

/-! ### Block tables -/

theorem D_cnt_add (N : ℕ) (μ ν : Multiset ℕ) (d : ℕ) :
    D N (cnt (μ + ν)) d = D N (cnt μ) d + D N (cnt ν) d := by
  unfold D cnt
  simp only [Multiset.count_add]
  exact sum_add_distrib

theorem boundedMS_empty (N : ℕ) : boundedMS ∅ N = {0} := by
  ext μ
  rw [mem_boundedMS (by simp), mem_singleton]
  constructor
  · rintro ⟨h, -⟩
    exact Multiset.eq_zero_of_forall_notMem (fun x hx => by simpa using h x hx)
  · rintro rfl
    simp

theorem filter_add_filter_of_disjoint {B B' : Finset ℕ} (hd : Disjoint B B') {ρ : Multiset ℕ}
    (hρ : ∀ x ∈ ρ, x ∈ B ∪ B') : ρ.filter (· ∈ B) + ρ.filter (· ∈ B') = ρ := by
  ext k
  simp only [Multiset.count_add, Multiset.count_filter]
  by_cases hk : k ∈ ρ
  · have hu := hρ k hk
    rw [mem_union] at hu
    by_cases h1 : k ∈ B
    · have h2 : k ∉ B' := disjoint_left.mp hd h1
      simp [h1, h2]
    · have h2 : k ∈ B' := hu.resolve_left h1
      simp [h1, h2]
  · rw [Multiset.count_eq_zero.mpr hk]
    simp

theorem filter_add_of_disjoint {B B' : Finset ℕ} (hd : Disjoint B B') {μ ν : Multiset ℕ}
    (hμ : ∀ x ∈ μ, x ∈ B) (hν : ∀ x ∈ ν, x ∈ B') :
    (μ + ν).filter (· ∈ B) = μ ∧ (μ + ν).filter (· ∈ B') = ν := by
  rw [Multiset.filter_add, Multiset.filter_add, Multiset.filter_eq_self.mpr hμ,
    Multiset.filter_eq_nil.mpr (fun a ha => disjoint_right.mp hd (hν a ha)),
    Multiset.filter_eq_nil.mpr (fun a ha => disjoint_left.mp hd (hμ a ha)),
    Multiset.filter_eq_self.mpr hν]
  simp

namespace AlgParams

variable (P : AlgParams)

/-- The DP state of a multiset of parts: its sum and its `D_d` for `d ≤ A`. -/
def key (μ : Multiset ℕ) : Key := (μ.sum, fun d => if d ≤ P.A then D P.n (cnt μ) d else 0)

theorem key_fst (μ : Multiset ℕ) : (P.key μ).1 = μ.sum := rfl

theorem key_add (μ ν : Multiset ℕ) : P.key (μ + ν) = P.key μ + P.key ν := by
  unfold key
  refine Prod.ext (Multiset.sum_add μ ν) (funext fun d => ?_)
  simp only [Prod.snd_add, Pi.add_apply]
  split_ifs
  · exact D_cnt_add _ _ _ _
  · rfl

theorem key_zero : P.key 0 = 0 := by
  unfold key
  refine Prod.ext (by simp) (funext fun d => ?_)
  simp [D, cnt]

variable {K : Type*} [CommSemiring K]

/-- The table of a block `B`: one entry per multiset of parts from `B` with sum `≤ N`, at its
state, with weight `f μ`. -/
noncomputable def tab (B : Finset ℕ) (N : ℕ) (f : Multiset ℕ → K) : AddMonoidAlgebra K Key :=
  ∑ μ ∈ boundedMS B N, AddMonoidAlgebra.single (P.key μ) (f μ)

theorem truncT_tab {B : Finset ℕ} (h0 : 0 ∉ B) (N : ℕ) (f : Multiset ℕ → K) :
    truncT N (P.tab B N f) = P.tab B N f := by
  unfold tab
  rw [map_sum]
  refine sum_congr rfl fun μ hμ => ?_
  rw [truncT_single]
  exact ite_eq_left ((mem_boundedMS h0).mp hμ).2

theorem tab_mul_tab (B B' : Finset ℕ) (N : ℕ) (f g : Multiset ℕ → K) :
    P.tab B N f * P.tab B' N g =
      ∑ μ ∈ boundedMS B N, ∑ ν ∈ boundedMS B' N,
        AddMonoidAlgebra.single (P.key (μ + ν)) (f μ * g ν) := by
  unfold tab
  rw [sum_mul_sum]
  refine sum_congr rfl fun μ _ => sum_congr rfl fun ν _ => ?_
  rw [AddMonoidAlgebra.single_mul_single, P.key_add]

/-- **Union lemma.** For disjoint blocks, the truncated product of their tables is the table
of the union, weighted by the product of the weights of the two pieces. -/
theorem truncT_tab_mul_tab {B B' : Finset ℕ} (h0 : 0 ∉ B) (h0' : 0 ∉ B') (hd : Disjoint B B')
    (N : ℕ) (f g : Multiset ℕ → K) :
    truncT N (P.tab B N f * P.tab B' N g) =
      P.tab (B ∪ B') N (fun ρ => f (ρ.filter (· ∈ B)) * g (ρ.filter (· ∈ B'))) := by
  have h0u : 0 ∉ B ∪ B' := by
    rw [mem_union]
    tauto
  rw [tab_mul_tab, map_sum]
  simp_rw [map_sum, truncT_single]
  rw [← sum_product' (boundedMS B N) (boundedMS B' N)
    (fun μ ν => if (P.key (μ + ν)).1 ≤ N then
      AddMonoidAlgebra.single (P.key (μ + ν)) (f μ * g ν) else 0), ← sum_filter]
  unfold tab
  refine sum_nbij' (fun x => x.1 + x.2) (fun ρ => (ρ.filter (· ∈ B), ρ.filter (· ∈ B')))
    ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem_filter, mem_product, mem_boundedMS h0, mem_boundedMS h0', key_fst] at hx
    rw [mem_boundedMS h0u]
    refine ⟨fun y hy => ?_, hx.2⟩
    rw [Multiset.mem_add] at hy
    rw [mem_union]
    rcases hy with hy | hy
    · exact Or.inl (hx.1.1.1 y hy)
    · exact Or.inr (hx.1.2.1 y hy)
  · intro ρ hρ
    rw [mem_boundedMS h0u] at hρ
    have hsplit := filter_add_filter_of_disjoint hd hρ.1
    have hsum := congrArg Multiset.sum hsplit
    rw [Multiset.sum_add] at hsum
    rw [mem_filter, mem_product, mem_boundedMS h0, mem_boundedMS h0', key_fst]
    dsimp only
    refine ⟨⟨⟨fun y hy => (Multiset.mem_filter.mp hy).2, by omega⟩,
      ⟨fun y hy => (Multiset.mem_filter.mp hy).2, by omega⟩⟩, ?_⟩
    rw [hsplit]
    exact hρ.2
  · intro x hx
    rw [mem_filter, mem_product, mem_boundedMS h0, mem_boundedMS h0'] at hx
    obtain ⟨h1, h2⟩ := filter_add_of_disjoint hd hx.1.1.1 hx.1.2.1
    exact Prod.ext h1 h2
  · intro ρ hρ
    rw [mem_boundedMS h0u] at hρ
    exact filter_add_filter_of_disjoint hd hρ.1
  · intro x hx
    rw [mem_filter, mem_product, mem_boundedMS h0, mem_boundedMS h0'] at hx
    obtain ⟨h1, h2⟩ := filter_add_of_disjoint hd hx.1.1.1 hx.1.2.1
    dsimp only
    rw [h1, h2]

/-- **Block lemma.** After truncation, the product of the tables of pairwise disjoint blocks
is the table of their union, weighted by the product of the block weights. -/
theorem truncT_prod_tab {ι : Type*} (I : Finset ι) (B : ι → Finset ℕ)
    (h0 : ∀ i ∈ I, 0 ∉ B i) (hdisj : (I : Set ι).PairwiseDisjoint B) (N : ℕ)
    (f : ι → Multiset ℕ → K) :
    truncT N (∏ i ∈ I, P.tab (B i) N (f i)) =
      P.tab (I.biUnion B) N (fun ρ => ∏ i ∈ I, f i (ρ.filter (· ∈ B i))) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [prod_empty, biUnion_empty]
    rw [tab, boundedMS_empty, sum_singleton, P.key_zero, AddMonoidAlgebra.one_def,
      truncT_single]
    exact ite_eq_left (Nat.zero_le N)
  | insert a I ha ih =>
    have h0a : 0 ∉ B a := h0 a (mem_insert_self a I)
    have h0I : ∀ i ∈ I, 0 ∉ B i := fun i hi => h0 i (mem_insert_of_mem hi)
    have hdI : (I : Set ι).PairwiseDisjoint B :=
      hdisj.subset (by intro x hx; exact mem_insert_of_mem hx)
    have hdisjA : Disjoint (B a) (I.biUnion B) := by
      rw [disjoint_biUnion_right]
      intro i hi
      exact hdisj (mem_insert_self a I) (mem_insert_of_mem hi) (fun h => ha (h ▸ hi))
    have h0U : 0 ∉ I.biUnion B := by
      simp only [mem_biUnion, not_exists, not_and]
      exact fun i hi => h0I i hi
    rw [prod_insert ha, ← truncT_mul_truncT, P.truncT_tab h0a, ih h0I hdI,
      P.truncT_tab_mul_tab h0a h0U hdisjA, biUnion_insert]
    unfold tab
    refine sum_congr rfl fun ρ _ => ?_
    dsimp only
    rw [prod_insert ha]
    congr 2
    refine prod_congr rfl fun i hi => ?_
    rw [Multiset.filter_filter]
    congr 1
    exact Multiset.filter_congr (fun x _ =>
      ⟨fun h => h.1, fun h => ⟨h, mem_biUnion.mpr ⟨i, hi, h⟩⟩⟩)

end AlgParams

/-! ### The dynamic program -/

namespace AlgParams

variable (P : AlgParams)

theorem roughs_biUnion_block : P.roughs.biUnion P.block = P.middle := by
  ext k
  simp only [mem_biUnion, mem_block, roughs, mem_image]
  constructor
  · rintro ⟨r, -, hk, -⟩
    exact hk
  · intro hk
    exact ⟨roughPart P.Y k, ⟨k, hk, rfl⟩, hk, rfl⟩

theorem block_pairwiseDisjoint : (P.roughs : Set ℕ).PairwiseDisjoint P.block := by
  intro r _ r' _ hrr'
  rw [Function.onFun, disjoint_left]
  intro k hk hk'
  rw [mem_block] at hk hk'
  exact hrr' (hk.2.symm.trans hk'.2)

theorem singleton_pairwiseDisjoint :
    (P.small : Set ℕ).PairwiseDisjoint (fun k => ({k} : Finset ℕ)) := by
  intro k _ k' _ hkk'
  simpa [Function.onFun] using hkk'

theorem boundedMS_mono {s : Finset ℕ} (hs : 0 ∉ s) {B N : ℕ} (h : B ≤ N) :
    boundedMS s B ⊆ boundedMS s N := by
  intro μ hμ
  rw [mem_boundedMS hs] at hμ ⊢
  exact ⟨hμ.1, hμ.2.trans h⟩

/-- The closing exponent only reads `v` on `[1, A]`. -/
theorem smallExp_congr (mh : ℕ → ℕ) {v v' : ℕ → ℕ}
    (h : ∀ d, 1 ≤ d → d ≤ P.A → v d = v' d) : P.smallExp mh v = P.smallExp mh v' := by
  have hA := P.hA2
  unfold smallExp
  have hs : ∑ d ∈ P.small, d.totient * (D P.n mh d + v d) ^ 2 =
      ∑ d ∈ P.small, d.totient * (D P.n mh d + v' d) ^ 2 :=
    sum_congr rfl fun d hd => by
      rw [mem_small] at hd
      rw [h d hd.1 hd.2]
  rw [hs, h 2 (by norm_num) hA, h 1 le_rfl (by omega)]

/-- The small-part factor `1/z_small` is the product of the one-part factors. -/
theorem zOn_small_eq_prod (μs : Multiset ℕ) :
    ∏ k ∈ P.small, zOn {k} (cnt (μs.filter (· ∈ ({k} : Finset ℕ)))) = zOn P.small (cnt μs) := by
  unfold zOn
  refine prod_congr rfl fun k _ => ?_
  rw [prod_singleton]
  simp [cnt]

/-- The DP table for the huge parts `λ_h`: product of the middle-block tables `T_r` and of the
one-part tables of the small parts `k ≤ A`, truncated at the remaining budget `n − |λ_h|`. -/
noncomputable def dpTable (μh : Multiset ℕ) : AddMonoidAlgebra ℚ Key :=
  truncT (P.n - μh.sum)
    ((∏ r ∈ P.roughs, P.tab (P.block r) (P.n - μh.sum) (P.blockW r μh)) *
      ∏ k ∈ P.small, P.tab {k} (P.n - μh.sum) (fun μ => ((zOn {k} (cnt μ) : ℕ) : ℚ)⁻¹))

/-- **The output of the dynamic program**: the outer loop over the huge parts, and the readout of
the DP table at `s = n − |λ_h|` with the closing factor `2^{E_small(v)}`. -/
noncomputable def dpValue : ℚ :=
  ∑ μh ∈ boundedMS P.huge P.n, P.hugeW μh *
    readoutT (P.n - μh.sum) (fun v => (2 : ℚ) ^ P.smallExp (cnt μh) v) (P.dpTable μh)

/-- **Stage 2: the dynamic program computes `algValue`.** -/
theorem dpValue_eq_algValue : P.dpValue = P.algValue := by
  unfold dpValue algValue
  refine sum_congr rfl fun μh hμh => ?_
  congr 1
  have hμh' := ((mem_boundedMS P.zero_notMem_huge).mp hμh).2
  have h0k : ∀ k ∈ P.small, 0 ∉ ({k} : Finset ℕ) := fun k hk => by
    rw [mem_small] at hk
    rw [mem_singleton]
    omega
  have hmid := P.truncT_prod_tab P.roughs P.block (fun r _ => P.zero_notMem_block r)
    P.block_pairwiseDisjoint (P.n - μh.sum) (fun r => P.blockW r μh)
  have hsm := P.truncT_prod_tab P.small (fun k => ({k} : Finset ℕ)) h0k
    P.singleton_pairwiseDisjoint (P.n - μh.sum) (fun k μ => ((zOn {k} (cnt μ) : ℕ) : ℚ)⁻¹)
  rw [P.roughs_biUnion_block] at hmid
  rw [Finset.biUnion_singleton_eq_self] at hsm
  unfold dpTable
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
        unfold smallW
        rw [P.smallExp_congr (cnt μh) (v := (P.key (μm + μs)).2)
          (v' := fun d => D P.n (cnt (μm + μs)) d) (fun d _ hd => by simp [key, hd]),
          ← P.zOn_small_eq_prod μs]
        push_cast
        rw [div_eq_mul_inv, prod_inv_distrib]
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

/-- **The dynamic program computes `n! · g_n`** (stages 1 and 2 together). -/
theorem dpValue_eq : P.dpValue = (P.n ! : ℚ) * numGraphs (Fin P.n) := by
  rw [dpValue_eq_algValue, algValue_eq]

end AlgParams

end GraphProof
