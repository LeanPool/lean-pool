/-
Copyright (c) 2026 danil179. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: danil179
-/
module

public import LeanPool.GraphCounting.Modular

/-!
# Tier 3, stage R1: cost model of the Section 4 algorithm and exact size bounds

The abstract step count `opCount P` follows the loop structure of the Python prototype.
For each huge configuration `λ_h`, the model charges for enumerating the smooth block `C_1`,
building and convolving the other block tables `T_r`, updating the DP table with each small
part, and closing it. The following results bound the table sizes and the modeled count.

* `card_support_truncT_prod_tab_le`, `card_support_dpTable_le`: every DP table (after any set of
  blocks has been processed) has at most `(n+1)^{A+1}` nonzero entries;
* `card_boundedMS_le_pow`: at most `(n+1)^{⌊n/(U+1)⌋}` huge configurations;
* `card_boundedMS_block_le`: every rough block table (`r ≠ 1`) has at most
  `∑_{t ≤ n/(Y+1)} p(t)` entries, `p` the partition function;
* `card_boundedMS_le_prod`: the smooth block table has at most `(n+1)^{|C_1|}` entries;
* `opCount_le`: the resulting bound on `opCount`.

`opCount_le_of_block` gives the same bound for any per-block bound `B`. Stage R2 in
`Asymptotic.lean` uses an elementary block bound to derive `opCount ≤ 2^{O(√n / log n)}`.

Stage R3 defines formulas for a logarithmic-cost RAM model (Cook–Reckhow 1973,
Aho–Hopcroft–Ullman 1974) with balanced-BST tables, prime generation, CRT, and exact division.
The count `enumSteps` describes calls and branches of the executable list enumerator `enumMS`.
The formal resource results bound the charge `totalBitCost` and storage formula `spaceBits`.
-/

@[expose] public section

open Finset
open scoped Nat

namespace GraphProof

/-! ### Counting bounded multisets -/

theorem card_le_sum_of_one_le {μ : Multiset ℕ} (h : ∀ x ∈ μ, 1 ≤ x) :
    Multiset.card μ ≤ μ.sum := by
  induction μ using Multiset.induction with
  | empty => simp
  | cons a μ ih =>
    rw [Multiset.card_cons, Multiset.sum_cons]
    have ha := h a (Multiset.mem_cons_self a μ)
    have := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    omega

theorem count_mul_le_sum (μ : Multiset ℕ) (k : ℕ) : μ.count k * k ≤ μ.sum := by
  have h := Multiset.le_count_iff_replicate_le.mp (le_refl (μ.count k))
  obtain ⟨ν, hν⟩ := Multiset.le_iff_exists_add.mp h
  conv_rhs => rw [hν]
  rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]
  omega

theorem sum_filter_le_sum (μ : Multiset ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (μ.filter p).sum ≤ μ.sum := by
  conv_rhs => rw [← Multiset.filter_add_not p μ]
  rw [Multiset.sum_add]
  omega

theorem sum_count_le_card (s : Finset ℕ) (μ : Multiset ℕ) :
    ∑ k ∈ s, μ.count k ≤ Multiset.card μ := by
  induction μ using Multiset.induction with
  | empty => simp
  | cons a μ ih =>
    simp only [Multiset.count_cons, sum_add_distrib, Multiset.card_cons]
    have h1 : ∑ k ∈ s, (if k = a then 1 else 0) ≤ 1 := by
      rw [sum_ite_eq']
      split_ifs <;> simp
    omega

/-- **Product bound**: `|{μ ⊆ S, Σμ ≤ N}| ≤ ∏_{k ∈ S} (N/k + 1)`. -/
theorem card_boundedMS_le_prod (S : Finset ℕ) (hS : 0 ∉ S) (N : ℕ) :
    (boundedMS S N).card ≤ ∏ k ∈ S, (N / k + 1) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [boundedMS_empty]
    simp
  | insert a S ha ih =>
    have ha0 : a ≠ 0 := fun h => hS (h ▸ mem_insert_self a S)
    have hS0 : 0 ∉ S := fun h => hS (mem_insert_of_mem h)
    rw [prod_insert ha]
    calc (boundedMS (insert a S) N).card
        ≤ ((range (N / a + 1)) ×ˢ boundedMS S N).card := by
          refine card_le_card_of_injOn (fun μ => (μ.count a, μ.filter (· ≠ a))) ?_ ?_
          · intro μ hμ
            rw [mem_coe, mem_boundedMS hS] at hμ
            rw [mem_coe]
            dsimp only
            rw [mem_product, mem_range, mem_boundedMS hS0]
            refine ⟨?_, fun x hx => ?_, (sum_filter_le_sum μ _).trans hμ.2⟩
            · have h1 := count_mul_le_sum μ a
              have h2 : μ.count a ≤ N / a :=
                (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero ha0)).mpr (h1.trans hμ.2)
              omega
            · rw [Multiset.mem_filter] at hx
              have := hμ.1 x hx.1
              rw [mem_insert] at this
              exact this.resolve_left hx.2
          · intro μ _ ν _ h
            simp only [Prod.mk.injEq] at h
            ext k
            by_cases hk : k = a
            · rw [hk]
              exact h.1
            · have h2 := congrArg (Multiset.count k) h.2
              rwa [Multiset.count_filter_of_pos (p := fun x => x ≠ a) hk,
                Multiset.count_filter_of_pos (p := fun x => x ≠ a) hk] at h2
      _ = (N / a + 1) * (boundedMS S N).card := by rw [card_product, card_range]
      _ ≤ (N / a + 1) * ∏ k ∈ S, (N / k + 1) := Nat.mul_le_mul_left _ (ih hS0)

/-- A fixed element of a nonempty multiset (used to peel off one part). -/
noncomputable def pick (μ : Multiset ℕ) : ℕ :=
  if h : μ = 0 then 0 else Classical.choose (Multiset.exists_mem_of_ne_zero h)

theorem pick_mem {μ : Multiset ℕ} (h : μ ≠ 0) : pick μ ∈ μ := by
  unfold pick
  rw [dite_eq_right h]
  exact Classical.choose_spec (Multiset.exists_mem_of_ne_zero h)

/-- **Few-parts bound**: if every element of `S` exceeds `L`, then
`|{μ ⊆ S, Σμ ≤ N}| ≤ (|S| + 1)^{⌊N/(L+1)⌋}`. -/
theorem card_boundedMS_le_pow (S : Finset ℕ) (L : ℕ) (hS : ∀ k ∈ S, L < k) (N : ℕ) :
    (boundedMS S N).card ≤ (S.card + 1) ^ (N / (L + 1)) := by
  have hS0 : 0 ∉ S := fun h => by have := hS 0 h; omega
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    by_cases hN : N < L + 1
    · have hsub : boundedMS S N ⊆ {0} := by
        intro μ hμ
        rw [mem_boundedMS hS0] at hμ
        rw [mem_singleton]
        apply Multiset.eq_zero_of_forall_notMem
        intro x hx
        have h1 := hS x (hμ.1 x hx)
        have h2 := Multiset.le_sum_of_mem hx
        omega
      calc (boundedMS S N).card ≤ ({0} : Finset (Multiset ℕ)).card := card_le_card hsub
        _ = 1 := card_singleton _
        _ ≤ _ := Nat.one_le_pow _ _ (by omega)
    · push Not at hN
      have hrec := ih (N - (L + 1)) (by omega)
      have hdiv : N / (L + 1) = (N - (L + 1)) / (L + 1) + 1 := by
        conv_lhs => rw [show N = N - (L + 1) + (L + 1) by omega]
        exact Nat.add_div_right _ (by omega)
      set k := (N - (L + 1)) / (L + 1)
      have hcard : (boundedMS S N).card ≤
          (Finset.insertNone (S ×ˢ boundedMS S (N - (L + 1)))).card := by
        refine card_le_card_of_injOn
          (fun μ => if μ = 0 then none else some (pick μ, μ.erase (pick μ))) ?_ ?_
        · intro μ hμ
          rw [mem_coe, mem_boundedMS hS0] at hμ
          rw [mem_coe, Finset.mem_insertNone]
          intro x hx
          dsimp only at hx
          split_ifs at hx with h0
          · simp at hx
          · simp only [Option.mem_def, Option.some.injEq] at hx
            subst hx
            have hpm := pick_mem h0
            rw [mem_product, mem_boundedMS hS0]
            refine ⟨hμ.1 _ hpm, fun y hy => hμ.1 y (Multiset.mem_of_mem_erase hy), ?_⟩
            have hsum := Multiset.sum_erase hpm
            have hp := hS _ (hμ.1 _ hpm)
            dsimp only
            omega
        · intro μ _ ν _ h
          by_cases hμ0 : μ = 0
          · by_cases hν0 : ν = 0
            · rw [hμ0, hν0]
            · simp [hμ0, hν0] at h
          · by_cases hν0 : ν = 0
            · simp [hμ0, hν0] at h
            · simp only [hμ0, hν0, ite_false, Option.some.injEq, Prod.mk.injEq] at h
              rw [← Multiset.cons_erase (pick_mem hμ0), ← Multiset.cons_erase (pick_mem hν0),
                h.2, h.1]
      rw [Finset.card_insertNone, card_product] at hcard
      rw [hdiv, pow_succ]
      calc (boundedMS S N).card ≤ S.card * (boundedMS S (N - (L + 1))).card + 1 := hcard
        _ ≤ S.card * (S.card + 1) ^ k + 1 := by
          have := Nat.mul_le_mul_left S.card hrec
          omega
        _ ≤ (S.card + 1) ^ k * (S.card + 1) := by
          have := Nat.one_le_pow k (S.card + 1) (by omega)
          nlinarith

/-- `|{μ ⊆ [1,T], Σμ ≤ T}| ≤ ∑_{t ≤ T} p(t)`. -/
theorem card_boundedMS_Icc_le (T : ℕ) :
    (boundedMS (Icc 1 T) T).card ≤ ∑ t ∈ range (T + 1), Fintype.card t.Partition := by
  unfold boundedMS
  refine (card_filter_le _ _).trans (card_biUnion_le.trans (sum_le_sum fun t _ => ?_))
  exact card_image_le.trans (by rw [card_univ])

/-! ### Rough parts -/

theorem roughPart_ne_zero (Y k : ℕ) : roughPart Y k ≠ 0 := by
  unfold roughPart
  rw [Finsupp.prod]
  refine prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ ?_
  rw [Finsupp.support_filter, mem_filter, Nat.support_factorization] at hp
  exact (Nat.prime_of_mem_primeFactors hp.1).ne_zero

theorem roughPart_dvd (Y : ℕ) {k : ℕ} (hk : k ≠ 0) : roughPart Y k ∣ k := by
  rw [← Nat.factorization_le_iff_dvd (roughPart_ne_zero Y k) hk, factorization_roughPart,
    Finsupp.le_def]
  intro p
  rw [Finsupp.filter_apply]
  split_ifs <;> simp

theorem lt_roughPart_of_ne_one {Y k : ℕ} (h : roughPart Y k ≠ 1) : Y < roughPart Y k := by
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h
  have hpos : 0 < (roughPart Y k).factorization p :=
    hp.factorization_pos_of_dvd (roughPart_ne_zero Y k) hpd
  rw [factorization_roughPart, Finsupp.filter_apply] at hpos
  split_ifs at hpos with hYp
  · exact lt_of_lt_of_le hYp (Nat.le_of_dvd (Nat.pos_of_ne_zero (roughPart_ne_zero Y k)) hpd)
  · simp at hpos

namespace AlgParams

variable (P : AlgParams)

theorem dvd_of_mem_block {r k : ℕ} (hk : k ∈ P.block r) : r ∣ k := by
  rw [mem_block, mem_middle] at hk
  rw [← hk.2]
  exact roughPart_dvd P.Y (by omega)

theorem lt_of_mem_roughs {r : ℕ} (hr : r ∈ P.roughs) (hr1 : r ≠ 1) : P.Y < r := by
  rw [roughs, mem_image] at hr
  obtain ⟨k, -, rfl⟩ := hr
  exact lt_roughPart_of_ne_one hr1

theorem map_div_map_mul {r : ℕ} {ρ : Multiset ℕ} (hρ : ∀ x ∈ ρ, x ∈ P.block r) :
    (ρ.map (· / r)).map (· * r) = ρ := by
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id ρ]
  exact Multiset.map_congr rfl fun x hx => Nat.div_mul_cancel (P.dvd_of_mem_block (hρ x hx))

/-- **Rough block tables are small**: for `r ≠ 1`, dividing every part by `r > Y` embeds the
table into `{μ ⊆ [1, T], Σμ ≤ T}` with `T = ⌊n/(Y+1)⌋`. -/
theorem card_boundedMS_block_le_Icc {r : ℕ} (hr : r ∈ P.roughs) (hr1 : r ≠ 1) {N : ℕ}
    (hN : N ≤ P.n) :
    (boundedMS (P.block r) N).card ≤
      (boundedMS (Icc 1 (P.n / (P.Y + 1))) (P.n / (P.Y + 1))).card := by
  have hYr := P.lt_of_mem_roughs hr hr1
  have hr0 : 0 < r := by omega
  have h0 : 0 ∉ P.block r := P.zero_notMem_block r
  have hT : N / r ≤ P.n / (P.Y + 1) :=
    (Nat.div_le_div_right hN).trans (Nat.div_le_div_left hYr (by omega))
  calc (boundedMS (P.block r) N).card ≤ (boundedMS (Icc 1 (N / r)) (N / r)).card := by
        refine card_le_card_of_injOn (fun μ => μ.map (· / r)) ?_ ?_
        · intro μ hμ
          rw [mem_coe, mem_boundedMS h0] at hμ
          rw [mem_coe, mem_boundedMS (by simp)]
          have hsum : (μ.map (· / r)).sum * r = μ.sum := by
            rw [← Multiset.sum_map_mul_right]
            congr 1
            conv_rhs => rw [← Multiset.map_id μ]
            exact Multiset.map_congr rfl fun x hx =>
              Nat.div_mul_cancel (P.dvd_of_mem_block (hμ.1 x hx))
          refine ⟨fun y hy => ?_, ?_⟩
          · rw [Multiset.mem_map] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            have hxb := hμ.1 x hx
            have hdvd := P.dvd_of_mem_block hxb
            rw [mem_block, mem_middle] at hxb
            rw [mem_Icc]
            exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hr0,
              Nat.div_le_div_right ((Multiset.le_sum_of_mem hx).trans hμ.2)⟩
          · rw [Nat.le_div_iff_mul_le hr0, hsum]
            exact hμ.2
        · intro μ hμ ν hν h
          rw [mem_coe, mem_boundedMS h0] at hμ hν
          dsimp only at h
          rw [← P.map_div_map_mul hμ.1, ← P.map_div_map_mul hν.1, h]
    _ ≤ (boundedMS (Icc 1 (P.n / (P.Y + 1))) (P.n / (P.Y + 1))).card := by
        apply card_le_card
        intro μ hμ
        rw [mem_boundedMS (by simp)] at hμ ⊢
        refine ⟨fun x hx => ?_, hμ.2.trans hT⟩
        have := hμ.1 x hx
        rw [mem_Icc] at this ⊢
        omega

/-- **Rough block tables are small**: for `r ≠ 1`, dividing every part by `r > Y` embeds the
table into the partitions of the numbers `≤ n/(Y+1)`. -/
theorem card_boundedMS_block_le {r : ℕ} (hr : r ∈ P.roughs) (hr1 : r ≠ 1) {N : ℕ}
    (hN : N ≤ P.n) :
    (boundedMS (P.block r) N).card ≤
      ∑ t ∈ range (P.n / (P.Y + 1) + 1), Fintype.card t.Partition := by
  have hYr := P.lt_of_mem_roughs hr hr1
  have hr0 : 0 < r := by omega
  have h0 : 0 ∉ P.block r := P.zero_notMem_block r
  calc (boundedMS (P.block r) N).card ≤ (boundedMS (Icc 1 (N / r)) (N / r)).card := by
        refine card_le_card_of_injOn (fun μ => μ.map (· / r)) ?_ ?_
        · intro μ hμ
          rw [mem_coe, mem_boundedMS h0] at hμ
          rw [mem_coe, mem_boundedMS (by simp)]
          have hsum : (μ.map (· / r)).sum * r = μ.sum := by
            rw [← Multiset.sum_map_mul_right]
            congr 1
            conv_rhs => rw [← Multiset.map_id μ]
            exact Multiset.map_congr rfl fun x hx =>
              Nat.div_mul_cancel (P.dvd_of_mem_block (hμ.1 x hx))
          refine ⟨fun y hy => ?_, ?_⟩
          · rw [Multiset.mem_map] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            have hxb := hμ.1 x hx
            have hdvd := P.dvd_of_mem_block hxb
            rw [mem_block, mem_middle] at hxb
            rw [mem_Icc]
            exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hr0,
              Nat.div_le_div_right ((Multiset.le_sum_of_mem hx).trans hμ.2)⟩
          · rw [Nat.le_div_iff_mul_le hr0, hsum]
            exact hμ.2
        · intro μ hμ ν hν h
          rw [mem_coe, mem_boundedMS h0] at hμ hν
          dsimp only at h
          rw [← P.map_div_map_mul hμ.1, ← P.map_div_map_mul hν.1, h]
    _ ≤ ∑ t ∈ range (N / r + 1), Fintype.card t.Partition := card_boundedMS_Icc_le _
    _ ≤ ∑ t ∈ range (P.n / (P.Y + 1) + 1), Fintype.card t.Partition := by
        apply sum_le_sum_of_subset
        intro t ht
        rw [mem_range] at ht ⊢
        have : N / r ≤ P.n / (P.Y + 1) :=
          (Nat.div_le_div_right hN).trans (Nat.div_le_div_left hYr (by omega))
        omega

/-! ### DP states and table sizes -/

/-- `Fin A`-vectors as functions on `ℕ` supported on `[1, A]`. -/
def vecOf (A : ℕ) (w : Fin A → ℕ) : ℕ → ℕ :=
  fun d => if h : 1 ≤ d ∧ d ≤ A then w ⟨d - 1, by omega⟩ else 0

theorem vecOf_injective (A : ℕ) : Function.Injective (vecOf A) := by
  intro w₁ w₂ h
  funext i
  have hi := congrFun h (i.val + 1)
  have hc : 1 ≤ i.val + 1 ∧ i.val + 1 ≤ A := ⟨by omega, i.isLt⟩
  simp only [vecOf, hc, Nat.add_sub_cancel] at hi
  exact hi

/-- The possible DP states `(s, v)`: `s ≤ n`, `v_d ≤ n` on `[1, A]`, `v_d = 0` elsewhere. -/
def stateSet : Finset Key :=
  (range (P.n + 1)) ×ˢ ((Fintype.piFinset fun _ : Fin P.A => range (P.n + 1)).map
    ⟨vecOf P.A, vecOf_injective P.A⟩)

theorem card_stateSet_le : P.stateSet.card ≤ (P.n + 1) ^ (P.A + 1) := by
  unfold stateSet
  rw [card_product, card_range, card_map, Fintype.card_piFinset]
  simp only [card_range, prod_const, card_univ, Fintype.card_fin]
  rw [pow_succ, mul_comm]

theorem D_le_card (N : ℕ) (μ : Multiset ℕ) (d : ℕ) : D N (cnt μ) d ≤ Multiset.card μ :=
  sum_count_le_card _ μ

theorem D_zero (N : ℕ) (m : ℕ → ℕ) : D N m 0 = 0 := by
  unfold D
  rw [sum_eq_zero]
  intro k hk
  rw [mem_filter, mem_Icc, zero_dvd_iff] at hk
  omega

theorem key_mem_stateSet {μ : Multiset ℕ} (h1 : ∀ x ∈ μ, 1 ≤ x) (hs : μ.sum ≤ P.n) :
    P.key μ ∈ P.stateSet := by
  have hcard := card_le_sum_of_one_le h1
  unfold stateSet key
  rw [mem_product, mem_range, mem_map]
  refine ⟨by dsimp only; omega, fun i => D P.n (cnt μ) (i.val + 1), ?_, ?_⟩
  · rw [Fintype.mem_piFinset]
    intro i
    rw [mem_range]
    have := D_le_card P.n μ (i.val + 1)
    omega
  · funext d
    simp only [Function.Embedding.coeFn_mk, vecOf]
    split_ifs with h hd hd
    · show D P.n (cnt μ) (d - 1 + 1) = D P.n (cnt μ) d
      rw [Nat.sub_add_cancel h.1]
    · exact absurd h.2 hd
    · have hd0 : d = 0 := by omega
      rw [hd0, D_zero]
    · rfl

theorem support_tab_subset {K : Type*} [CommSemiring K] {B : Finset ℕ} (h0 : 0 ∉ B) {N : ℕ}
    (hN : N ≤ P.n) (f : Multiset ℕ → K) : (P.tab B N f).coeff.support ⊆ P.stateSet := by
  intro k hk
  rw [Finsupp.mem_support_iff] at hk
  by_contra hns
  apply hk
  unfold tab
  rw [AddMonoidAlgebra.coeff_sum]
  rw [show (∑ i ∈ boundedMS B N, (AddMonoidAlgebra.single (P.key i) (f i)).coeff) k =
      ∑ i ∈ boundedMS B N, (AddMonoidAlgebra.single (P.key i) (f i)).coeff k from
    map_sum (FunLike.evalAddMonoidHom (Key →₀ K) k) _ _]
  refine sum_eq_zero fun μ hμ => ?_
  rw [mem_boundedMS h0] at hμ
  have hkey : P.key μ ≠ k := fun h => hns (h ▸ P.key_mem_stateSet
    (fun x hx => Nat.pos_of_ne_zero (fun h' => h0 (h' ▸ hμ.1 x hx))) (hμ.2.trans hN))
  rw [AddMonoidAlgebra.coeff_single]
  exact Finsupp.single_eq_of_ne' hkey

/-- **Every intermediate DP table has at most `(n+1)^{A+1}` entries**: after processing any
family of pairwise disjoint blocks (with truncation at `N ≤ n`). -/
theorem card_support_truncT_prod_tab_le {K : Type*} [CommSemiring K] {ι : Type*} (I : Finset ι)
    (B : ι → Finset ℕ) (h0 : ∀ i ∈ I, 0 ∉ B i) (hdisj : (I : Set ι).PairwiseDisjoint B)
    {N : ℕ} (hN : N ≤ P.n) (f : ι → Multiset ℕ → K) :
    (truncT N (∏ i ∈ I, P.tab (B i) N (f i))).coeff.support.card ≤ (P.n + 1) ^ (P.A + 1) := by
  have h0U : 0 ∉ I.biUnion B := by
    simp only [mem_biUnion, not_exists, not_and]
    exact fun i hi => h0 i hi
  rw [P.truncT_prod_tab I B h0 hdisj N f]
  exact (card_le_card (P.support_tab_subset h0U hN _)).trans P.card_stateSet_le

/-- The final DP table (all blocks and small parts) has at most `(n+1)^{A+1}` entries. -/
theorem card_support_dpTable_le (μh : Multiset ℕ) :
    (P.dpTable μh).coeff.support.card ≤ (P.n + 1) ^ (P.A + 1) := by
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
  have hdisj : Disjoint P.middle P.small := by
    rw [disjoint_left]
    intro k h1 h2
    rw [mem_middle] at h1
    rw [mem_small] at h2
    omega
  have h0u : 0 ∉ P.middle ∪ P.small := by
    rw [mem_union, mem_middle, mem_small]
    omega
  unfold dpTable
  rw [← truncT_mul_truncT, hmid, hsm,
    P.truncT_tab_mul_tab P.zero_notMem_middle P.zero_notMem_small hdisj]
  exact (card_le_card (P.support_tab_subset h0u (Nat.sub_le _ _) _)).trans P.card_stateSet_le

end AlgParams

/-! ### The cost model and its bound -/

namespace AlgParams

variable (P : AlgParams)

/-- **Modeled step count** following the Python loop. For a huge configuration `λ_h`, let
`B = n − |λ_h|` and let `M_r` be the number of multisets drawn from block `C_r` of sum at most
`B`. The model charges `M_1` for the smooth block and `(S + 1) · M_r` to build and convolve
each other block. Here `S = (n+1)^{A+1}` bounds the size of the DP table by
`card_support_truncT_prod_tab_le`. Each small part `k ≤ A` costs `S · (B/k + 1)` in the model,
and the final readout costs `S`. -/
def opCount : ℕ :=
  ∑ μh ∈ boundedMS P.huge P.n,
    ((boundedMS (P.block 1) (P.n - μh.sum)).card +
      ∑ r ∈ P.roughs.erase 1,
        ((P.n + 1) ^ (P.A + 1) + 1) * (boundedMS (P.block r) (P.n - μh.sum)).card +
      (P.n + 1) ^ (P.A + 1) * (∑ k ∈ P.small, ((P.n - μh.sum) / k + 1) + 1))

theorem card_huge_le : P.huge.card ≤ P.n := by
  unfold huge
  rw [Nat.card_Ioc]
  omega

theorem card_roughs_erase_le : (P.roughs.erase 1).card ≤ P.U := by
  refine (card_erase_le).trans (card_image_le.trans ?_)
  unfold middle
  rw [Nat.card_Ioc]
  omega

/-- **Bound on the modeled step count** for a per-block bound `B`. If each rough block
(`r ≠ 1`, budget `N ≤ n`) contributes at most `B` multisets, then

  `opCount ≤ (n+1)^{⌊n/(U+1)⌋} · ((n+1)^{|C_1|} + U·(S+1)·B + S·(A(n+1)+1))`,

with `S = (n+1)^{A+1}` and `|C_1|` the number of `Y`-smooth integers in `(A, U]`. -/
theorem opCount_le_of_block {B : ℕ}
    (hBlock : ∀ r ∈ P.roughs, r ≠ 1 → ∀ N ≤ P.n, (boundedMS (P.block r) N).card ≤ B) :
    P.opCount ≤ (P.n + 1) ^ (P.n / (P.U + 1)) *
      ((P.n + 1) ^ (P.block 1).card + P.U * ((P.n + 1) ^ (P.A + 1) + 1) * B +
        (P.n + 1) ^ (P.A + 1) * (P.A * (P.n + 1) + 1)) := by
  have hhuge : (boundedMS P.huge P.n).card ≤ (P.n + 1) ^ (P.n / (P.U + 1)) := by
    refine (card_boundedMS_le_pow P.huge P.U (fun k hk => (P.mem_huge.mp hk).1) P.n).trans ?_
    apply Nat.pow_le_pow_left
    have := P.card_huge_le
    omega
  unfold opCount
  refine (sum_le_card_nsmul _ _ ((P.n + 1) ^ (P.block 1).card +
        P.U * ((P.n + 1) ^ (P.A + 1) + 1) * B +
        (P.n + 1) ^ (P.A + 1) * (P.A * (P.n + 1) + 1)) fun μh _ => ?_).trans ?_
  · have hB : P.n - μh.sum ≤ P.n := Nat.sub_le _ _
    have h1 : (boundedMS (P.block 1) (P.n - μh.sum)).card ≤ (P.n + 1) ^ (P.block 1).card := by
      refine (card_boundedMS_le_prod _ (P.zero_notMem_block 1) _).trans
        (prod_le_pow_card _ _ _ fun k _ => ?_)
      have := Nat.div_le_self (P.n - μh.sum) k
      omega
    have h2 : ∑ r ∈ P.roughs.erase 1,
        ((P.n + 1) ^ (P.A + 1) + 1) * (boundedMS (P.block r) (P.n - μh.sum)).card ≤
        P.U * ((P.n + 1) ^ (P.A + 1) + 1) * B := by
      refine (sum_le_card_nsmul _ _ (((P.n + 1) ^ (P.A + 1) + 1) * B) fun r hr => ?_).trans ?_
      · rw [mem_erase] at hr
        exact Nat.mul_le_mul_left _ (hBlock r hr.2 hr.1 _ hB)
      · rw [smul_eq_mul, ← mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ P.card_roughs_erase_le)
    have h3 : ∑ k ∈ P.small, ((P.n - μh.sum) / k + 1) ≤ P.A * (P.n + 1) := by
      refine (sum_le_card_nsmul _ _ (P.n + 1) fun k _ => ?_).trans ?_
      · have := Nat.div_le_self (P.n - μh.sum) k
        omega
      · rw [smul_eq_mul]
        apply Nat.mul_le_mul_right
        unfold small
        rw [Nat.card_Icc]
        omega
    exact Nat.add_le_add (Nat.add_le_add h1 h2) (Nat.mul_le_mul_left _ (Nat.add_le_add_right h3 1))
  · rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ hhuge

/-- **Bound on the modeled step count.** With `p(t)` the partition function and
`|C_1|` the number of `Y`-smooth integers in `(A, U]`:

  `opCount ≤ (n+1)^{⌊n/(U+1)⌋} · ((n+1)^{|C_1|} + U·(S+1)·∑_{t ≤ n/(Y+1)} p(t) + S·(A(n+1)+1))`,

with `S = (n+1)^{A+1}`. -/
theorem opCount_le :
    P.opCount ≤ (P.n + 1) ^ (P.n / (P.U + 1)) *
      ((P.n + 1) ^ (P.block 1).card +
        P.U * ((P.n + 1) ^ (P.A + 1) + 1) *
          (∑ t ∈ range (P.n / (P.Y + 1) + 1), Fintype.card t.Partition) +
        (P.n + 1) ^ (P.A + 1) * (P.A * (P.n + 1) + 1)) :=
  P.opCount_le_of_block fun _ hr hr1 _ hN => P.card_boundedMS_block_le hr hr1 hN

end AlgParams

/-! ### Branch-pruned descending DFS generator (`enumMS`) and step count (`enumSteps`) -/

/-- Structural branch-pruned DFS enumerating all multisets supported on `xs` with sum `≤ N`.
At each part `k > 0`, branches ONLY on valid multiplicities `m ∈ {0, ..., N / k}`
(zero dead branches). -/
def enumMS : List ℕ → ℕ → List (Multiset ℕ)
  | [], _ => [0]
  | k :: ks, N =>
      if k = 0 then enumMS ks N
      else
        (List.range (N / k + 1)).flatMap fun m =>
          (enumMS ks (N - m * k)).map fun μ => Multiset.replicate m k + μ

/-- Counts recursive calls and loop iterations in `enumMS`, charging one step for each. -/
def enumSteps : List ℕ → ℕ → ℕ
  | [], _ => 1
  | k :: ks, N =>
      if k = 0 then 1 + enumSteps ks N
      else
        1 + ((List.range (N / k + 1)).map fun m => 1 + enumSteps ks (N - m * k)).sum

theorem enumMS_length_pos (xs : List ℕ) (N : ℕ) : 1 ≤ (enumMS xs N).length := by
  induction xs generalizing N with
  | nil => simp [enumMS]
  | cons k ks ih =>
    unfold enumMS
    split_ifs with hk
    · exact ih N
    · rw [List.length_flatMap]
      -- `0 ∈ List.range (N / k + 1)` contributes `(enumMS ks N).length ≥ 1`
      have h0 : 0 ∈ List.range (N / k + 1) := List.mem_range.mpr (Nat.succ_pos _)
      have hle := List.single_le_sum (l := (List.range (N / k + 1)).map
          (fun m => ((enumMS ks (N - m * k)).map (fun μ => Multiset.replicate m k + μ)).length))
          (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem h0)
      refine le_trans (ih (N - 0 * k)) ?_
      simpa using hle

/-- **Zero dead-branch DFS bound**:
`enumSteps xs N ≤ (2 * xs.length + 1) * (enumMS xs N).length`. -/
theorem enumSteps_le_length (xs : List ℕ) (N : ℕ) :
    enumSteps xs N ≤ (2 * xs.length + 1) * (enumMS xs N).length := by
  induction xs generalizing N with
  | nil => simp [enumSteps, enumMS]
  | cons k ks ih =>
    unfold enumSteps enumMS
    split_ifs with hk
    · have h1 := ih N
      have hpos := enumMS_length_pos ks N
      simp only [List.length_cons]
      nlinarith
    · rw [List.length_flatMap]
      simp only [List.length_map, List.length_cons]
      have h0 : 0 ∈ List.range (N / k + 1) := List.mem_range.mpr (Nat.succ_pos _)
      have hLpos : 1 ≤ ((List.range (N / k + 1)).map
          fun m => (enumMS ks (N - m * k)).length).sum := by
        have hle := List.single_le_sum (l := (List.range (N / k + 1)).map
          (fun m => (enumMS ks (N - m * k)).length))
          (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem h0)
        refine le_trans (enumMS_length_pos ks (N - 0 * k)) ?_
        simpa using hle
      have hsum : ((List.range (N / k + 1)).map fun m => 1 + enumSteps ks (N - m * k)).sum
          ≤ (2 * ks.length + 2) * ((List.range (N / k + 1)).map
            fun m => (enumMS ks (N - m * k)).length).sum := by
        rw [← List.sum_map_mul_left]
        apply List.sum_le_sum
        intro m _
        have h1 := ih (N - m * k)
        have h2 := enumMS_length_pos ks (N - m * k)
        nlinarith
      nlinarith

/-- Membership characterization of `enumMS`: when `0 ∉ xs`, `μ ∈ enumMS xs N` iff
every element of `μ` lies in `xs` and `μ.sum ≤ N`. -/
theorem mem_enumMS {xs : List ℕ} (h0 : 0 ∉ xs) (N : ℕ) (μ : Multiset ℕ) :
    μ ∈ enumMS xs N ↔ (∀ x ∈ μ, x ∈ xs) ∧ μ.sum ≤ N := by
  induction xs generalizing N μ with
  | nil =>
    simp only [enumMS, List.mem_singleton, List.not_mem_nil]
    constructor
    · rintro rfl; simp
    · rintro ⟨h, -⟩
      exact Multiset.eq_zero_iff_forall_notMem.mpr fun x hx => h x hx
  | cons k ks ih =>
    have hk : k ≠ 0 := fun h => h0 (h ▸ List.mem_cons_self)
    have hks : 0 ∉ ks := fun h => h0 (List.mem_cons_of_mem _ h)
    have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    simp only [enumMS, hk, ite_false, List.mem_flatMap, List.mem_map, List.mem_range, ih hks]
    constructor
    · rintro ⟨m, hm, μ', ⟨hμ', hs'⟩, rfl⟩
      have hmk : m * k ≤ N := (Nat.le_div_iff_mul_le hkpos).mp (Nat.lt_succ_iff.mp hm)
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases Multiset.mem_add.mp hx with h | h
        · rw [Multiset.eq_of_mem_replicate h]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hμ' x h)
      · rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]
        omega
    · rintro ⟨hall, hsum⟩
      have hdec : Multiset.replicate (μ.count k) k + μ.filter (· ≠ k) = μ := by
        have := Multiset.filter_add_not (fun x => k = x) μ
        rw [Multiset.filter_eq] at this
        convert this using 2
        simp only [ne_eq, eq_comm]
      have hsum' : (μ.count k) * k + (μ.filter (· ≠ k)).sum = μ.sum := by
        conv_rhs => rw [← hdec]
        rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]
      have hmk : μ.count k * k ≤ N := by omega
      refine ⟨μ.count k, Nat.lt_succ_iff.mpr ((Nat.le_div_iff_mul_le hkpos).mpr hmk),
        μ.filter (· ≠ k), ⟨fun x hx => ?_, by omega⟩, hdec⟩
      rw [Multiset.mem_filter] at hx
      rcases List.mem_cons.mp (hall x hx.1) with h | h
      · exact absurd h hx.2
      · exact h

/-- Uniqueness (no duplicates) when `xs.Nodup` and `0 ∉ xs`. -/
theorem nodup_enumMS {xs : List ℕ} (hnodup : xs.Nodup) (h0 : 0 ∉ xs) (N : ℕ) :
    (enumMS xs N).Nodup := by
  induction xs generalizing N with
  | nil => simp [enumMS]
  | cons k ks ih =>
    have hk : k ≠ 0 := fun h => h0 (h ▸ List.mem_cons_self)
    have hks : 0 ∉ ks := fun h => h0 (List.mem_cons_of_mem _ h)
    have hkn : k ∉ ks := (List.nodup_cons.mp hnodup).1
    have hnd : ks.Nodup := (List.nodup_cons.mp hnodup).2
    simp only [enumMS, hk, ite_false]
    rw [List.nodup_flatMap]
    refine ⟨fun m _ => ?_, ?_⟩
    · exact (ih hnd hks _).map (fun a b h => add_left_cancel h)
    · -- disjointness
      have hcount : ∀ m N' (μ' : Multiset ℕ), μ' ∈ enumMS ks N' →
          (Multiset.replicate m k + μ').count k = m := by
        intro m N' μ' hμ'
        rw [Multiset.count_add, Multiset.count_replicate_self,
          Multiset.count_eq_zero.mpr fun h => hkn (((mem_enumMS hks N' μ').mp hμ').1 k h),
          Nat.add_zero]
      refine List.Pairwise.imp_of_mem ?_ (List.nodup_range (n := N / k + 1))
      intro m₁ m₂ _ _ hne
      rw [Function.onFun, List.disjoint_left]
      intro μ h1 h2
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h1
      obtain ⟨b, hb, hab⟩ := List.mem_map.mp h2
      have := congrArg (Multiset.count k) hab
      rw [hcount _ _ _ ha, hcount _ _ _ hb] at this
      exact hne this.symm

/-- Exact equivalence with `boundedMS` and step bound in terms of `(boundedMS B N).card`. -/
theorem enumMS_toFinset (B : Finset ℕ) (h0 : 0 ∉ B) (N : ℕ) :
    (enumMS B.toList N).toFinset = boundedMS B N := by
  ext μ
  rw [List.mem_toFinset, mem_enumMS (by simpa using h0), mem_boundedMS h0]
  simp [Finset.mem_toList]

theorem enumSteps_le (B : Finset ℕ) (h0 : 0 ∉ B) (N : ℕ) :
    enumSteps B.toList N ≤ (2 * B.card + 1) * (boundedMS B N).card := by
  have hnd : (enumMS B.toList N).Nodup :=
    nodup_enumMS (Finset.nodup_toList B) (by simpa using h0) N
  have hlen : (enumMS B.toList N).length = (boundedMS B N).card := by
    rw [← enumMS_toFinset B h0 N, List.toFinset_card_of_nodup hnd]
  calc enumSteps B.toList N
      ≤ (2 * B.toList.length + 1) * (enumMS B.toList N).length := enumSteps_le_length _ _
    _ = (2 * B.card + 1) * (boundedMS B N).card := by rw [Finset.length_toList, hlen]

/-! ### Bit-cost and storage formulas for the logarithmic-cost RAM model -/

namespace AlgParams

variable (P : AlgParams)

/-- Bit-length of vertex counts `≤ n`. -/
def bN : ℕ := Nat.log 2 (P.n + 1) + 1

/-- Bit-length of a DP state key `(s, v_1, ..., v_A) ∈ {0,...,n}^{A+1}`. -/
def bKey : ℕ := (P.A + 1) * P.bN

/-- Upper bound on bit-length of any CRT prime modulus `q ≤ 2 * n^3 + 3`. -/
def bQ : ℕ := 3 * P.bN + 2

/-- Modeled bit charge for balanced-BST lookup or insertion. With at most
`S = (n+1)^{A+1}` entries, the tree height is `O(bKey)`. Each hop fetches an `O(bKey)`-bit address
and compares `bKey`-bit keys. An update also adds a value in `F_q`. -/
def cTab : ℕ := (P.bKey + P.bQ) ^ 2

/-- Modeled bit charge per `λ_huge` for computing `D_d(λ_huge)` for `d ≤ n`, `E_huge`,
and the prefactor `n! · z(λ_huge)⁻¹` modulo `q`. -/
def cOuter : ℕ := (P.n + 1) ^ 2 * P.bN ^ 2

/-- Modeled bit charge for a multiset weight and BST insertion
(computing `D_d`, `E_r`, `2^{E_r} mod q`, `z^{-1} mod q`). -/
def cMS : ℕ := (P.n + 1) ^ 2 * P.bN ^ 2 + P.cTab

/-- Modeled bit charge per convolution pair or small-part transition
(key add + `F_q` mul + BST lookup/insert). -/
def cConv : ℕ := P.bKey + P.bQ ^ 2 + P.cTab

/-- Modeled bit charge per state for the boundary readout, including `E_small`,
`2^{E_small} mod q`, and multiplication and addition in `F_q`. -/
def cRead : ℕ := (P.A + P.bN) * P.bQ ^ 2

/-- Total modeled bit charge for one prime in Step 2 of Algorithm 1. -/
noncomputable def primeBitCost : ℕ :=
  ∑ μh ∈ boundedMS P.huge P.n,
    (P.cOuter +
      enumSteps (P.block 1).toList (P.n - μh.sum) * P.bN +
      P.cMS * (boundedMS (P.block 1) (P.n - μh.sum)).card +
      ∑ r ∈ P.roughs.erase 1,
        (enumSteps (P.block r).toList (P.n - μh.sum) * P.bN +
          (P.cMS + (P.n + 1) ^ (P.A + 1) * P.cConv) *
            (boundedMS (P.block r) (P.n - μh.sum)).card) +
      (P.n + 1) ^ (P.A + 1) *
        (P.cConv * (∑ k ∈ P.small, ((P.n - μh.sum) / k + 1)) + P.cRead))

/-- Modeled bit charge for prime generation up to `2 * n^3 + 3`, using a quadratic
allowance for trial division or sieving. -/
def sieveCost (n : ℕ) : ℕ := (2 * n ^ 3 + 4) ^ 2 * (Nat.log 2 (n + 1) + 1) ^ 2

/-- Modeled bit charge for CRT reconstruction and exact division by `n!`.
The reconstructed numerator has `O(n²)` bits by `factorial_mul_numGraphs_le`.
The product of all `K` primes in `crtPrimes n` can grow to `O(K log n)` bits because each
prime is at most `2 * n^3 + 3`. This also bounds the width of the running CRT modulus. -/
def crtDivCost (n : ℕ) : ℕ := (2 * n ^ 3 + 4) ^ 2 * (n ^ 2 + 1) * (Nat.log 2 (n + 1) + 1) ^ 2

/-- Total modeled bit charge for prime generation, one DP charge per prime, CRT reconstruction,
and exact division by `n!`. -/
noncomputable def totalBitCost : ℕ :=
  sieveCost P.n + (crtPrimes P.n).card * P.primeBitCost + crtDivCost P.n

/-- Modeled peak storage in bits. The formula assumes a schedule that streams configurations
one at a time and reuses discarded tables. It charges for two DP tables and one block table
with at most `(n+1)^{A+1}` entries each, plus prime and CRT buffers. -/
def spaceBits : ℕ :=
  (3 * (P.n + 1) ^ (P.A + 1) + 2 * P.n ^ 3 + 3) * (P.bKey + P.bQ) +
    (2 * P.n ^ 3 + 3) * (P.n ^ 2 + 1) * P.bN

/-! ### Polynomial bridges
`totalBitCost ≤ (n + 1)^15 * (opCount + 1)` and `spaceBits ≤ (n + 1)^(A + 8)`. -/

theorem bN_le : P.bN ≤ P.n + 1 := by
  unfold bN
  have h : Nat.log 2 (P.n + 1) < P.n + 1 :=
    Nat.log_lt_of_lt_pow (Nat.succ_ne_zero _) Nat.lt_two_pow_self
  omega

theorem card_block_le (r : ℕ) : (P.block r).card ≤ P.n := by
  have hsub : P.block r ⊆ P.middle := fun k hk => (P.mem_block.mp hk).1
  calc (P.block r).card ≤ P.middle.card := Finset.card_le_card hsub
    _ = P.U - P.A := by unfold middle; exact Nat.card_Ioc _ _
    _ ≤ P.n := by have := P.hUn; omega  -- adjust field name `hUn` / `U_le_n` via repo-inspector

theorem A_succ_le : P.A + 1 ≤ P.n + 1 := by
  have := P.hAU; have := P.hUn; omega

theorem bKey_le : P.bKey ≤ (P.n + 1) ^ 2 := by
  unfold bKey
  calc (P.A + 1) * P.bN ≤ (P.n + 1) * (P.n + 1) := Nat.mul_le_mul P.A_succ_le P.bN_le
    _ = (P.n + 1) ^ 2 := by ring

theorem bQ_le : P.bQ ≤ 5 * (P.n + 1) := by
  have := P.bN_le
  unfold bQ; omega

theorem bKey_add_bQ_le : P.bKey + P.bQ ≤ 6 * (P.n + 1) ^ 2 := by
  have h1 := P.bKey_le
  have h2 := P.bQ_le
  have : P.n + 1 ≤ (P.n + 1) ^ 2 := by nlinarith
  linarith

theorem cTab_le : P.cTab ≤ 36 * (P.n + 1) ^ 4 := by
  unfold cTab
  calc (P.bKey + P.bQ) ^ 2 ≤ (6 * (P.n + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left P.bKey_add_bQ_le 2
    _ = 36 * (P.n + 1) ^ 4 := by ring

theorem cStep_le (_hn : 2 ≤ P.n) :
    P.cOuter + (2 * P.n + 1) * P.bN + P.cMS + P.cConv + P.cRead ≤ 152 * (P.n + 1) ^ 4 := by
  have hb := P.bN_le
  have hA := P.A_succ_le
  have hKey := P.bKey_le
  have hQ := P.bQ_le
  have hTab := P.cTab_le
  have h2 : (P.n + 1) ^ 2 ≤ (P.n + 1) ^ 4 := Nat.pow_le_pow_right (Nat.succ_pos _) (by norm_num)
  have h3 : (P.n + 1) ^ 3 ≤ (P.n + 1) ^ 4 := Nat.pow_le_pow_right (Nat.succ_pos _) (by norm_num)
  have hOut : P.cOuter ≤ (P.n + 1) ^ 4 := by
    unfold cOuter
    calc (P.n + 1) ^ 2 * P.bN ^ 2 ≤ (P.n + 1) ^ 2 * (P.n + 1) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb 2)
      _ = (P.n + 1) ^ 4 := by ring
  have hMid : (2 * P.n + 1) * P.bN ≤ 2 * (P.n + 1) ^ 4 := by
    calc (2 * P.n + 1) * P.bN ≤ (2 * (P.n + 1)) * (P.n + 1) := Nat.mul_le_mul (by omega) hb
      _ = 2 * (P.n + 1) ^ 2 := by ring
      _ ≤ 2 * (P.n + 1) ^ 4 := Nat.mul_le_mul_left _ h2
  have hMS : P.cMS ≤ 37 * (P.n + 1) ^ 4 := by
    have : P.cMS = P.cOuter + P.cTab := rfl
    omega
  have hQ2 : P.bQ ^ 2 ≤ 25 * (P.n + 1) ^ 2 := by
    calc P.bQ ^ 2 ≤ (5 * (P.n + 1)) ^ 2 := Nat.pow_le_pow_left hQ 2
      _ = 25 * (P.n + 1) ^ 2 := by ring
  have hConv : P.cConv ≤ 62 * (P.n + 1) ^ 4 := by
    have : P.cConv = P.bKey + P.bQ ^ 2 + P.cTab := rfl
    omega
  have hRead : P.cRead ≤ 50 * (P.n + 1) ^ 4 := by
    unfold cRead
    calc (P.A + P.bN) * P.bQ ^ 2 ≤ (2 * (P.n + 1)) * (25 * (P.n + 1) ^ 2) :=
          Nat.mul_le_mul (by omega) hQ2
      _ = 50 * (P.n + 1) ^ 3 := by ring
      _ ≤ 50 * (P.n + 1) ^ 4 := Nat.mul_le_mul_left _ h3
  omega

theorem primeBitCost_aux1 (o e m v d T c1 S X Y : ℕ) (hT : 1 ≤ T)
    (hX : X ≤ (o + e + m + v + d) * Y) :
    o + e * c1 + m * c1 + X + T * (v * S + d) ≤
      (o + e + m + v + d) * (c1 + Y + T * (S + 1)) := by
  have h1 : o ≤ T * o := by nlinarith
  nlinarith [Nat.zero_le (o * c1), Nat.zero_le (v * c1), Nat.zero_le (d * c1),
    Nat.zero_le (T * S * o), Nat.zero_le (T * S * e), Nat.zero_le (T * S * m),
    Nat.zero_le (T * S * d), Nat.zero_le (T * e), Nat.zero_le (T * m), Nat.zero_le (T * v),
    Nat.zero_le (T * v * S)]

theorem primeBitCost_aux2 (o e m v d T cr : ℕ) :
    e * cr + (m + T * v) * cr ≤ (o + e + m + v + d) * ((T + 1) * cr) := by
  nlinarith [Nat.zero_le (o * cr), Nat.zero_le (d * cr), Nat.zero_le (T * cr * o),
    Nat.zero_le (T * cr * e), Nat.zero_le (T * cr * m), Nat.zero_le (T * cr * d),
    Nat.zero_le (T * v * cr), Nat.zero_le (v * cr), Nat.zero_le (e * cr), Nat.zero_le (m * cr)]

theorem enumSteps_block_le (r N : ℕ) :
    enumSteps (P.block r).toList N * P.bN ≤
      ((2 * P.n + 1) * P.bN) * (boundedMS (P.block r) N).card := by
  have h1 := enumSteps_le (P.block r) (P.zero_notMem_block r) N
  have h2 := P.card_block_le r
  calc enumSteps (P.block r).toList N * P.bN
      ≤ ((2 * (P.block r).card + 1) * (boundedMS (P.block r) N).card) * P.bN :=
        Nat.mul_le_mul_right _ h1
    _ ≤ ((2 * P.n + 1) * (boundedMS (P.block r) N).card) * P.bN :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = ((2 * P.n + 1) * P.bN) * (boundedMS (P.block r) N).card := by ring

theorem primeBitCost_le :
    P.primeBitCost ≤
      (P.cOuter + (2 * P.n + 1) * P.bN + P.cMS + P.cConv + P.cRead) * P.opCount := by
  unfold primeBitCost opCount
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun μh _ => ?_
  have hT : 1 ≤ (P.n + 1) ^ (P.A + 1) := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hr : ∑ r ∈ P.roughs.erase 1,
        (enumSteps (P.block r).toList (P.n - μh.sum) * P.bN +
          (P.cMS + (P.n + 1) ^ (P.A + 1) * P.cConv) *
            (boundedMS (P.block r) (P.n - μh.sum)).card) ≤
      (P.cOuter + (2 * P.n + 1) * P.bN + P.cMS + P.cConv + P.cRead) *
        ∑ r ∈ P.roughs.erase 1, ((P.n + 1) ^ (P.A + 1) + 1) *
          (boundedMS (P.block r) (P.n - μh.sum)).card := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    refine le_trans ?_ (primeBitCost_aux2 P.cOuter ((2 * P.n + 1) * P.bN) P.cMS P.cConv P.cRead
      ((P.n + 1) ^ (P.A + 1)) (boundedMS (P.block r) (P.n - μh.sum)).card)
    have := P.enumSteps_block_le r (P.n - μh.sum)
    nlinarith
  have h1 := P.enumSteps_block_le 1 (P.n - μh.sum)
  have key := primeBitCost_aux1 P.cOuter ((2 * P.n + 1) * P.bN) P.cMS P.cConv P.cRead
    ((P.n + 1) ^ (P.A + 1)) (boundedMS (P.block 1) (P.n - μh.sum)).card
    (∑ k ∈ P.small, ((P.n - μh.sum) / k + 1)) _ _ hT hr
  have e1 : enumSteps (P.block 1).toList (P.n - μh.sum) * P.bN ≤
      ((2 * P.n + 1) * P.bN) * (boundedMS (P.block 1) (P.n - μh.sum)).card := h1
  linarith

theorem totalBitCost_le_poly_mul_opCount (hn : 2 ≤ P.n) :
    P.totalBitCost ≤ (P.n + 1) ^ 15 * (P.opCount + 1) := by
  have hb := P.bN_le
  have ht3 : 3 ≤ P.n + 1 := by omega
  have hcard : (crtPrimes P.n).card ≤ 3 * (P.n + 1) ^ 3 := by
    have := card_crtPrimes_le P.n
    nlinarith [Nat.zero_le (P.n ^ 3), Nat.zero_le (P.n ^ 2), Nat.zero_le P.n]
  have hpc := P.primeBitCost_le
  have hc := P.cStep_le hn
  have hpc' : P.primeBitCost ≤ 152 * (P.n + 1) ^ 4 * P.opCount :=
    hpc.trans (Nat.mul_le_mul_right _ hc)
  have h6 : 456 ≤ (P.n + 1) ^ 6 := by
    calc 456 ≤ 3 ^ 6 := by norm_num
      _ ≤ (P.n + 1) ^ 6 := Nat.pow_le_pow_left ht3 6
  have h4 : 32 ≤ (P.n + 1) ^ 4 := by
    calc 32 ≤ 3 ^ 4 := by norm_num
      _ ≤ (P.n + 1) ^ 4 := Nat.pow_le_pow_left ht3 4
  have hcp : (crtPrimes P.n).card * P.primeBitCost ≤ (P.n + 1) ^ 13 * P.opCount := by
    calc (crtPrimes P.n).card * P.primeBitCost
        ≤ (3 * (P.n + 1) ^ 3) * (152 * (P.n + 1) ^ 4 * P.opCount) := Nat.mul_le_mul hcard hpc'
      _ = (456 * (P.n + 1) ^ 7) * P.opCount := by ring
      _ ≤ ((P.n + 1) ^ 6 * (P.n + 1) ^ 7) * P.opCount :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h6)
      _ = (P.n + 1) ^ 13 * P.opCount := by ring
  have hpoly : 2 * P.n ^ 3 + 4 ≤ 4 * (P.n + 1) ^ 3 := by
    nlinarith [Nat.zero_le (P.n ^ 3), Nat.zero_le (P.n ^ 2), Nat.zero_le P.n]
  have hpoly2 : (2 * P.n ^ 3 + 4) ^ 2 ≤ 16 * (P.n + 1) ^ 6 := by
    calc (2 * P.n ^ 3 + 4) ^ 2 ≤ (4 * (P.n + 1) ^ 3) ^ 2 := Nat.pow_le_pow_left hpoly 2
      _ = 16 * (P.n + 1) ^ 6 := by ring
  have hL : (Nat.log 2 (P.n + 1) + 1) ^ 2 ≤ (P.n + 1) ^ 2 := Nat.pow_le_pow_left hb 2
  have hsieve : sieveCost P.n ≤ 16 * (P.n + 1) ^ 8 := by
    unfold sieveCost
    calc (2 * P.n ^ 3 + 4) ^ 2 * (Nat.log 2 (P.n + 1) + 1) ^ 2
        ≤ (16 * (P.n + 1) ^ 6) * (P.n + 1) ^ 2 := Nat.mul_le_mul hpoly2 hL
      _ = 16 * (P.n + 1) ^ 8 := by ring
  have hcrt : crtDivCost P.n ≤ 16 * (P.n + 1) ^ 10 := by
    unfold crtDivCost
    have hn2 : P.n ^ 2 + 1 ≤ (P.n + 1) ^ 2 := by nlinarith
    calc (2 * P.n ^ 3 + 4) ^ 2 * (P.n ^ 2 + 1) * (Nat.log 2 (P.n + 1) + 1) ^ 2
        ≤ (16 * (P.n + 1) ^ 6) * (P.n + 1) ^ 2 * (P.n + 1) ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul hpoly2 hn2) hL
      _ = 16 * (P.n + 1) ^ 10 := by ring
  have h8 : (P.n + 1) ^ 8 ≤ (P.n + 1) ^ 10 := Nat.pow_le_pow_right (Nat.succ_pos _) (by norm_num)
  have hsc : sieveCost P.n + crtDivCost P.n ≤ (P.n + 1) ^ 14 := by
    calc sieveCost P.n + crtDivCost P.n ≤ 32 * (P.n + 1) ^ 10 := by omega
      _ ≤ (P.n + 1) ^ 4 * (P.n + 1) ^ 10 := Nat.mul_le_mul_right _ h4
      _ = (P.n + 1) ^ 14 := by ring
  have h14 : (P.n + 1) ^ 14 ≤ (P.n + 1) ^ 15 :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (by norm_num)
  have h13 : (P.n + 1) ^ 13 * P.opCount ≤ (P.n + 1) ^ 15 * P.opCount :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos _) (by norm_num))
  unfold totalBitCost
  rw [Nat.mul_add, Nat.mul_one]
  omega

theorem spaceBits_le_pow (hn : 2 ≤ P.n) :
    P.spaceBits ≤ (P.n + 1) ^ (P.A + 8) := by
  have hb := P.bN_le
  have ht3 : 3 ≤ P.n + 1 := by omega
  have hS : (P.n + 1) ^ 3 ≤ (P.n + 1) ^ (P.A + 1) :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (by have := P.hA2; omega)
  have h23 : 2 * P.n ^ 3 + 3 ≤ 2 * (P.n + 1) ^ 3 := by
    nlinarith [Nat.zero_le (P.n ^ 3), Nat.zero_le (P.n ^ 2), Nat.zero_le P.n]
  have hKQ := P.bKey_add_bQ_le
  have hn2 : P.n ^ 2 + 1 ≤ (P.n + 1) ^ 2 := by nlinarith
  have h4 : 32 ≤ (P.n + 1) ^ 4 := by
    calc 32 ≤ 3 ^ 4 := by norm_num
      _ ≤ (P.n + 1) ^ 4 := Nat.pow_le_pow_left ht3 4
  have h23' : (P.n + 1) ^ 2 ≤ (P.n + 1) ^ 3 :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (by norm_num)
  have hfirst : (3 * (P.n + 1) ^ (P.A + 1) + 2 * P.n ^ 3 + 3) * (P.bKey + P.bQ) ≤
      30 * (P.n + 1) ^ (P.A + 1) * (P.n + 1) ^ 2 := by
    calc (3 * (P.n + 1) ^ (P.A + 1) + 2 * P.n ^ 3 + 3) * (P.bKey + P.bQ)
        ≤ (5 * (P.n + 1) ^ (P.A + 1)) * (6 * (P.n + 1) ^ 2) :=
          Nat.mul_le_mul (by omega) hKQ
      _ = 30 * (P.n + 1) ^ (P.A + 1) * (P.n + 1) ^ 2 := by ring
  have hsecond : (2 * P.n ^ 3 + 3) * (P.n ^ 2 + 1) * P.bN ≤
      2 * (P.n + 1) ^ (P.A + 1) * (P.n + 1) ^ 3 := by
    calc (2 * P.n ^ 3 + 3) * (P.n ^ 2 + 1) * P.bN
        ≤ (2 * (P.n + 1) ^ 3) * (P.n + 1) ^ 2 * (P.n + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul h23 hn2) hb
      _ = 2 * ((P.n + 1) ^ 3 * (P.n + 1) ^ 3) := by ring
      _ ≤ 2 * ((P.n + 1) ^ (P.A + 1) * (P.n + 1) ^ 3) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hS)
      _ = 2 * (P.n + 1) ^ (P.A + 1) * (P.n + 1) ^ 3 := by ring
  have hmid : 30 * (P.n + 1) ^ (P.A + 1) * (P.n + 1) ^ 2 ≤
      30 * (P.n + 1) ^ (P.A + 1) * (P.n + 1) ^ 3 := Nat.mul_le_mul_left _ h23'
  have hpow : (P.n + 1) ^ (P.A + 8) = (P.n + 1) ^ (P.A + 1) * (P.n + 1) ^ 7 := by
    rw [← pow_add]
  unfold spaceBits
  calc _ ≤ 32 * (P.n + 1) ^ (P.A + 1) * (P.n + 1) ^ 3 := by nlinarith
    _ ≤ (P.n + 1) ^ 4 * (P.n + 1) ^ (P.A + 1) * (P.n + 1) ^ 3 := by
        apply Nat.mul_le_mul_right
        exact Nat.mul_le_mul_right _ h4 |>.trans (by rw [mul_comm]) 
    _ = (P.n + 1) ^ (P.A + 8) := by rw [hpow]; ring
end AlgParams

end GraphProof
