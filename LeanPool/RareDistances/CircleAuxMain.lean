/-
Copyright (c) 2026 Dwij Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dwij Mehta
-/
module

public import LeanPool.RareDistances.CircleAuxCommon

/-!
Lemma 3.1 (No heavy circle), part 5: the claim and the conclusion.

Suppose `S(o, ρ₁)` contains `c n` sites. With `M = ⌈2/c⌉`:

* `card_radii_le`: the sites other than `o` lie on at most `M` circles about `o`
  (the sets `Λ(p_i, ρ₁)`, for sites `p_i` at distinct distances from `o`, are almost
  disjoint subsets of `D` with about `c n / 2` elements each);
* `all_on_ring`: all sites other than `o` lie on `S(o, ρ₁)` (otherwise the claim for
  `(p₂, ρ₁)` and the `(p_ρ, ρ)` with `A_ρ` large contradicts `#D < n/2 + K`);
* `rare_of_single_ring`: then about `n/2` distances are rare.
-/

@[expose] public section

open Finset

namespace RareDistances.CircleAux

open scoped Real

/-! ### Inclusion–exclusion -/

open scoped Classical in
theorem sum_card_le_card_biUnion_add {ι : Type*} (I : Finset ι)
    (S : ι → Finset ℝ) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (#(S i ∩ S j) : ℝ) ≤ t) :
    (∑ i ∈ I, (#(S i) : ℝ)) ≤ #(I.biUnion S) + (#I : ℝ) ^ 2 * t := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih =>
    have ih' := ih fun i hi j hj hij => h i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij
    rw [sum_insert ha, biUnion_insert, card_insert_of_notMem ha]
    have h1 : (#(S a) : ℝ) + #(I.biUnion S) =
        #(S a ∪ I.biUnion S) + #(S a ∩ I.biUnion S) := by
      exact_mod_cast (card_union_add_card_inter (S a) (I.biUnion S)).symm
    have h2 : (#(S a ∩ I.biUnion S) : ℝ) ≤ #I * t := by
      rw [inter_biUnion]
      calc (#(I.biUnion fun j => S a ∩ S j) : ℝ)
          ≤ ((∑ j ∈ I, #(S a ∩ S j) : ℕ) : ℝ) := by exact_mod_cast card_biUnion_le
        _ = ∑ j ∈ I, (#(S a ∩ S j) : ℝ) := by push_cast; rfl
        _ ≤ ∑ _j ∈ I, t := sum_le_sum fun j hj =>
            h a (mem_insert_self _ _) j (mem_insert_of_mem hj) (by rintro rfl; exact ha hj)
        _ = #I * t := by rw [sum_const, nsmul_eq_mul]
    have h3 : (0 : ℝ) ≤ #I * t := mul_nonneg (Nat.cast_nonneg _) ht
    have h4 : ((#I + 1 : ℕ) : ℝ) ^ 2 * t = (#I : ℝ) ^ 2 * t + 2 * (#I * t) + t := by
      push_cast; ring
    rw [h4]
    linarith

open scoped Classical in
/-- The claim, in the form used: almost disjoint subsets of `D` have at most
`n/2 + K + l² t` elements in all. -/
theorem claim_sum {A : Finset ℂ} {K : ℕ} (hK : rareCount A ≤ K) (hA : A.Nonempty)
    {ι : Type*} (I : Finset ι) (S : ι → Finset ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hS : ∀ i ∈ I, S i ⊆ distSet A)
    (h : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (#(S i ∩ S j) : ℝ) ≤ t) :
    (∑ i ∈ I, (#(S i) : ℝ)) ≤ (#A : ℝ) / 2 + K + (#I : ℝ) ^ 2 * t := by
  have h1 := sum_card_le_card_biUnion_add I S ht h
  have h2 : #(I.biUnion S) ≤ #(distSet A) := card_le_card (biUnion_subset.2 hS)
  have h3 := two_mul_card_distSet_lt hA
  have h4 : 2 * #(I.biUnion S) ≤ #A + 2 * K := by omega
  have h5 : (2 : ℝ) * #(I.biUnion S) ≤ #A + 2 * K := by exact_mod_cast h4
  linarith

/-! ### Radii -/

open scoped Classical in
/-- The radii of the non-empty rings about `o`. -/
noncomputable def radii (A : Finset ℂ) (o : ℂ) : Finset ℝ :=
  (A.erase o).image fun q => dist q o

open scoped Classical in
theorem mem_radii {A : Finset ℂ} {o : ℂ} {ρ : ℝ} :
    ρ ∈ radii A o ↔ ∃ q, q ∈ A ∧ q ≠ o ∧ dist q o = ρ := by
  simp only [radii, mem_image, mem_erase]
  constructor
  · rintro ⟨q, ⟨h1, h2⟩, h3⟩
    exact ⟨q, h2, h1, h3⟩
  · rintro ⟨q, h2, h1, h3⟩
    exact ⟨q, ⟨h1, h2⟩, h3⟩

open scoped Classical in
theorem radii_pos {A : Finset ℂ} {o : ℂ} {ρ : ℝ} (h : ρ ∈ radii A o) : 0 < ρ := by
  obtain ⟨q, -, hq, rfl⟩ := mem_radii.1 h
  exact dist_pos.2 hq

open scoped Classical in
/-- Every site other than `o` lies on exactly one ring. -/
theorem sum_card_ring (A : Finset ℂ) (o : ℂ) :
    ∑ ρ ∈ radii A o, #(ring A o ρ) = #(A.erase o) := by
  rw [card_eq_sum_card_fiberwise (f := fun q => dist q o) (s := A.erase o) (t := radii A o)
    fun q hq => mem_image_of_mem _ hq]
  refine sum_congr rfl fun ρ hρ => ?_
  congr 1
  ext q
  simp only [ring, mem_filter, mem_erase]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨?_, h1⟩, h2⟩
    rintro rfl
    rw [dist_self] at h2
    exact (radii_pos hρ).ne h2
  · rintro ⟨⟨-, h1⟩, h2⟩
    exact ⟨h1, h2⟩

open scoped Classical in
theorem card_ring_sub_one_le (A : Finset ℂ) {o p : ℂ} (hp : p ≠ o) (ρ : ℝ) :
    (#(ring A o ρ) : ℝ) - 1 ≤ 2 * #(lam A o p ρ) := by
  have h1 := card_erase_le_two_mul_card_lam A hp ρ
  have h2 := pred_card_le_card_erase (s := ring A o ρ) (a := p)
  have h3 : #(ring A o ρ) ≤ 2 * #(lam A o p ρ) + 1 := by omega
  have h4 : (#(ring A o ρ) : ℝ) ≤ 2 * #(lam A o p ρ) + 1 := by exact_mod_cast h3
  linarith

open scoped Classical in
theorem card_ring_le_of_notMem (A : Finset ℂ) {o p : ℂ} (hp : p ≠ o) {ρ : ℝ}
    (hpρ : p ∉ ring A o ρ) : (#(ring A o ρ) : ℝ) ≤ 2 * #(lam A o p ρ) := by
  have h1 := card_erase_le_two_mul_card_lam A hp ρ
  rw [erase_eq_of_notMem hpρ] at h1
  exact_mod_cast h1

open scoped Classical in
/-- The conclusion of `card_lam_inter_le` for the set `A` and the centre `o`. -/
def FewCommon (A : Finset ℂ) (o : ℂ) (ε δ : ℝ) : Prop :=
  ∀ (p p' : ℂ) (ρ ρ' : ℝ), p ≠ o → p' ≠ o → 0 < ρ → 0 < ρ' →
    ε * #A ≤ #(ring A o ρ) → ε * #A ≤ #(ring A o ρ') →
    ¬ (dist p o = dist p' o ∧ ρ = ρ') → ¬ (dist p o = ρ' ∧ ρ = dist p' o) →
    (#(lam A o p ρ ∩ lam A o p' ρ') : ℝ) ≤ δ * #A

/-! ### Few radii -/

open scoped Classical in
theorem card_radii_le {A : Finset ℂ} {K M : ℕ} {o : ℂ} {c ε δ ρ₁ : ℝ} (hK : rareCount A ≤ K)
    (hfew : FewCommon A o ε δ) (hρ₁ : 0 < ρ₁)
    (hring : c * #A ≤ #(ring A o ρ₁)) (hεc : ε ≤ c) (hM : 2 ≤ ((M : ℝ) + 1) * c)
    (hδ0 : 0 ≤ δ) (hδ : ((M : ℝ) + 1) ^ 2 * δ ≤ 1 / 8) (hn : 4 * K + 2 * M + 2 ≤ #A) :
    #(radii A o) ≤ M := by
  by_contra hcon
  obtain ⟨R', hR', hcard⟩ := exists_subset_card_eq (show M + 1 ≤ #(radii A o) by omega)
  have hAne : A.Nonempty := card_pos.1 (by omega)
  have hn0 : (0 : ℝ) < #A := by exact_mod_cast card_pos.2 hAne
  have hrep : ∀ ρ ∈ radii A o, ∃ q, q ∈ A ∧ q ≠ o ∧ dist q o = ρ := fun ρ hρ => mem_radii.1 hρ
  choose! rep hrepA hrepo hrepd using hrep
  have hring₁ : ε * #A ≤ #(ring A o ρ₁) :=
    (mul_le_mul_of_nonneg_right hεc hn0.le).trans hring
  have hpair : ∀ ρ ∈ R', ∀ ρ' ∈ R', ρ ≠ ρ' →
      (#(lam A o (rep ρ) ρ₁ ∩ lam A o (rep ρ') ρ₁) : ℝ) ≤ δ * #A := by
    intro ρ hρ ρ' hρ' hne
    have hρr := hR' hρ
    have hρr' := hR' hρ'
    refine hfew (rep ρ) (rep ρ') ρ₁ ρ₁ (hrepo ρ hρr) (hrepo ρ' hρr') hρ₁ hρ₁ hring₁ hring₁
      ?_ ?_
    · rintro ⟨h1, -⟩
      rw [hrepd ρ hρr, hrepd ρ' hρr'] at h1
      exact hne h1
    · rintro ⟨h1, h2⟩
      rw [hrepd ρ hρr] at h1
      rw [hrepd ρ' hρr'] at h2
      exact hne (h1.trans h2)
  have hclaim := claim_sum hK hAne R' (fun ρ => lam A o (rep ρ) ρ₁) (mul_nonneg hδ0 hn0.le)
    (fun ρ hρ => lam_subset_distSet (hrepA ρ (hR' hρ)) _) hpair
  have hlow : ∀ ρ ∈ R', (c * #A - 1) / 2 ≤ (#(lam A o (rep ρ) ρ₁) : ℝ) := by
    intro ρ hρ
    have := card_ring_sub_one_le A (hrepo ρ (hR' hρ)) ρ₁
    linarith
  have hsum : (#R' : ℝ) * ((c * #A - 1) / 2) ≤ ∑ ρ ∈ R', (#(lam A o (rep ρ) ρ₁) : ℝ) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum hlow
  rw [hcard] at hsum hclaim
  push_cast at hsum hclaim
  have h1 : ((M : ℝ) + 1) ^ 2 * (δ * (#A : ℝ)) ≤ 1 / 8 * (#A : ℝ) := by
    calc ((M : ℝ) + 1) ^ 2 * (δ * (#A : ℝ)) = (((M : ℝ) + 1) ^ 2 * δ) * (#A : ℝ) := by ring
      _ ≤ 1 / 8 * (#A : ℝ) := mul_le_mul_of_nonneg_right hδ hn0.le
  have h2 : 2 * (#A : ℝ) ≤ ((M : ℝ) + 1) * c * #A := mul_le_mul_of_nonneg_right hM hn0.le
  have h3 : (4 * K + 2 * M + 2 : ℝ) ≤ #A := by exact_mod_cast hn
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have h4 : ((M : ℝ) + 1) * ((c * #A - 1) / 2) =
      (((M : ℝ) + 1) * c * #A - ((M : ℝ) + 1)) / 2 := by ring
  rw [h4] at hsum
  linarith

/-! ### All sites on one ring -/

open scoped Classical in
/-- The final computation of `all_on_ring`. -/
theorem all_on_ring_arith {n c ε δ K M R₁ L₀ sL sR sS cI cL : ℝ} (hn0 : 0 < n)
    (hclaim : L₀ + sL ≤ n / 2 + K + cI ^ 2 * (δ * n))
    (hcI0 : 0 ≤ cI) (hcI : cI ≤ M + 1) (hδ0 : 0 ≤ δ) (hδ : (M + 1) ^ 2 * δ ≤ c / 8)
    (hlow1 : R₁ ≤ 2 * L₀) (hring : c * n ≤ R₁) (hlow2 : sR - cL ≤ 2 * sL) (hcL : cL ≤ M)
    (hsplit : n - 1 ≤ sR + sS) (hsmall : sS ≤ M * (ε * n))
    (hε : ε * (4 * (M + 1)) = c) (hε0 : 0 ≤ ε) :
    c * n ≤ 4 * K + 2 * M + 2 := by
  have h1 : cI ^ 2 * (δ * n) ≤ c / 8 * n := by
    have e1 : cI ^ 2 ≤ (M + 1) ^ 2 := pow_le_pow_left₀ hcI0 hcI 2
    calc cI ^ 2 * (δ * n) ≤ (M + 1) ^ 2 * (δ * n) :=
          mul_le_mul_of_nonneg_right e1 (mul_nonneg hδ0 hn0.le)
      _ = ((M + 1) ^ 2 * δ) * n := by ring
      _ ≤ c / 8 * n := mul_le_mul_of_nonneg_right hδ hn0.le
  have h2 : M * (ε * n) ≤ c / 4 * n := by
    have e1 : M * ε ≤ c / 4 := by linarith
    calc M * (ε * n) = (M * ε) * n := by ring
      _ ≤ c / 4 * n := mul_le_mul_of_nonneg_right e1 hn0.le
  linarith

open scoped Classical in
theorem all_on_ring {A : Finset ℂ} {K M : ℕ} {o : ℂ} {c ε δ ρ₁ : ℝ} (hK : rareCount A ≤ K)
    (hfew : FewCommon A o ε δ) (hρ₁ : 0 < ρ₁)
    (hring : c * #A ≤ #(ring A o ρ₁)) (hrad : #(radii A o) ≤ M) (hε0 : 0 ≤ ε) (hεc : ε ≤ c)
    (hε : ε * (4 * ((M : ℝ) + 1)) = c) (hδ0 : 0 ≤ δ) (hδ : ((M : ℝ) + 1) ^ 2 * δ ≤ c / 8)
    (hn : (4 * K + 2 * M + 2 : ℝ) < c * #A) :
    ∀ q ∈ A, q ≠ o → dist q o = ρ₁ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨p₂, hp₂A, hp₂o, hp₂ρ⟩ := hcon
  have hAne : A.Nonempty := ⟨p₂, hp₂A⟩
  have hn0 : (0 : ℝ) < #A := by exact_mod_cast card_pos.2 hAne
  have hrep : ∀ ρ ∈ radii A o, ∃ q, q ∈ A ∧ q ≠ o ∧ dist q o = ρ := fun ρ hρ => mem_radii.1 hρ
  choose! rep hrepA hrepo hrepd using hrep
  set Large := (radii A o).filter fun ρ => ε * #A ≤ #(ring A o ρ) with hLarge
  have hLsub : Large ⊆ radii A o := filter_subset _ _
  have hLcard : #Large ≤ M := (card_le_card hLsub).trans hrad
  set g : ℝ → ℂ × ℝ := fun ρ => (rep ρ, ρ) with hg
  have hginj : Function.Injective g := fun a b h => congrArg Prod.snd h
  have hnotin : (p₂, ρ₁) ∉ Large.image g := by
    intro hmem
    obtain ⟨ρ, hρ, e⟩ := mem_image.1 hmem
    have e1 : rep ρ = p₂ := congrArg Prod.fst e
    have e2 : ρ = ρ₁ := congrArg Prod.snd e
    exact hp₂ρ (by rw [← e1, hrepd ρ (hLsub hρ), e2])
  have hIcard : (#(insert (p₂, ρ₁) (Large.image g)) : ℝ) ≤ M + 1 := by
    have h1 : #(insert (p₂, ρ₁) (Large.image g)) ≤ M + 1 := by
      rw [card_insert_of_notMem hnotin, card_image_of_injective _ hginj]
      omega
    exact_mod_cast h1
  have hIA : ∀ i ∈ insert (p₂, ρ₁) (Large.image g), i.1 ∈ A := by
    intro i hi
    rcases mem_insert.1 hi with rfl | hi
    · exact hp₂A
    · obtain ⟨ρ, hρ, rfl⟩ := mem_image.1 hi
      exact hrepA ρ (hLsub hρ)
  have hring₁ : ε * #A ≤ #(ring A o ρ₁) :=
    (mul_le_mul_of_nonneg_right hεc hn0.le).trans hring
  have hmix : ∀ ρ ∈ Large, (#(lam A o p₂ ρ₁ ∩ lam A o (rep ρ) ρ) : ℝ) ≤ δ * #A := by
    intro ρ hρ
    have hρr := hLsub hρ
    refine hfew p₂ (rep ρ) ρ₁ ρ hp₂o (hrepo ρ hρr) hρ₁ (radii_pos hρr) hring₁
      (mem_filter.1 hρ).2 ?_ ?_
    · rintro ⟨h1, h2⟩
      rw [hrepd ρ hρr] at h1
      exact hp₂ρ (h1.trans h2.symm)
    · rintro ⟨h1, h2⟩
      rw [hrepd ρ hρr] at h2
      exact hp₂ρ (h1.trans h2.symm)
  have hpair : ∀ i ∈ insert (p₂, ρ₁) (Large.image g), ∀ j ∈ insert (p₂, ρ₁) (Large.image g),
      i ≠ j → (#(lam A o i.1 i.2 ∩ lam A o j.1 j.2) : ℝ) ≤ δ * #A := by
    intro i hi j hj hij
    rcases mem_insert.1 hi with rfl | hi
    · rcases mem_insert.1 hj with rfl | hj
      · exact absurd rfl hij
      · obtain ⟨ρ, hρ, rfl⟩ := mem_image.1 hj
        exact hmix ρ hρ
    · obtain ⟨ρ, hρ, rfl⟩ := mem_image.1 hi
      rcases mem_insert.1 hj with rfl | hj
      · rw [inter_comm]; exact hmix ρ hρ
      · obtain ⟨ρ', hρ', rfl⟩ := mem_image.1 hj
        have hne : ρ ≠ ρ' := fun h => hij (by rw [h])
        have hρr := hLsub hρ
        have hρr' := hLsub hρ'
        refine hfew (rep ρ) (rep ρ') ρ ρ' (hrepo ρ hρr) (hrepo ρ' hρr') (radii_pos hρr)
          (radii_pos hρr') (mem_filter.1 hρ).2 (mem_filter.1 hρ').2 ?_ ?_
        · rintro ⟨-, h2⟩
          exact hne h2
        · rintro ⟨h1, -⟩
          rw [hrepd ρ hρr] at h1
          exact hne h1
  have hclaim := claim_sum hK hAne (insert (p₂, ρ₁) (Large.image g))
    (fun i => lam A o i.1 i.2) (mul_nonneg hδ0 hn0.le)
    (fun i hi => lam_subset_distSet (hIA i hi) _) hpair
  rw [sum_insert hnotin, sum_image fun a _ b _ h => hginj h] at hclaim
  -- lower bounds
  have hp₂ring : p₂ ∉ ring A o ρ₁ := fun h => hp₂ρ (mem_ring.1 h).2
  have hlow1 := card_ring_le_of_notMem A hp₂o hp₂ring
  have hlow2 : ∑ ρ ∈ Large, (#(ring A o ρ) : ℝ) - #Large ≤
      2 * ∑ ρ ∈ Large, (#(lam A o (rep ρ) ρ) : ℝ) := by
    have e1 : ∑ ρ ∈ Large, ((#(ring A o ρ) : ℝ) - 1) ≤
        ∑ ρ ∈ Large, 2 * (#(lam A o (rep ρ) ρ) : ℝ) :=
      sum_le_sum fun ρ hρ => card_ring_sub_one_le A (hrepo ρ (hLsub hρ)) ρ
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, ← mul_sum] at e1
    exact e1
  -- counting sites
  have hsites : (#A : ℝ) - 1 ≤ ∑ ρ ∈ radii A o, (#(ring A o ρ) : ℝ) := by
    have e1 := sum_card_ring A o
    have e2 := pred_card_le_card_erase (s := A) (a := o)
    have e3 : #A ≤ (∑ ρ ∈ radii A o, #(ring A o ρ)) + 1 := by omega
    have e4 : (#A : ℝ) ≤ ((∑ ρ ∈ radii A o, #(ring A o ρ) : ℕ) : ℝ) + 1 := by exact_mod_cast e3
    push_cast at e4
    linarith
  have hsplit := sum_filter_add_sum_filter_not (radii A o)
    (fun ρ => ε * #A ≤ #(ring A o ρ)) (fun ρ => (#(ring A o ρ) : ℝ))
  have hsmall : ∑ ρ ∈ (radii A o).filter (fun ρ => ¬ ε * #A ≤ #(ring A o ρ)),
      (#(ring A o ρ) : ℝ) ≤ M * (ε * #A) := by
    calc ∑ ρ ∈ (radii A o).filter (fun ρ => ¬ ε * #A ≤ #(ring A o ρ)), (#(ring A o ρ) : ℝ)
        ≤ ∑ _ρ ∈ (radii A o).filter (fun ρ => ¬ ε * #A ≤ #(ring A o ρ)), ε * #A :=
          sum_le_sum fun ρ hρ => (not_le.1 (mem_filter.1 hρ).2).le
      _ = #((radii A o).filter (fun ρ => ¬ ε * #A ≤ #(ring A o ρ))) * (ε * #A) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ M * (ε * #A) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hε0 hn0.le)
          exact_mod_cast (card_le_card (filter_subset _ _)).trans hrad
  have hfinal := all_on_ring_arith (n := #A) (c := c) (ε := ε) (δ := δ) (K := K) (M := M)
    (cL := #Large) hn0 hclaim (Nat.cast_nonneg _) hIcard hδ0 hδ hlow1 hring hlow2
    (by exact_mod_cast hLcard) (by rw [hsplit]; exact hsites) hsmall hε hε0
  linarith

/-! ### A single ring has many rare distances -/

open scoped Classical in
/-- If all sites other than `o` are on `S(o, ρ₁)`, a distance other than `ρ₁` is realised
at most twice from each site. -/
theorem card_pairsAt_le_of_single_ring {A : Finset ℂ} {o : ℂ} {ρ₁ d : ℝ}
    (hall : ∀ q ∈ A, q ≠ o → dist q o = ρ₁) (hd : d ≠ ρ₁) : #(pairsAt A d) ≤ 2 * #A := by
  have h1 : #(pairsAt A d) ≤ 2 * #((pairsAt A d).image Prod.fst) := by
    refine card_le_mul_card_image _ 2 fun x _ => ?_
    by_contra hcon
    obtain ⟨e₁, h₁, e₂, h₂, e₃, h₃, h12, h13, h23⟩ := two_lt_card.1 (not_le.1 hcon)
    obtain ⟨m₁, f₁⟩ := mem_filter.1 h₁
    obtain ⟨m₂, f₂⟩ := mem_filter.1 h₂
    obtain ⟨m₃, f₃⟩ := mem_filter.1 h₃
    obtain ⟨a₁, b₁, c₁, d₁⟩ := mem_pairsAt.1 m₁
    obtain ⟨a₂, b₂, c₂, d₂⟩ := mem_pairsAt.1 m₂
    obtain ⟨a₃, b₃, c₃, d₃⟩ := mem_pairsAt.1 m₃
    rw [f₁] at a₁ c₁ d₁
    rw [f₂] at c₂ d₂
    rw [f₃] at c₃ d₃
    -- the common first point is not `o`
    have hxo : x ≠ o := by
      rintro rfl
      exact hd (d₁.symm.trans ((dist_comm _ _).trans (hall _ b₁ (Ne.symm c₁))))
    have hx := hall x a₁ hxo
    have hy : ∀ y ∈ A, dist x y = d → dist y o = ρ₁ := by
      intro y hyA hyd
      refine hall y hyA ?_
      rintro rfl
      exact hd (hyd.symm.trans hx)
    have r₁ := hy _ b₁ d₁
    have r₂ := hy _ b₂ d₂
    have r₃ := hy _ b₃ d₃
    rcases eq_or_eq_or_eq_of_dist_eq hxo
      (by rw [dist_comm e₁.2 x, dist_comm e₂.2 x, d₁, d₂])
      (by rw [dist_comm e₁.2 x, dist_comm e₃.2 x, d₁, d₃])
      (r₁.trans r₂.symm) (r₁.trans r₃.symm) with h | h | h
    · exact h12 (Prod.ext (f₁.trans f₂.symm) h)
    · exact h13 (Prod.ext (f₁.trans f₃.symm) h)
    · exact h23 (Prod.ext (f₂.trans f₃.symm) h)
  have h2 : #((pairsAt A d).image Prod.fst) ≤ #A := by
    refine card_le_card fun x hx => ?_
    obtain ⟨e, he, rfl⟩ := mem_image.1 hx
    exact (mem_pairsAt.1 he).1
  omega

open scoped Classical in
theorem rare_of_single_ring {A : Finset ℂ} {K : ℕ} {o : ℂ} {ρ₁ : ℝ} (hK : rareCount A ≤ K)
    (hall : ∀ q ∈ A, q ≠ o → dist q o = ρ₁) (hn : 2 * K + 6 ≤ #A) : False := by
  have h2 : 1 < #A := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 h2
  obtain ⟨p₁, hp₁A, hp₁o⟩ : ∃ p ∈ A, p ≠ o := by
    by_cases hao : a = o
    · exact ⟨b, hb, fun h => hab (hao.trans h.symm)⟩
    · exact ⟨a, ha, hao⟩
  have hsub : (lam A o p₁ ρ₁).erase ρ₁ ⊆ rareSet A := by
    intro d hd
    obtain ⟨hdρ, hdl⟩ := mem_erase.1 hd
    exact mem_rareSet.2 ⟨lam_subset_distSet hp₁A ρ₁ hdl,
      card_pairsAt_le_of_single_ring hall hdρ⟩
  have h3 : #((lam A o p₁ ρ₁).erase ρ₁) ≤ K := (card_le_card hsub).trans hK
  have h4 := pred_card_le_card_erase (s := lam A o p₁ ρ₁) (a := ρ₁)
  have h5 := card_erase_le_two_mul_card_lam A hp₁o ρ₁
  have h6 := pred_card_le_card_erase (s := ring A o ρ₁) (a := p₁)
  have h7 : #(A.erase o) ≤ #(ring A o ρ₁) := by
    refine card_le_card fun q hq => ?_
    obtain ⟨hqo, hqA⟩ := mem_erase.1 hq
    exact mem_ring.2 ⟨hqA, hall q hqA hqo⟩
  have h8 := pred_card_le_card_erase (s := A) (a := o)
  omega

/-! ### Lemma 3.1 -/

open scoped Classical in
/-- **Lemma 3.1 (No heavy circle).** For fixed `K` and `c > 0`, if `A` is large and has at
most `K` rare distances, then no circle contains `c · #A` points of `A`. -/
theorem no_heavy_circle (K : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ n₀ : ℕ, ∀ A : Finset ℂ, n₀ ≤ #A → rareCount A ≤ K →
      ∀ (z : ℂ) (ρ : ℝ), (#(A.filter fun p => dist p z = ρ) : ℝ) < c * #A := by
  have hc'0 : 0 < min c 1 := lt_min hc one_pos
  have hc'1 : min c 1 ≤ 1 := min_le_right _ _
  set c' := min c 1 with hc'
  set M := ⌈2 / c'⌉₊ with hM
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hMc : 2 ≤ ((M : ℝ) + 1) * c' := by
    have h1 : 2 / c' ≤ M := Nat.le_ceil _
    rw [div_le_iff₀ hc'0] at h1
    linarith
  have hε0 : 0 < c' / (4 * ((M : ℝ) + 1)) := by positivity
  have hδ0 : 0 < c' / (8 * ((M : ℝ) + 1) ^ 2) := by positivity
  set ε := c' / (4 * ((M : ℝ) + 1)) with hε
  set δ := c' / (8 * ((M : ℝ) + 1) ^ 2) with hδ
  have hεeq : ε * (4 * ((M : ℝ) + 1)) = c' := by rw [hε]; field_simp
  have hεc : ε ≤ c' := by
    rw [hε]
    exact div_le_self hc'0.le (by linarith)
  have hδeq : ((M : ℝ) + 1) ^ 2 * δ = c' / 8 := by rw [hδ]; field_simp
  obtain ⟨n₁, hn₁⟩ := card_lam_inter_le K hε0 hδ0
  refine ⟨max n₁ (max (4 * K + 2 * M + 6) ⌈(4 * K + 2 * M + 3 : ℝ) / c'⌉₊), ?_⟩
  intro A hA hK z ρ
  by_contra hcon
  rw [not_lt] at hcon
  have hA1 : n₁ ≤ #A := (le_max_left _ _).trans hA
  have hA2 : 4 * K + 2 * M + 6 ≤ #A := ((le_max_left _ _).trans (le_max_right _ _)).trans hA
  have hA3 : (4 * K + 2 * M + 3 : ℝ) / c' ≤ #A :=
    (Nat.le_ceil _).trans
      (by exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hA)
  rw [div_le_iff₀ hc'0] at hA3
  have hn0 : (0 : ℝ) < #A := by
    have : 0 < #A := by omega
    exact_mod_cast this
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hring : c' * #A ≤ #(ring A z ρ) :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hn0.le).trans hcon
  have hρ : 0 < ρ := by
    have h2 : 1 < #(ring A z ρ) := by
      have : (1 : ℝ) < #(ring A z ρ) := by linarith
      exact_mod_cast this
    obtain ⟨q₁, hq₁, q₂, hq₂, hne⟩ := one_lt_card.1 h2
    by_contra hρ'
    have e1 := (mem_ring.1 hq₁).2
    have e2 := (mem_ring.1 hq₂).2
    have z1 : dist q₁ z = 0 := le_antisymm (by linarith) dist_nonneg
    have z2 : dist q₂ z = 0 := le_antisymm (by linarith) dist_nonneg
    exact hne ((dist_eq_zero.1 z1).trans (dist_eq_zero.1 z2).symm)
  have hfew : FewCommon A z ε δ := fun p p' ρ ρ' h1 h2 h3 h4 h5 h6 h7 h8 =>
    hn₁ A hA1 hK z p p' ρ ρ' h1 h2 h3 h4 h5 h6 h7 h8
  have hrad : #(radii A z) ≤ M :=
    card_radii_le hK hfew hρ hring hεc hMc hδ0.le (by rw [hδeq]; linarith) (by omega)
  have hall := all_on_ring hK hfew hρ hring hrad hε0.le hεc hεeq hδ0.le hδeq.le
    (by linarith)
  exact rare_of_single_ring hK hall (by omega)

end RareDistances.CircleAux
