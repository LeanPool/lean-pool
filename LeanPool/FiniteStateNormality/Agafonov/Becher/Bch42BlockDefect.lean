/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Agafonov/Becher/Bch42BlockDefect.lean
module

public import LeanPool.FiniteStateNormality.Agafonov.Becher.Transducer
public import LeanPool.FiniteStateNormality.Agafonov.Becher.Bch22Ratios
public import LeanPool.FiniteStateNormality.Agafonov.Becher.Bch33PrefixCodes
public import LeanPool.FiniteStateNormality.Agafonov.Becher.Bch33BlockMachine
public import LeanPool.FiniteStateNormality.Agafonov.Becher.Bch33ConditionalCode
public import LeanPool.FiniteStateNormality.Agafonov.Becher.Bch41Join
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Conditional coding for aligned blocks

Becher, Carton and Heiber (2018), *Finite-state independence*,
Proposition 4.2, transport step. A defective joint frequency of
aligned blocks gives a positive conditional law with cost below the
block length. Grouping several aligned blocks amortizes the prefix-code
overhead, while the implemented transducer continues to read and write
the original alphabet.
-/

@[expose] public section



namespace Agafonov.Becher

open Filter Topology
open scoped BigOperators ENNReal

noncomputable section

private def blockPairCount {A : Type*} [DecidableEq A]
    (x y : ℕ → A) (p : A × A) (n : ℕ) : ℕ :=
  ((Finset.range n).filter (fun i => (x i, y i) = p)).card

private def blockPairFrequency {A : Type*} [DecidableEq A]
    (x y : ℕ → A) (p : A × A) (n : ℕ) : ℝ :=
  (blockPairCount x y p n : ℝ) / (n : ℝ)

private theorem blockPairCount_le {A : Type*} [DecidableEq A]
    (x y : ℕ → A) (p : A × A) (n : ℕ) :
    blockPairCount x y p n ≤ n := by
  calc
    blockPairCount x y p n ≤ (Finset.range n).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    _ = n := Finset.card_range n

private theorem blockPairFrequency_mem_Icc {A : Type*} [DecidableEq A]
    (x y : ℕ → A) (p : A × A) (n : ℕ) :
    blockPairFrequency x y p n ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · by_cases hn : n = 0
    · subst n
      simp [blockPairFrequency]
    · have hnR : 0 < (n : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hn
      change (blockPairCount x y p n : ℝ) / (n : ℝ) ≤ 1
      apply (div_le_iff₀ hnR).mpr
      rw [one_mul]
      exact_mod_cast blockPairCount_le x y p n

private theorem blockPairCount_sum {A : Type*} [Fintype A] [DecidableEq A]
    (x y : ℕ → A) (n : ℕ) :
    (∑ p : A × A, blockPairCount x y p n) = n := by
  simp only [blockPairCount, Finset.card_filter]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _i ∈ Finset.range n, (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro i _
      simp
    _ = n := by simp

private theorem blockPairFrequency_sum {A : Type*} [Fintype A] [DecidableEq A]
    (x y : ℕ → A) {n : ℕ} (hn : 0 < n) :
    (∑ p : A × A, blockPairFrequency x y p n) = 1 := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  simp only [blockPairFrequency, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Nat.cast_sum, blockPairCount_sum, mul_inv_cancel₀ hnR]

/-- A further cofinal subsequence has a limiting joint law, retaining
the two prescribed distinct cell limits. -/
private theorem block_joint_limit_with_defect {A : Type*} [Fintype A]
    [DecidableEq A] (x y : ℕ → A) (c c' d : A) (m : ℕ → ℕ)
    (hm : StrictMono m) (l l' : ℝ) (hne : l ≠ l')
    (hl : Tendsto (fun n => blockPairFrequency x y (c, d) (m n)) atTop (𝓝 l))
    (hl' : Tendsto (fun n => blockPairFrequency x y (c', d) (m n)) atTop (𝓝 l')) :
    ∃ (s : ℕ → ℕ) (π : A × A → ℝ),
      StrictMono s ∧ (∀ p, 0 ≤ π p) ∧ (∑ p, π p) = 1 ∧
      π (c, d) ≠ π (c', d) ∧
      ∀ p, Tendsto (fun n => blockPairFrequency x y p (s n)) atTop (𝓝 (π p)) := by
  classical
  let f : ℕ → (A × A → ℝ) := fun n p => blockPairFrequency x y p (m n)
  have hcompact :
      IsCompact {v : A × A → ℝ | ∀ p, v p ∈ Set.Icc (0 : ℝ) 1} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  have hf (n : ℕ) :
      f n ∈ {v : A × A → ℝ | ∀ p, v p ∈ Set.Icc (0 : ℝ) 1} := by
    intro p
    exact blockPairFrequency_mem_Icc x y p (m n)
  obtain ⟨π, hπ, φ, hφ, hlim⟩ := hcompact.tendsto_subseq hf
  let s : ℕ → ℕ := m ∘ φ
  have hs : StrictMono s := hm.comp hφ
  have hcell (p : A × A) :
      Tendsto (fun n => blockPairFrequency x y p (s n)) atTop (𝓝 (π p)) := by
    have H := (tendsto_pi_nhds.mp hlim) p
    change Tendsto (fun n => blockPairFrequency x y p (m (φ n)))
      atTop (𝓝 (π p)) at H
    exact H
  have hc : π (c, d) = l :=
    tendsto_nhds_unique (hcell (c, d)) (hl.comp hφ.tendsto_atTop)
  have hc' : π (c', d) = l' :=
    tendsto_nhds_unique (hcell (c', d)) (hl'.comp hφ.tendsto_atTop)
  have hnonneg (p : A × A) : 0 ≤ π p := (hπ p).1
  have hsum := tendsto_finsetSum (Finset.univ : Finset (A × A))
    (fun p _ => hcell p)
  have hpositive : ∀ᶠ n : ℕ in atTop, 0 < s n :=
    hs.tendsto_atTop.eventually (eventually_gt_atTop 0)
  have hone :
      Tendsto (fun n => ∑ p : A × A, blockPairFrequency x y p (s n))
        atTop (𝓝 (1 : ℝ)) := by
    apply (tendsto_const_nhds (x := (1 : ℝ))).congr'
    filter_upwards [hpositive] with n hn
    exact (blockPairFrequency_sum x y hn).symm
  have hmass : (∑ p, π p) = 1 := tendsto_nhds_unique hsum hone
  refine ⟨s, π, hs, hnonneg, hmass, ?_, hcell⟩
  rw [hc, hc']
  exact hne

private def blockCost {b r : ℕ}
    (R : (Fin r → Fin b) → (Fin r → Fin b) → ℝ)
    (p : (Fin r → Fin b) × (Fin r → Fin b)) : ℝ :=
  -Real.logb b (R p.2 p.1)

/-- Transfer the one-block conditional law to the aligned block alphabet.
The base changes from b^r to b, multiplying the expected cost by r. -/
private theorem exists_positive_block_weights {b r : ℕ}
    (hb : 2 ≤ b) (hr : 1 ≤ r)
    (π : (Fin r → Fin b) × (Fin r → Fin b) → ℝ)
    (hπ : ∀ p, 0 ≤ π p) (hmass : ∑ p, π p = 1)
    (c c' d : Fin r → Fin b)
    (hdefect : π (c, d) ≠ π (c', d)) :
    ∃ R : (Fin r → Fin b) → (Fin r → Fin b) → ℝ,
      (∀ e a, 0 < R e a) ∧ (∀ e, ∑ a, R e a = 1) ∧
      (∑ p, π p * blockCost R p) < r := by
  classical
  let B := Fin r → Fin b
  let N := Fintype.card B
  let e : B ≃ Fin N := Fintype.equivFin B
  let eprod : B × B ≃ Fin N × Fin N := Equiv.prodCongr e e
  have hN : 2 ≤ N := by
    have hinj : Function.Injective (fun a : Fin b => fun _ : Fin r => a) := by
      intro a a' heq
      exact congrFun heq ⟨0, Nat.succ_le_iff.mp hr⟩
    have hc := Fintype.card_le_of_injective _ hinj
    exact hb.trans (by simpa only [Fintype.card_fin] using hc)
  have hcardNat : N = b ^ r := by
    dsimp [N, B]
    rw [Fintype.card_fun]
    simp
  have hNreal : (1 : ℝ) < (N : ℝ) := by
    exact_mod_cast (show 1 < N by omega)
  have hN0 : (N : ℝ) ≠ 0 :=
    ne_of_gt (lt_trans zero_lt_one hNreal)
  have hN1 : (N : ℝ) ≠ 1 := ne_of_gt hNreal
  have hNm1 : (N : ℝ) ≠ -1 :=
    ne_of_gt (lt_trans (by norm_num : (-1 : ℝ) < 1) hNreal)
  have hbR : (1 : ℝ) < (b : ℝ) := by
    exact_mod_cast (show 1 < b by omega)
  have hself : Real.logb (b : ℝ) (N : ℝ) = (r : ℝ) := by
    rw [hcardNat, Nat.cast_pow, Real.logb_pow, Real.logb_self_eq_one hbR]
    simp
  have hlogbase (z : ℝ) :
      Real.logb (b : ℝ) z = (r : ℝ) * Real.logb (N : ℝ) z := by
    have hmul : Real.logb (b : ℝ) (N : ℝ) * Real.logb (N : ℝ) z =
        Real.logb (b : ℝ) z :=
      Real.mul_logb hN0 hN1 hNm1
    calc
      Real.logb (b : ℝ) z =
          Real.logb (b : ℝ) (N : ℝ) * Real.logb (N : ℝ) z := hmul.symm
      _ = (r : ℝ) * Real.logb (N : ℝ) z := by rw [hself]
  let π' : Fin N × Fin N → ℝ := fun p => π (e.symm p.1, e.symm p.2)
  have hπ' (p : Fin N × Fin N) : 0 ≤ π' p :=
    hπ (e.symm p.1, e.symm p.2)
  have hmass' : (∑ p : Fin N × Fin N, π' p) = 1 := by
    calc
      _ = ∑ p : B × B, π p := by
        exact Fintype.sum_equiv eprod.symm
          (fun p : Fin N × Fin N => π' p)
          (fun p : B × B => π p)
          (by intro p; rfl)
      _ = 1 := hmass
  have hdefect' : π' (e c, e d) ≠ π' (e c', e d) := by
    simpa [π'] using hdefect
  obtain ⟨R', hRpos', hRsum', hRcost'⟩ :=
    exists_positive_conditional_weights hN π' hπ' hmass' (e c) (e c') (e d) hdefect'
  let R (v u : B) : ℝ := R' (e v) (e u)
  have hRpos (v u : B) : 0 < R v u := hRpos' (e v) (e u)
  have hRsum (v : B) : (∑ u : B, R v u) = 1 := by
    calc
      _ = ∑ u : Fin N, R' (e v) u := by
        exact Fintype.sum_equiv e
          (fun u : B => R' (e v) (e u))
          (fun u : Fin N => R' (e v) u)
          (by intro u; rfl)
      _ = 1 := hRsum' (e v)
  have hcostEq :
      (∑ p : B × B, π p * blockCost R p) =
        (r : ℝ) *
          (∑ p : Fin N × Fin N,
            π' p * (-Real.logb (N : ℝ) (R' p.2 p.1))) := by
    calc
      _ = ∑ p : B × B,
          (r : ℝ) * (π p * (-Real.logb (N : ℝ) (R' (e p.2) (e p.1)))) := by
        apply Finset.sum_congr rfl
        intro p _
        change π p * (-Real.logb (b : ℝ) (R' (e p.2) (e p.1))) =
          (r : ℝ) * (π p * (-Real.logb (N : ℝ) (R' (e p.2) (e p.1))))
        rw [hlogbase]
        ring
      _ = (r : ℝ) *
          ∑ p : B × B, π p * (-Real.logb (N : ℝ) (R' (e p.2) (e p.1))) := by
        rw [← Finset.mul_sum]
      _ = (r : ℝ) *
          ∑ p : Fin N × Fin N, π' p * (-Real.logb (N : ℝ) (R' p.2 p.1)) := by
        congr 1
        exact Fintype.sum_equiv eprod
          (fun p : B × B => π p * (-Real.logb (N : ℝ) (R' (e p.2) (e p.1))))
          (fun p : Fin N × Fin N => π' p * (-Real.logb (N : ℝ) (R' p.2 p.1)))
          (by intro p; simp [π', eprod])
  refine ⟨R, hRpos, hRsum, ?_⟩
  rw [hcostEq]
  have hrNat : 0 < r := lt_of_lt_of_le Nat.zero_lt_one hr
  have hmul := mul_lt_mul_of_pos_left hRcost' (Nat.cast_pos.mpr hrNat)
  rwa [mul_one] at hmul

private def macroSplitWord {b r g : ℕ}
    (u : Fin (g * r) → Fin b) : Fin g → Fin r → Fin b :=
  fun j s => u (finProdFinEquiv (j, s))

private def macroBlockEquiv (b r g : ℕ) :
    (Fin (g * r) → Fin b) ≃ (Fin g → Fin r → Fin b) where
  toFun := macroSplitWord
  invFun v := fun i => v (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  left_inv := by
    intro u
    funext i
    exact congrArg u (finProdFinEquiv.apply_symm_apply i)
  right_inv := by
    intro v
    funext j s
    simp [macroSplitWord]

/-- A prefix code for a group of aligned blocks, with the original
letter alphabet as its output alphabet. -/
private theorem exists_macro_block_code {b r g : ℕ}
    (hb : 2 ≤ b) (hr : 1 ≤ r) (hg : 1 ≤ g)
    (R : (Fin r → Fin b) → (Fin r → Fin b) → ℝ)
    (hpos : ∀ e a, 0 < R e a) (hsum : ∀ e, ∑ a, R e a = 1) :
    ∃ code : (Fin 2 → Fin (g * r) → Fin b) → List (Fin b),
      (∀ v : Fin (g * r) → Fin b,
        PrefixFree (fun u : Fin (g * r) → Fin b => code ![u, v])) ∧
      (∀ u, code u ≠ []) ∧
      ∀ u, ((code u).length : ℝ) ≤
        1 + ∑ j : Fin g,
          (-Real.logb b (R (macroSplitWord (u 1) j) (macroSplitWord (u 0) j))) := by
  classical
  let K := g * r
  have hK : 1 ≤ K := by
    dsimp [K]
    simpa using Nat.mul_le_mul hg hr
  have hcard : 2 ≤ Fintype.card (Fin K → Fin b) := by
    have hinj : Function.Injective (fun a : Fin b => fun _ : Fin K => a) := by
      intro a a' heq
      exact congrFun heq ⟨0, Nat.succ_le_iff.mp hK⟩
    have hc := Fintype.card_le_of_injective _ hinj
    exact hb.trans (by simpa only [Fintype.card_fin] using hc)
  let W (v u : Fin K → Fin b) : ℝ :=
    ∏ j : Fin g, R (macroSplitWord v j) (macroSplitWord u j)
  have hWpos (v u : Fin K → Fin b) : 0 < W v u := by
    change 0 < ∏ j : Fin g, R (macroSplitWord v j) (macroSplitWord u j)
    exact Finset.prod_pos (fun j _ => hpos (macroSplitWord v j) (macroSplitWord u j))
  have hWsum (v : Fin K → Fin b) : (∑ u : Fin K → Fin b, W v u) = 1 := by
    have hprod := Finset.prod_univ_sum
      (fun _ : Fin g => (Finset.univ : Finset (Fin r → Fin b)))
      (fun j a => R (macroSplitWord v j) a)
    calc
      _ = ∑ z : Fin g → Fin r → Fin b,
          ∏ j : Fin g, R (macroSplitWord v j) (z j) := by
        exact Fintype.sum_equiv (macroBlockEquiv b r g)
          (fun u : Fin K → Fin b => W v u)
          (fun z : Fin g → Fin r → Fin b =>
            ∏ j : Fin g, R (macroSplitWord v j) (z j))
          (by intro u; rfl)
      _ = 1 := by
        simpa [hsum] using hprod.symm
  have hex (v : Fin K → Fin b) :=
    exists_prefix_code_of_weights b hb hcard (W v) (hWpos v) (hWsum v).le
  choose C hCfree hCne hClen using hex
  let code : (Fin 2 → Fin K → Fin b) → List (Fin b) :=
    fun u => C (u 1) (u 0)
  refine ⟨code, ?_, ?_, ?_⟩
  · intro v
    exact hCfree v
  · intro u
    exact hCne (u 1) (u 0)
  · intro u
    have h := (hClen (u 1) (u 0)).le
    change ((C (u 1) (u 0)).length : ℝ) ≤
      1 - Real.logb b
        (∏ j : Fin g, R (macroSplitWord (u 1) j) (macroSplitWord (u 0) j)) at h
    rw [Real.logb_prod _ _ (fun j _ => (hpos (macroSplitWord (u 1) j)
      (macroSplitWord (u 0) j)).ne')] at h
    simpa only [Finset.sum_neg_distrib, sub_eq_add_neg] using h

private def macroLetterCost {b r : ℕ}
    (x y : ℕ → Fin b)
    (R : (Fin r → Fin b) → (Fin r → Fin b) → ℝ) (i : ℕ) : ℝ :=
  blockCost R (alignedBlock r x (i / r), alignedBlock r y (i / r)) / (r : ℝ)

private theorem macroLetterCost_block {b r : ℕ} (hr : 1 ≤ r)
    (x y : ℕ → Fin b)
    (R : (Fin r → Fin b) → (Fin r → Fin b) → ℝ) (j : ℕ) (s : Fin r) :
    macroLetterCost x y R (j * r + s.val) =
      blockCost R (alignedBlock r x j, alignedBlock r y j) / (r : ℝ) := by
  have hdiv : (j * r + s.val) / r = j := by
    rw [show j * r + s.val = s.val + j * r by omega,
      Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt s.isLt, Nat.zero_add]
  simp [macroLetterCost, hdiv]

private theorem macroLetterCost_sum_block {b r : ℕ} (hr : 1 ≤ r)
    (x y : ℕ → Fin b)
    (R : (Fin r → Fin b) → (Fin r → Fin b) → ℝ) (j : ℕ) :
    (∑ s : Fin r, macroLetterCost x y R (j * r + s.val)) =
      blockCost R (alignedBlock r x j, alignedBlock r y j) := by
  have hrR : (r : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hr))
  calc
    _ = ∑ s : Fin r,
        blockCost R (alignedBlock r x j, alignedBlock r y j) / (r : ℝ) := by
      apply Finset.sum_congr rfl
      intro s _
      exact macroLetterCost_block hr x y R j s
    _ = (∑ s : Fin r, blockCost R (alignedBlock r x j, alignedBlock r y j)) *
        (r : ℝ)⁻¹ := by
      simp only [div_eq_mul_inv]
      rw [Finset.sum_mul]
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hrR]

private theorem sum_block_cost (F : ℕ → ℝ) (q k : ℕ) :
    (∑ j ∈ Finset.range q, ∑ s : Fin k, F (j * k + s.val)) =
      ∑ i ∈ Finset.range (q * k), F i := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, ih, Nat.succ_mul, Finset.sum_range_add]
    exact congrArg (fun S : ℝ => (∑ i ∈ Finset.range (q * k), F i) + S)
      (Finset.sum_range (n := k) (fun i => F (q * k + i))).symm

private theorem macroLetterCost_sum {b r : ℕ} (hr : 1 ≤ r)
    (x y : ℕ → Fin b)
    (R : (Fin r → Fin b) → (Fin r → Fin b) → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range (n * r), macroLetterCost x y R i) =
      ∑ j ∈ Finset.range n,
        blockCost R (alignedBlock r x j, alignedBlock r y j) := by
  rw [← sum_block_cost (fun i => macroLetterCost x y R i) n r]
  apply Finset.sum_congr rfl
  intro j _
  exact macroLetterCost_sum_block hr x y R j

private theorem macroSplit_blockAt {b r g : ℕ}
    (x : ℕ → Fin b) (j : ℕ) (h : Fin g) :
    macroSplitWord (blockAt (g * r) x j) h =
      alignedBlock r x (j * g + h.val) := by
  funext s
  change x (j * (g * r) + (finProdFinEquiv (h, s)).val) =
    x ((j * g + h.val) * r + s.val)
  have hval : (finProdFinEquiv (h, s)).val = s.val + r * h.val := by
    simp [finProdFinEquiv]
  rw [hval]
  congr 1
  ring

private theorem macroLetterCost_group {b r g : ℕ} (hr : 1 ≤ r)
    (x y : ℕ → Fin b)
    (R : (Fin r → Fin b) → (Fin r → Fin b) → ℝ) (j : ℕ) :
    (∑ s : Fin (g * r),
      macroLetterCost x y R (j * (g * r) + s.val)) =
      ∑ h : Fin g,
        blockCost R
          (alignedBlock r x (j * g + h.val), alignedBlock r y (j * g + h.val)) := by
  calc
    _ = ∑ p : Fin g × Fin r,
        macroLetterCost x y R (j * (g * r) + (finProdFinEquiv p).val) := by
      exact Fintype.sum_equiv finProdFinEquiv.symm
        (fun s : Fin (g * r) =>
          macroLetterCost x y R (j * (g * r) + s.val))
        (fun p : Fin g × Fin r =>
          macroLetterCost x y R (j * (g * r) + (finProdFinEquiv p).val))
        (by intro s; simp [Nat.mod_add_div])
    _ = ∑ h : Fin g, ∑ s : Fin r,
        macroLetterCost x y R
          (j * (g * r) + (finProdFinEquiv (h, s)).val) := by
      rw [Fintype.sum_prod_type]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro h _
      calc
        _ = ∑ s : Fin r,
            macroLetterCost x y R ((j * g + h.val) * r + s.val) := by
          apply Finset.sum_congr rfl
          intro s _
          have hval : (finProdFinEquiv (h, s)).val = s.val + r * h.val := by
            simp [finProdFinEquiv]
          rw [hval]
          congr 1
          ring
        _ = blockCost R
            (alignedBlock r x (j * g + h.val), alignedBlock r y (j * g + h.val)) := by
          exact macroLetterCost_sum_block hr x y R (j * g + h.val)

private theorem flatMap_range_length {A : Type*} (f : ℕ → List A) (n : ℕ) :
    ((List.range n).flatMap f).length =
      ∑ j ∈ Finset.range n, (f j).length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
      List.length_append, Finset.sum_range_succ, ih]

/-- The output cost is bounded by its amortized cost on complete
macro-blocks, with all unfinished input retained in the bound. -/
private theorem blockOut_cost_le_on_run {b k : ℕ} (hk : 1 ≤ k)
    (code : (Fin 2 → Fin k → Fin b) → List (Fin b))
    (x y : ℕ → Fin b) (cost : ℕ → ℝ) (hcost : ∀ i, 0 ≤ cost i)
    (hlen : ∀ j,
      ((code (fun l => blockAt k (input2 x y l) j)).length : ℝ) ≤
        1 + ∑ s : Fin k, cost (j * k + s.val))
    (t : ℕ) :
    ((blockOut k code (input2 x y) t).length : ℝ) ≤
      (t : ℝ) / k + ∑ i ∈ Finset.range t, cost i := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hfloor : ((t / k : ℕ) : ℝ) ≤ (t : ℝ) / k := by
    apply (le_div_iff₀ hkR).mpr
    exact_mod_cast Nat.div_mul_le_self t k
  have hsum :
      (∑ i ∈ Finset.range ((t / k) * k), cost i) ≤
        ∑ i ∈ Finset.range t, cost i :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.div_mul_le_self t k)) (fun i _ _ => hcost i)
  unfold blockOut
  rw [flatMap_range_length, Nat.cast_sum]
  calc
    _ ≤ ∑ j ∈ Finset.range (t / k),
        (1 + ∑ s : Fin k, cost (j * k + s.val)) := by
      apply Finset.sum_le_sum
      intro j _
      exact hlen j
    _ = ((t / k : ℕ) : ℝ) +
        ∑ i ∈ Finset.range ((t / k) * k), cost i := by
      rw [Finset.sum_add_distrib, sum_block_cost]
      simp
    _ ≤ _ := add_le_add hfloor hsum

private theorem blockOut_ratio_le_on_run {b k : ℕ} (hk : 1 ≤ k)
    (code : (Fin 2 → Fin k → Fin b) → List (Fin b))
    (x y : ℕ → Fin b) (cost : ℕ → ℝ) (hcost : ∀ i, 0 ≤ cost i)
    (hlen : ∀ j,
      ((code (fun l => blockAt k (input2 x y l) j)).length : ℝ) ≤
        1 + ∑ s : Fin k, cost (j * k + s.val))
    {t : ℕ} (ht : 0 < t) :
    ((blockOut k code (input2 x y) t).length : ℝ) / t ≤
      1 / (k : ℝ) +
        (∑ i ∈ Finset.range t, cost i) / t := by
  have htR : 0 < (t : ℝ) := by exact_mod_cast ht
  calc
    _ ≤ ((t : ℝ) / k + ∑ i ∈ Finset.range t, cost i) / t :=
      div_le_div_of_nonneg_right
        (blockOut_cost_le_on_run hk code x y cost hcost hlen t) htR.le
    _ = _ := by
      rw [add_div, div_div, mul_comm (k : ℝ) (t : ℝ),
        ← div_div, div_self htR.ne']

private theorem blockPairSumCost {A : Type*} [Fintype A] [DecidableEq A]
    (x y : ℕ → A) (cost : A × A → ℝ) (n : ℕ) :
    (∑ p : A × A, ((blockPairCount x y p n : ℝ) * cost p)) =
      ∑ i ∈ Finset.range n, cost (x i, y i) := by
  classical
  calc
    _ = ∑ p : A × A, ∑ i ∈ Finset.range n,
        (if (x i, y i) = p then cost p else 0) := by
      apply Finset.sum_congr rfl
      intro p _
      simp only [blockPairCount, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : (x i, y i) = p <;> simp [h]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      simp

private theorem blockPairFrequencyCost {A : Type*} [Fintype A] [DecidableEq A]
    (x y : ℕ → A) (cost : A × A → ℝ) (n : ℕ) :
    (∑ p : A × A, (blockPairFrequency x y p n * cost p)) =
      (∑ i ∈ Finset.range n, cost (x i, y i)) / n := by
  calc
    _ = (∑ p : A × A, ((blockPairCount x y p n : ℝ) * cost p)) / n := by
      simp only [blockPairFrequency, div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p _
      ring
    _ = _ := by rw [blockPairSumCost]

private theorem macroCost_average {b r : ℕ} (hr : 1 ≤ r)
    (x y : ℕ → Fin b)
    (R : (Fin r → Fin b) → (Fin r → Fin b) → ℝ)
    {n : ℕ} (hn : 0 < n) :
    (∑ i ∈ Finset.range (n * r), macroLetterCost x y R i) /
        ((n * r : ℕ) : ℝ) =
      (1 / (r : ℝ)) *
        (∑ p : (Fin r → Fin b) × (Fin r → Fin b),
          blockPairFrequency (alignedBlock r x) (alignedBlock r y) p n *
            blockCost R p) := by
  have hrR : (r : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hr))
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  calc
    _ = (∑ j ∈ Finset.range n,
        blockCost R (alignedBlock r x j, alignedBlock r y j)) /
        ((n * r : ℕ) : ℝ) := by
      rw [macroLetterCost_sum hr]
    _ = (1 / (r : ℝ)) *
        ((∑ j ∈ Finset.range n,
          blockCost R (alignedBlock r x j, alignedBlock r y j)) / (n : ℝ)) := by
      rw [Nat.cast_mul]
      field_simp [hrR, hnR]
    _ = _ := by
      rw [(blockPairFrequencyCost (alignedBlock r x) (alignedBlock r y)
        (blockCost R) n).symm]

/-- A block-law defect gives a strictly deficient conditional cost in
the original base, measured per original letter. -/
private theorem conditional_block_ratio_lt_one {b r : ℕ}
    (hb : 2 ≤ b) (hr : 1 ≤ r)
    (x y : ℕ → Fin b) (s : ℕ → ℕ) (hs : StrictMono s)
    (π : (Fin r → Fin b) × (Fin r → Fin b) → ℝ)
    (hlim : ∀ p, Tendsto
      (fun n => blockPairFrequency (alignedBlock r x) (alignedBlock r y) p (s n))
      atTop (𝓝 (π p)))
    (R : (Fin r → Fin b) → (Fin r → Fin b) → ℝ)
    (hpos : ∀ e a, 0 < R e a) (hsum : ∀ e, ∑ a, R e a = 1)
    (hdef : (∑ p, π p * blockCost R p) < r) :
    rhoCond x y < 1 := by
  classical
  have hbR : (1 : ℝ) < (b : ℝ) := by
    exact_mod_cast (show 1 < b by omega)
  have hrNat : 0 < r := lt_of_lt_of_le Nat.zero_lt_one hr
  have hrR : 0 < (r : ℝ) := Nat.cast_pos.mpr hrNat
  let cost (i : ℕ) := macroLetterCost x y R i
  have hRle (e a : Fin r → Fin b) : R e a ≤ 1 := by
    rw [← hsum e]
    exact Finset.single_le_sum (fun v _ => (hpos e v).le) (Finset.mem_univ a)
  have hcost (i : ℕ) : 0 ≤ cost i := by
    change 0 ≤ blockCost R
      (alignedBlock r x (i / r), alignedBlock r y (i / r)) / (r : ℝ)
    apply div_nonneg
    · unfold blockCost
      exact neg_nonneg.mpr
        (Real.logb_nonpos hbR (hpos _ _).le (hRle _ _))
    · exact Nat.cast_nonneg _
  let C : ℝ := ∑ p, (π p * blockCost R p)
  have hC : C < r := hdef
  have hgap : 0 < (r : ℝ) - C := sub_pos.mpr hC
  obtain ⟨g, hglarge⟩ := exists_nat_gt (1 / ((r : ℝ) - C))
  have hgR : 0 < (g : ℝ) := (div_pos zero_lt_one hgap).trans hglarge
  have hg : 1 ≤ g := Nat.cast_pos.mp hgR
  have hsmall : 1 / (g : ℝ) < (r : ℝ) - C := by
    apply (div_lt_iff₀ hgR).mpr
    have hp := (div_lt_iff₀ hgap).mp hglarge
    simpa only [mul_comm] using hp
  let K := g * r
  have hKpos : 0 < K := by
    dsimp [K]
    exact Nat.mul_pos (Nat.cast_pos.mp hgR) hrNat
  have hkK : 1 ≤ K := Nat.succ_le_iff.mpr (by simpa [K] using hKpos)
  have hKreal : (K : ℝ) = (g : ℝ) * (r : ℝ) := by
    simp [K, Nat.cast_mul]
  have hrecip : 1 / (K : ℝ) = (1 / (g : ℝ)) / (r : ℝ) := by
    rw [hKreal]
    field_simp [hgR.ne', hrR.ne']
  have hsmall' : 1 / (K : ℝ) < ((r : ℝ) - C) / (r : ℝ) := by
    rw [hrecip]
    exact div_lt_div_of_pos_right hsmall hrR
  have hkcost : 1 / (K : ℝ) + C / (r : ℝ) < 1 := by
    calc
      _ < ((r : ℝ) - C) / (r : ℝ) + C / (r : ℝ) :=
        add_lt_add_of_lt_of_le hsmall' le_rfl
      _ = 1 := by
        rw [← add_div]
        have heq : (r : ℝ) - C + C = (r : ℝ) := by ring
        rw [heq, div_self hrR.ne']
  obtain ⟨code, hfree, hne, hlen⟩ :=
    exists_macro_block_code hb hr hg R hpos hsum
  have hsplitx (j : ℕ) (h : Fin g) :
      macroSplitWord (blockAt K x j) h = alignedBlock r x (j * g + h.val) := by
    simpa [K] using macroSplit_blockAt x j h
  have hsplity (j : ℕ) (h : Fin g) :
      macroSplitWord (blockAt K y j) h = alignedBlock r y (j * g + h.val) := by
    simpa [K] using macroSplit_blockAt y j h
  have hcodeRun (j : ℕ) :
      ((code ![blockAt K x j, blockAt K y j]).length : ℝ) ≤
        1 + ∑ h : Fin g,
          blockCost R (alignedBlock r x (j * g + h.val),
            alignedBlock r y (j * g + h.val)) := by
    have H := hlen ![blockAt K x j, blockAt K y j]
    simpa [hsplitx, hsplity, blockCost] using H
  have hlenRun (j : ℕ) :
      ((code (fun l => blockAt K (input2 x y l) j)).length : ℝ) ≤
        1 + ∑ s : Fin K, cost (j * K + s.val) := by
    have hp : (fun l : Fin 2 => blockAt K (input2 x y l) j) =
        ![blockAt K x j, blockAt K y j] := by
      funext l
      fin_cases l <;> rfl
    rw [hp]
    calc
      _ ≤ 1 + ∑ h : Fin g,
          blockCost R (alignedBlock r x (j * g + h.val),
            alignedBlock r y (j * g + h.val)) := hcodeRun j
      _ = 1 + ∑ s : Fin K, cost (j * K + s.val) := by
        rw [← macroLetterCost_group hr x y R j]
  let M := blockTransducer K (by omega : 1 ≤ b) hkK Nat.two_pos code
  have hM : Compressor M :=
    blockTransducer_compressor K (by omega : 1 ≤ b) hkK code hfree hne
  have hacc : M.Accepts (input2 x y) :=
    blockTransducer_accepts K (by omega : 1 ≤ b) hkK Nat.two_pos code hne (input2 x y)
  have hrho : rhoCond x y ≤ M.ratio Nat.two_pos (input2 x y) := by
    unfold rhoCond
    apply iInf_le_of_le M
    apply iInf_le_of_le hM
    exact iInf_le _ hacc
  have hcostlim : Tendsto
      (fun n => ∑ p : (Fin r → Fin b) × (Fin r → Fin b),
        blockPairFrequency (alignedBlock r x) (alignedBlock r y) p (s n) *
          blockCost R p)
      atTop (𝓝 C) := by
    simpa [C] using
      (tendsto_finsetSum (Finset.univ :
        Finset ((Fin r → Fin b) × (Fin r → Fin b)))
        (fun p _ => (hlim p).mul_const (blockCost R p)))
  have hscaled : Tendsto
      (fun n => (1 / (r : ℝ)) *
        (∑ p : (Fin r → Fin b) × (Fin r → Fin b),
          blockPairFrequency (alignedBlock r x) (alignedBlock r y) p (s n) *
            blockCost R p))
      atTop (𝓝 ((1 / (r : ℝ)) * C)) :=
    tendsto_const_nhds.mul hcostlim
  have hboundlim : Tendsto
      (fun n => 1 / (K : ℝ) +
        (1 / (r : ℝ)) *
          (∑ p : (Fin r → Fin b) × (Fin r → Fin b),
            blockPairFrequency (alignedBlock r x) (alignedBlock r y) p (s n) *
              blockCost R p))
      atTop (𝓝 (1 / (K : ℝ) + C / (r : ℝ))) := by
    have e : 1 / (K : ℝ) + C / (r : ℝ) = 1 / (K : ℝ) + (1 / (r : ℝ)) * C := by ring
    rw [e]
    exact tendsto_const_nhds.add hscaled
  obtain ⟨B, hB, hB_one⟩ := exists_between hkcost
  have hgood : ∀ᶠ n : ℕ in atTop,
      1 / (K : ℝ) +
        (1 / (r : ℝ)) *
          (∑ p : (Fin r → Fin b) × (Fin r → Fin b),
            blockPairFrequency (alignedBlock r x) (alignedBlock r y) p (s n) *
              blockCost R p) < B :=
    hboundlim.eventually (gt_mem_nhds hB)
  have hspos : ∀ᶠ n : ℕ in atTop, 0 < s n :=
    hs.tendsto_atTop.eventually (eventually_gt_atTop 0)
  let t (n : ℕ) := s n * r
  let v (n : ℕ) : ℝ≥0∞ :=
    if n = 0 then 0 else
      ((blockOut K code (input2 x y) n).length : ℝ≥0∞) / (n : ℝ≥0∞)
  have hratio_bound : ∀ᶠ n : ℕ in atTop, v (t n) ≤ ENNReal.ofReal B := by
    filter_upwards [hgood, hspos] with n hn hsn
    have htn : 0 < t n := by
      dsimp [t]
      exact Nat.mul_pos hsn hrNat
    have hreal := blockOut_ratio_le_on_run hkK code x y cost hcost hlenRun htn
    have havg := macroCost_average hr x y R hsn
    have hreal' :
        ((blockOut K code (input2 x y) (t n)).length : ℝ) / (t n : ℝ) ≤
          1 / (K : ℝ) +
            (1 / (r : ℝ)) *
              (∑ p : (Fin r → Fin b) × (Fin r → Fin b),
                blockPairFrequency (alignedBlock r x) (alignedBlock r y) p (s n) *
                  blockCost R p) := by
      calc
        _ ≤ 1 / (K : ℝ) +
            (∑ i ∈ Finset.range (t n), cost i) / (t n : ℝ) := hreal
        _ = _ := by
          simpa [t, cost] using havg
    have htnR : 0 < (t n : ℝ) := by exact_mod_cast htn
    have he :
        ENNReal.ofReal
          (((blockOut K code (input2 x y) (t n)).length : ℝ) / t n) =
          ((blockOut K code (input2 x y) (t n)).length : ℝ≥0∞) /
            (t n : ℝ≥0∞) := by
      rw [ENNReal.ofReal_div_of_pos htnR, ENNReal.ofReal_natCast,
        ENNReal.ofReal_natCast]
    change (if t n = 0 then (0 : ℝ≥0∞) else
      ((blockOut K code (input2 x y) (t n)).length : ℝ≥0∞) /
        (t n : ℝ≥0∞)) ≤ ENNReal.ofReal B
    rw [ite_eq_right (Nat.ne_of_gt htn), ← he]
    exact ENNReal.ofReal_le_ofReal (hreal'.trans hn.le)
  have hfreq : ∃ᶠ n : ℕ in atTop, v n ≤ ENNReal.ofReal B := by
    apply frequently_atTop.mpr
    intro N'
    have hlarge : ∀ᶠ n : ℕ in atTop, N' ≤ t n := by
      have hlarge' := hs.tendsto_atTop.eventually (eventually_ge_atTop N')
      filter_upwards [hlarge'] with n hn
      have hmul : s n ≤ s n * r := Nat.le_mul_of_pos_right _ hr
      exact hn.trans hmul
    obtain ⟨n, hn, hn'⟩ := (hlarge.and hratio_bound).exists
    exact ⟨t n, hn, hn'⟩
  have hMratio : M.ratio Nat.two_pos (input2 x y) = liminf v atTop :=
    blockTransducer_ratio K (by omega : 1 ≤ b) hkK Nat.two_pos code (input2 x y)
  calc
    rhoCond x y ≤ M.ratio Nat.two_pos (input2 x y) := hrho
    _ = liminf v atTop := hMratio
    _ ≤ ENNReal.ofReal B := liminf_le_of_frequently_le' hfreq
    _ < 1 := ENNReal.ofReal_lt_one.mpr hB_one

/-- Proposition 4.2, transport step: a defect of the aligned r-block
joint frequencies lets the oracle compress the primary stream. -/
theorem block_frequency_defect {b : ℕ} (hb : 2 ≤ b)
    (x y : ℕ → Fin b) (r : ℕ) (hr : 1 ≤ r)
    (c c' d : Fin r → Fin b) (m : ℕ → ℕ) (hm : StrictMono m)
    (l l' : ℝ) (hll : l ≠ l')
    (h1 : Tendsto (fun n => (((Finset.range (m n)).filter
      (fun i => alignedBlock r x i = c ∧ alignedBlock r y i = d)).card : ℝ) /
        (m n : ℝ)) atTop (𝓝 l))
    (h2 : Tendsto (fun n => (((Finset.range (m n)).filter
      (fun i => alignedBlock r x i = c' ∧ alignedBlock r y i = d)).card : ℝ) /
        (m n : ℝ)) atTop (𝓝 l')) :
    rhoCond x y < 1 := by
  classical
  let X : ℕ → (Fin r → Fin b) := alignedBlock r x
  let Y : ℕ → (Fin r → Fin b) := alignedBlock r y
  have h1' : Tendsto (fun n =>
      blockPairFrequency X Y (c, d) (m n)) atTop (𝓝 l) := by
    simpa only [blockPairFrequency, blockPairCount, Prod.mk.injEq, X, Y] using h1
  have h2' : Tendsto (fun n =>
      blockPairFrequency X Y (c', d) (m n)) atTop (𝓝 l') := by
    simpa only [blockPairFrequency, blockPairCount, Prod.mk.injEq, X, Y] using h2
  obtain ⟨s, π, hs, hπ, hmass, hdefect, hlim⟩ :=
    block_joint_limit_with_defect X Y c c' d m hm l l' hll h1' h2'
  obtain ⟨R, hRpos, hRsum, hRcost⟩ :=
    exists_positive_block_weights hb hr π hπ hmass c c' d hdefect
  exact conditional_block_ratio_lt_one hb hr x y s hs π hlim R hRpos hRsum hRcost

end

end Agafonov.Becher
