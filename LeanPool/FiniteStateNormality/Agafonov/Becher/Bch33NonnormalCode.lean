/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Becher.Transducer
public import LeanPool.FiniteStateNormality.Agafonov.Becher.Bch22Ratios
public import LeanPool.FiniteStateNormality.Agafonov.Becher.Bch33PrefixCodes
public import LeanPool.FiniteStateNormality.Agafonov.Becher.Bch33BlockMachine
public import LeanPool.FiniteStateNormality.Agafonov.Becher.Bch33Nonnormal
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# One-tape compression of nonnormal streams

The proof is the nonnormal-to-compression direction of Becher and Heiber,
“Normal numbers and finite automata,” Theoretical Computer Science 477 (2013),
and Becher, Carton, and Heiber, “Finite-state independence,” Theory of
Computing Systems 62 (2018), Section 3.3.

A nonuniform limiting law on aligned k-blocks has entropy strictly below k
in base b. After positive smoothing, a product law on groups of g such blocks
supplies a prefix code over the original alphabet. The one-tape block
transducer is injective, and its output rate is bounded along the cutoffs
k * m_n.
-/

@[expose] public section



namespace Agafonov.Becher

open Filter Topology
open scoped BigOperators ENNReal

noncomputable section

/-- Split a block of g * k letters into its g consecutive subblocks
of length k. -/
def groupedBlockEquiv (g k b : ℕ) :
    (Fin (g * k) → Fin b) ≃ (Fin g → Fin k → Fin b) where
  toFun w j i := w (finProdFinEquiv (j, i))
  invFun v z := v (finProdFinEquiv.symm z).1 (finProdFinEquiv.symm z).2
  left_inv w := by
    funext z
    exact congrArg w (finProdFinEquiv.apply_symm_apply z)
  right_inv v := by
    funext j i
    simp

/-- Product weights on the subblocks sum to one on the full grouped-block
alphabet. This reindexing is useful independently of the compressor. -/
theorem groupedBlock_product_sum {b g k : ℕ}
    (q : (Fin k → Fin b) → ℝ) (hq : ∑ v, q v = 1) :
    (∑ w : Fin (g * k) → Fin b,
      ∏ j : Fin g, q (groupedBlockEquiv g k b w j)) = 1 := by
  rw [(groupedBlockEquiv g k b).sum_comp
    (fun v => ∏ j : Fin g, q (v j))]
  rw [← Fintype.prod_sum (fun (_ : Fin g) (v : Fin k → Fin b) => q v)]
  simp [hq]

private def nonnormalBlockCost {b k : ℕ}
    (q : (Fin k → Fin b) → ℝ) (v : Fin k → Fin b) : ℝ :=
  -Real.logb b (q v)

/-- A nonuniform probability vector admits strictly positive smoothed
weights whose cross-entropy cost is still strictly below k. -/
private theorem exists_positive_smoothed_block_law {b k : ℕ}
    (hb : 2 ≤ b) (π : (Fin k → Fin b) → ℝ)
    (hπ : ∀ v, 0 ≤ π v) (hmass : ∑ v, π v = 1)
    (hne : ∃ v, π v ≠ 1 / (Fintype.card (Fin k → Fin b) : ℝ)) :
    ∃ q : (Fin k → Fin b) → ℝ,
      (∀ v, 0 < q v) ∧
      (∑ v, q v = 1) ∧
      (∑ v, π v * (-Real.logb b (q v))) < k := by
  classical
  let : Nonempty (Fin k → Fin b) := ⟨fun _ => ⟨0, by omega⟩⟩
  have hcard : (Fintype.card (Fin k → Fin b) : ℝ) = (b : ℝ) ^ k := by
    simp
  have hent := entropy_lt_log_card π hπ hmass hne
  have hcardlog :
      Real.log (Fintype.card (Fin k → Fin b) : ℝ) =
        (k : ℝ) * Real.log (b : ℝ) := by
    rw [hcard, Real.log_pow]
  have hbR : 1 < (b : ℝ) := by
    exact_mod_cast (show 1 < b by omega)
  have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos hbR
  let δ : ℝ :=
    (Real.log (Fintype.card (Fin k → Fin b) : ℝ) -
      ∑ v, Real.negMulLog (π v)) / 2
  have hδ : 0 < δ := by
    dsimp [δ]
    exact div_pos (sub_pos.mpr hent) (by norm_num)
  let η : ℝ := 1 - Real.exp (-δ)
  have hexp : Real.exp (-δ) < 1 := by
    have h := Real.exp_lt_exp.mpr (show -δ < 0 by linarith)
    rw [Real.exp_zero] at h
    exact h
  have hηpos : 0 < η := by
    dsimp [η]
    exact sub_pos.mpr hexp
  have hηlt : η < 1 := by
    dsimp [η]
    linarith [Real.exp_pos (-δ)]
  have hηid : 1 - η = Real.exp (-δ) := by
    dsimp [η]
    ring
  have hlogη : Real.log (1 - η) = -δ := by
    rw [hηid, Real.log_exp]
  have hsm := smoothing_bound π hπ hmass η hηpos hηlt
  let q : (Fin k → Fin b) → ℝ :=
    fun v => (1 - η) * π v + η / (Fintype.card (Fin k → Fin b) : ℝ)
  have hqpos : ∀ v, 0 < q v := by
    intro v
    change 0 < (1 - η) * π v + η / (Fintype.card (Fin k → Fin b) : ℝ)
    exact hsm.1 v
  have hqsum : ∑ v, q v = 1 := by
    change
      (∑ v, ((1 - η) * π v +
        η / (Fintype.card (Fin k → Fin b) : ℝ))) = 1
    exact hsm.2.1
  have hnat :
      (∑ v, π v * (-Real.log (q v))) <
        Real.log (Fintype.card (Fin k → Fin b) : ℝ) := by
    have hle :
        (∑ v, π v * (-Real.log (q v))) ≤
          (∑ v, Real.negMulLog (π v)) - Real.log (1 - η) := by
      simpa [q] using hsm.2.2
    rw [hlogη] at hle
    have hstrict :
        (∑ v, Real.negMulLog (π v)) + δ <
          Real.log (Fintype.card (Fin k → Fin b) : ℝ) := by
      dsimp [δ]
      linarith
    linarith
  have hcost_eq :
      (∑ v, π v * (-Real.logb b (q v))) =
        (∑ v, π v * (-Real.log (q v))) / Real.log (b : ℝ) := by
    simp only [Real.logb, div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro v _
    ring
  have hcost :
      (∑ v, π v * (-Real.logb b (q v))) < k := by
    rw [hcost_eq]
    apply (div_lt_iff₀ hlogb).2
    exact lt_of_lt_of_eq hnat hcardlog
  exact ⟨q, hqpos, hqsum, hcost⟩

/-- Nonnegative letter-block costs follow from positive normalized weights. -/
private theorem nonnormalBlockCost_nonneg {b k : ℕ}
    (hb : 2 ≤ b) (q : (Fin k → Fin b) → ℝ)
    (hqpos : ∀ v, 0 < q v) (hqsum : ∑ v, q v = 1)
    (v : Fin k → Fin b) :
    0 ≤ nonnormalBlockCost q v := by
  have hbR : 1 < (b : ℝ) := by
    exact_mod_cast (show 1 < b by omega)
  have hle : q v ≤ 1 := by
    rw [← hqsum]
    exact Finset.single_le_sum
      (fun w _ => (hqpos w).le) (Finset.mem_univ v)
  change 0 ≤ -Real.logb b (q v)
  exact neg_nonneg.mpr (Real.logb_nonpos hbR (hqpos v).le hle)

/-- A positive product law on grouped blocks has a prefix-free code over
the original alphabet. -/
private theorem exists_grouped_block_code {b g k : ℕ}
    (hb : 2 ≤ b) (hg : 0 < g) (hk : 0 < k)
    (q : (Fin k → Fin b) → ℝ)
    (hqpos : ∀ v, 0 < q v) (hqsum : ∑ v, q v = 1) :
    ∃ code : (Fin 1 → Fin (g * k) → Fin b) → List (Fin b),
      PrefixFree code ∧
      (∀ w, code w ≠ []) ∧
      (∀ w, ((code w).length : ℝ) ≤
        1 + ∑ j : Fin g,
          nonnormalBlockCost q
            (groupedBlockEquiv g k b (w 0) j)) := by
  classical
  have hkG : 1 ≤ g * k :=
    Nat.succ_le_iff.mpr (Nat.mul_pos hg hk)
  have hcard : 2 ≤ Fintype.card (Fin (g * k) → Fin b) := by
    have hinj : Function.Injective
        (fun a : Fin b => fun _ : Fin (g * k) => a) := by
      intro a a' h
      exact congrFun h ⟨0, hkG⟩
    have hc := Fintype.card_le_of_injective _ hinj
    exact hb.trans (by simpa only [Fintype.card_fin] using hc)
  let W : (Fin (g * k) → Fin b) → ℝ :=
    fun w => ∏ j : Fin g, q (groupedBlockEquiv g k b w j)
  have hWpos (w : Fin (g * k) → Fin b) : 0 < W w := by
    dsimp [W]
    exact Finset.prod_pos (fun j _ => hqpos _)
  have hWsum : ∑ w : Fin (g * k) → Fin b, W w = 1 := by
    change
      (∑ w : Fin (g * k) → Fin b,
        ∏ j : Fin g, q (groupedBlockEquiv g k b w j)) = 1
    exact groupedBlock_product_sum q hqsum
  obtain ⟨C, hCfree, hCne, hClen⟩ :=
    exists_prefix_code_of_weights b hb hcard W hWpos hWsum.le
  let code : (Fin 1 → Fin (g * k) → Fin b) → List (Fin b) :=
    fun w => C (w 0)
  have hfree : PrefixFree code := by
    intro w w' hww hpre
    change (C (w 0)).IsPrefix (C (w' 0)) at hpre
    have hidx : w 0 ≠ w' 0 := by
      intro he
      apply hww
      funext i
      fin_cases i
      exact he
    exact hCfree _ _ hidx hpre
  have hne : ∀ w, code w ≠ [] := by
    intro w
    change C (w 0) ≠ []
    exact hCne _
  have hlen (w : Fin 1 → Fin (g * k) → Fin b) :
      ((code w).length : ℝ) ≤
        1 + ∑ j : Fin g,
          nonnormalBlockCost q (groupedBlockEquiv g k b (w 0) j) := by
    have h := (hClen (w 0)).le
    change ((C (w 0)).length : ℝ) ≤
      1 - Real.logb b
        (∏ j : Fin g, q (groupedBlockEquiv g k b (w 0) j)) at h
    rw [Real.logb_prod _ _
      (fun j _ => (hqpos (groupedBlockEquiv g k b (w 0) j)).ne')] at h
    simpa only [Finset.sum_neg_distrib, sub_eq_add_neg,
      nonnormalBlockCost] using h
  exact ⟨code, hfree, hne, hlen⟩

private theorem groupedBlock_blockAt {b g k : ℕ}
    (x : ℕ → Fin b) (n : ℕ) (j : Fin g) :
    groupedBlockEquiv g k b (blockAt (g * k) x n) j =
      blockAt k x (n * g + j.val) := by
  funext i
  change x (n * (g * k) + (finProdFinEquiv (j, i)).val) =
    x ((n * g + j.val) * k + i.val)
  congr 1
  simp [finProdFinEquiv]
  ring

private theorem blockIndicator_aligned {b k : ℕ}
    (x : ℕ → Fin b) (v : Fin k → Fin b) (i : ℕ) :
    blockIndicator x (List.ofFn v) (i * k) =
      if blockAt k x i = v then 1 else 0 := by
  simp only [blockIndicator, prefixList, List.length_ofFn, beq_iff_eq, List.ofFn_inj]
  exact if_congr Iff.rfl rfl rfl

private theorem sum_aligned_block_cost {b k : ℕ}
    (x : ℕ → Fin b) (cost : (Fin k → Fin b) → ℝ) (m : ℕ) :
    (∑ v : Fin k → Fin b,
      (stepBlockCount x (List.ofFn v) k 0 m : ℝ) * cost v) =
      ∑ i ∈ Finset.range m, cost (blockAt k x i) := by
  classical
  simp only [stepBlockCount, Nat.cast_sum, Finset.sum_mul, Nat.zero_add]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  simp_rw [blockIndicator_aligned]
  simp

private theorem flatMap_range_length {β : Type*}
    (f : ℕ → List β) (n : ℕ) :
    ((List.range n).flatMap f).length =
      ∑ j ∈ Finset.range n, (f j).length := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
        List.length_append, Finset.sum_range_succ, ih]

private theorem sum_group_cost (F : ℕ → ℝ) (q g : ℕ) :
    (∑ j ∈ Finset.range q, ∑ s : Fin g, F (j * g + s.val)) =
      ∑ i ∈ Finset.range (q * g), F i := by
  induction q with
  | zero => simp
  | succ q ih =>
      rw [Finset.sum_range_succ, ih, Nat.succ_mul, Finset.sum_range_add]
      exact congrArg (fun S : ℝ => (∑ i ∈ Finset.range (q * g), F i) + S)
        (Finset.sum_range (n := g) (fun i => F (q * g + i))).symm

/-- The output length through k*m input letters is bounded by one
overhead per complete group and the cost of the first m aligned
k-blocks. The fewer than g unused terminal subblocks are harmless
because all costs are nonnegative. -/
private theorem blockOut_cost_le_single {b g k : ℕ}
    (_hg : 0 < g) (hk : 0 < k)
    (code : (Fin 1 → Fin (g * k) → Fin b) → List (Fin b))
    (cost : (Fin k → Fin b) → ℝ) (hcost : ∀ v, 0 ≤ cost v)
    (hlen : ∀ w, ((code w).length : ℝ) ≤
      1 + ∑ j : Fin g, cost (groupedBlockEquiv g k b (w 0) j))
    (x : ℕ → Fin b) (m : ℕ) :
    ((blockOut (g * k) code (input1 x) (k * m)).length : ℝ) ≤
      ((m / g : ℕ) : ℝ) +
        ∑ i ∈ Finset.range m, cost (blockAt k x i) := by
  have hdiv : k * m / (g * k) = m / g := by
    rw [Nat.mul_comm g k]
    exact Nat.mul_div_mul_left m g hk
  unfold blockOut
  rw [flatMap_range_length, hdiv, Nat.cast_sum]
  simp only [input1]
  calc
    _ ≤ ∑ j ∈ Finset.range (m / g),
        (1 + ∑ s : Fin g,
          cost (groupedBlockEquiv g k b (blockAt (g * k) x j) s)) := by
      apply Finset.sum_le_sum
      intro j hj
      exact hlen (fun _ => blockAt (g * k) x j)
    _ = ((m / g : ℕ) : ℝ) +
        ∑ i ∈ Finset.range ((m / g) * g), cost (blockAt k x i) := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      congr 1
      simpa only [groupedBlock_blockAt] using
        (sum_group_cost (fun i => cost (blockAt k x i)) (m / g) g)
    _ ≤ ((m / g : ℕ) : ℝ) +
        ∑ i ∈ Finset.range m, cost (blockAt k x i) := by
      apply add_le_add le_rfl
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.div_mul_le_self m g))
        (fun i _ _ => hcost (blockAt k x i))

/-- The one-tape block output ratio is bounded by the reciprocal group
overhead and the empirical mean of the smoothed k-block costs. -/
private theorem blockOut_ratio_le_single {b g k : ℕ}
    (hg : 0 < g) (hk : 0 < k)
    (code : (Fin 1 → Fin (g * k) → Fin b) → List (Fin b))
    (cost : (Fin k → Fin b) → ℝ) (hcost : ∀ v, 0 ≤ cost v)
    (hlen : ∀ w, ((code w).length : ℝ) ≤
      1 + ∑ j : Fin g, cost (groupedBlockEquiv g k b (w 0) j))
    (x : ℕ → Fin b) {m : ℕ} (hm : 0 < m) :
    ((blockOut (g * k) code (input1 x) (k * m)).length : ℝ) /
        (k * m : ℝ) ≤
      1 / (g * k : ℝ) +
        (1 / (k : ℝ)) *
          (∑ v : Fin k → Fin b,
            ((stepBlockCount x (List.ofFn v) k 0 m : ℝ) / m) * cost v) := by
  have hgR : 0 < (g : ℝ) := by exact_mod_cast hg
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hgRne : (g : ℝ) ≠ 0 := ne_of_gt hgR
  have hkRne : (k : ℝ) ≠ 0 := ne_of_gt hkR
  have hfloor : ((m / g : ℕ) : ℝ) ≤ (m : ℝ) / g := by
    apply (le_div_iff₀ hgR).mpr
    exact_mod_cast Nat.div_mul_le_self m g
  have hfirst :
      ((m / g : ℕ) : ℝ) / (k * m : ℝ) ≤ 1 / (g * k : ℝ) := by
    calc
      _ ≤ ((m : ℝ) / g) / (k * m : ℝ) :=
        div_le_div_of_nonneg_right hfloor (by positivity)
      _ = _ := by
        field_simp [hmR, hgRne, hkRne]
  have hfreqsum :
      (∑ v : Fin k → Fin b,
        ((stepBlockCount x (List.ofFn v) k 0 m : ℝ) / m) * cost v) =
        (∑ v : Fin k → Fin b,
          (stepBlockCount x (List.ofFn v) k 0 m : ℝ) * cost v) / m := by
    simp_rw [div_eq_mul_inv]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro v _
    ring
  have hcostpart :
      (∑ i ∈ Finset.range m, cost (blockAt k x i)) / (k * m : ℝ) =
        (1 / (k : ℝ)) *
          (∑ v : Fin k → Fin b,
            ((stepBlockCount x (List.ofFn v) k 0 m : ℝ) / m) * cost v) := by
    rw [← sum_aligned_block_cost]
    rw [hfreqsum]
    field_simp [hmR, hkRne]
  have hlen := blockOut_cost_le_single hg hk code cost hcost hlen x m
  calc
    _ ≤ (((m / g : ℕ) : ℝ) +
        ∑ i ∈ Finset.range m, cost (blockAt k x i)) / (k * m : ℝ) :=
      div_le_div_of_nonneg_right hlen (by positivity)
    _ = ((m / g : ℕ) : ℝ) / (k * m : ℝ) +
        (∑ i ∈ Finset.range m, cost (blockAt k x i)) / (k * m : ℝ) := by
      rw [add_div]
    _ ≤ 1 / (g * k : ℝ) +
        (∑ i ∈ Finset.range m, cost (blockAt k x i)) / (k * m : ℝ) :=
      add_le_add hfirst le_rfl
    _ = _ := by rw [hcostpart]

/-- A nonnormal stream is compressible by a one-to-one finite-state transducer. -/
theorem rho_lt_one_of_not_normal {b : ℕ} (hb : 2 ≤ b) (x : ℕ → Fin b)
    (hx : ¬ IsNormal x) : rho x < 1 := by
  classical
  obtain ⟨k, hk, u, ε, hε, m, _hmstrict, hmTop, hmpos,
    π, hπ, hmass, hlim, hdev⟩ :=
    exists_nonuniform_aligned_limit_of_not_normal hb x hx
  have hcard : (Fintype.card (Fin k → Fin b) : ℝ) = (b : ℝ) ^ k := by
    simp
  have hne :
      ∃ v : Fin k → Fin b,
        π v ≠ 1 / (Fintype.card (Fin k → Fin b) : ℝ) := by
    refine ⟨u, ?_⟩
    intro hu
    have heq : π u = ((b : ℝ) ^ k)⁻¹ := by
      simpa [hcard, one_div] using hu
    have hzero : ε ≤ 0 := by simpa [heq] using hdev
    exact (not_le_of_gt hε) hzero
  obtain ⟨q, hqpos, hqsum, hqcost⟩ :=
    exists_positive_smoothed_block_law hb π hπ hmass hne
  let C : ℝ := ∑ v : Fin k → Fin b, π v * nonnormalBlockCost q v
  have hC : C < k := by
    simpa [C, nonnormalBlockCost] using hqcost
  have hgap : 0 < (k : ℝ) - C := sub_pos.mpr hC
  obtain ⟨g, hglarge⟩ := exists_nat_gt (1 / ((k : ℝ) - C))
  have hgR : 0 < (g : ℝ) := (div_pos zero_lt_one hgap).trans hglarge
  have hg : 0 < g := Nat.cast_pos.mp hgR
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hprod : 1 < (g : ℝ) * ((k : ℝ) - C) :=
    (div_lt_iff₀ hgap).mp hglarge
  have hsmall :
      1 / (g * k : ℝ) < ((k : ℝ) - C) / k := by
    apply (div_lt_iff₀ (mul_pos hgR hkR)).2
    calc
      1 < (g : ℝ) * ((k : ℝ) - C) := hprod
      _ = ((k : ℝ) - C) / k * (g * k : ℝ) := by
        field_simp
  have hratioLimit :
      1 / (g * k : ℝ) + C / k < 1 := by
    calc
      _ < ((k : ℝ) - C) / k + C / k :=
        add_lt_add_of_lt_of_le hsmall le_rfl
      _ = 1 := by
        field_simp
        ring
  obtain ⟨code, hfree, hneCode, hlen⟩ :=
    exists_grouped_block_code hb hg hk q hqpos hqsum
  have hcost (v : Fin k → Fin b) : 0 ≤ nonnormalBlockCost q v :=
    nonnormalBlockCost_nonneg hb q hqpos hqsum v
  have hcostAvg : Tendsto
      (fun n : ℕ =>
        ∑ v : Fin k → Fin b,
          ((stepBlockCount x (List.ofFn v) k 0 (m n) : ℝ) / m n) *
            nonnormalBlockCost q v)
      atTop (𝓝 C) := by
    simpa [C] using
      (tendsto_finsetSum (Finset.univ : Finset (Fin k → Fin b))
        (fun v _ => (hlim v).mul_const (nonnormalBlockCost q v)))
  have hscaled : Tendsto
      (fun n : ℕ => (1 / (k : ℝ)) *
        (∑ v : Fin k → Fin b,
          ((stepBlockCount x (List.ofFn v) k 0 (m n) : ℝ) / m n) *
            nonnormalBlockCost q v))
      atTop (𝓝 ((1 / (k : ℝ)) * C)) :=
    tendsto_const_nhds.mul hcostAvg
  have hboundlim : Tendsto
      (fun n : ℕ => 1 / (g * k : ℝ) +
        (1 / (k : ℝ)) *
          (∑ v : Fin k → Fin b,
            ((stepBlockCount x (List.ofFn v) k 0 (m n) : ℝ) / m n) *
              nonnormalBlockCost q v))
      atTop (𝓝 (1 / (g * k : ℝ) + (1 / (k : ℝ)) * C)) :=
    tendsto_const_nhds.add hscaled
  have hlimit : 1 / (g * k : ℝ) + (1 / (k : ℝ)) * C < 1 := by
    simpa [div_eq_mul_inv, mul_comm] using hratioLimit
  obtain ⟨B, hB, hBone⟩ := exists_between hlimit
  have hgood : ∀ᶠ n : ℕ in atTop,
      1 / (g * k : ℝ) +
        (1 / (k : ℝ)) *
          (∑ v : Fin k → Fin b,
            ((stepBlockCount x (List.ofFn v) k 0 (m n) : ℝ) / m n) *
              nonnormalBlockCost q v) < B :=
    hboundlim.eventually (gt_mem_nhds hB)
  have hb' : 1 ≤ b := by omega
  have hkG : 1 ≤ g * k :=
    Nat.succ_le_iff.mpr (Nat.mul_pos hg hk)
  let M := blockTransducer (g * k) hb' hkG Nat.one_pos code
  have hM : OneToOne M := by
    change OneToOne (blockTransducer (g * k) hb' hkG Nat.one_pos code)
    exact blockTransducer_oneToOne (g * k) hb' hkG code hfree hneCode
  have hacc : M.Accepts (input1 x) := by
    change (blockTransducer (g * k) hb' hkG Nat.one_pos code).Accepts (input1 x)
    exact blockTransducer_accepts (g * k) hb' hkG Nat.one_pos code hneCode (input1 x)
  have htime : Tendsto (fun n : ℕ => k * m n) atTop atTop :=
    tendsto_atTop_mono
      (fun n => Nat.le_mul_of_pos_left (m n) hk) hmTop
  let v (t : ℕ) : ℝ≥0∞ :=
    if t = 0 then 0 else
      ((blockOut (g * k) code (input1 x) t).length : ℝ≥0∞) /
        (t : ℝ≥0∞)
  have hratioBound : ∀ᶠ n : ℕ in atTop,
      v (k * m n) ≤ ENNReal.ofReal B := by
    filter_upwards [hgood] with n hn
    have hmn : 0 < m n :=
      lt_of_lt_of_le (by decide : 0 < 1) (hmpos n)
    have htn : 0 < k * m n := Nat.mul_pos hk hmn
    have hreal :
        ((blockOut (g * k) code (input1 x) (k * m n)).length : ℝ) /
          (k * m n : ℝ) ≤ B := by
      have h := blockOut_ratio_le_single hg hk code
        (nonnormalBlockCost q) hcost hlen x hmn
      exact le_of_lt (lt_of_le_of_lt h (by simpa using hn))
    have hcast : (k * m n : ℝ) = ((k * m n : ℕ) : ℝ) := by push_cast; ring
    have he :
        ENNReal.ofReal
            (((blockOut (g * k) code (input1 x) (k * m n)).length : ℝ) /
              (k * m n : ℝ)) =
          ((blockOut (g * k) code (input1 x) (k * m n)).length : ℝ≥0∞) /
            ((k * m n : ℕ) : ℝ≥0∞) := by
      rw [hcast, ENNReal.ofReal_div_of_pos (by exact_mod_cast htn),
        ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    have hv : v (k * m n) =
        ENNReal.ofReal
            (((blockOut (g * k) code (input1 x) (k * m n)).length : ℝ) /
              (k * m n : ℝ)) := by
      simp only [v]
      rw [ite_eq_right (Nat.ne_of_gt htn)]
      exact he.symm
    rw [hv]
    exact ENNReal.ofReal_le_ofReal hreal
  have hfreq : ∃ᶠ t : ℕ in atTop, v t ≤ ENNReal.ofReal B := by
    apply frequently_atTop.mpr
    intro N
    have hlarge : ∀ᶠ n : ℕ in atTop, N ≤ k * m n :=
      htime.eventually (eventually_ge_atTop N)
    obtain ⟨n, hn, hn'⟩ := (hlarge.and hratioBound).exists
    exact ⟨k * m n, hn, hn'⟩
  have hMratio :
      M.ratio Nat.one_pos (input1 x) = liminf v atTop := by
    simpa [M, v] using
      (blockTransducer_ratio (g * k) hb' hkG Nat.one_pos code (input1 x))
  calc
    rho x ≤ M.ratio Nat.one_pos (input1 x) :=
      rho_le_ratio M hM x hacc
    _ = liminf v atTop := hMratio
    _ ≤ ENNReal.ofReal B := liminf_le_of_frequently_le' hfreq
    _ < 1 := ENNReal.ofReal_lt_one.mpr hBone

end

end Agafonov.Becher
