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
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Conditional coding from a joint-frequency defect

Becher, Carton and Heiber, *Finite-state independence*, Theory of
Computing Systems 62 (2018), Proposition 3.3.

A defective column of a limiting joint law has strictly deficient
conditional entropy. Positive smoothing gives finite letter costs.
For each oracle block, a product of the positive conditional weights
supplies a prefix code on primary blocks. The output of the synchronous
compressor is bounded by the accumulated letter costs and one letter
of overhead per completed block.
-/

@[expose] public section



namespace Agafonov.Becher

open Filter Topology
open scoped BigOperators ENNReal

noncomputable section

/-! ### Joint frequencies and a limiting law -/

private def jointCount {b : ℕ} (x y : ℕ → Fin b)
    (p : Fin b × Fin b) (n : ℕ) : ℕ :=
  ((Finset.range n).filter (fun i => (x i, y i) = p)).card

private def jointFrequency {b : ℕ} (x y : ℕ → Fin b)
    (p : Fin b × Fin b) (n : ℕ) : ℝ :=
  (jointCount x y p n : ℝ) / n

private theorem jointCount_le {b : ℕ} (x y : ℕ → Fin b)
    (p : Fin b × Fin b) (n : ℕ) :
    jointCount x y p n ≤ n := by
  calc
    jointCount x y p n ≤ (Finset.range n).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    _ = n := Finset.card_range n

private theorem jointFrequency_mem_Icc {b : ℕ} (x y : ℕ → Fin b)
    (p : Fin b × Fin b) (n : ℕ) :
    jointFrequency x y p n ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · by_cases hn : n = 0
    · subst n
      simp [jointFrequency]
    · have hnR : 0 < (n : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hn
      change (jointCount x y p n : ℝ) / n ≤ 1
      apply (div_le_iff₀ hnR).mpr
      rw [one_mul]
      exact_mod_cast jointCount_le x y p n

/-- At each cutoff, the pair counts partition the sampled positions. -/
private theorem jointCount_sum {b : ℕ} (x y : ℕ → Fin b) (n : ℕ) :
    (∑ p : Fin b × Fin b, jointCount x y p n) = n := by
  simp only [jointCount, Finset.card_filter]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _i ∈ Finset.range n, (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro i _
      simp
    _ = n := by simp

private theorem jointFrequency_sum {b : ℕ} (x y : ℕ → Fin b)
    {n : ℕ} (hn : 0 < n) :
    (∑ p : Fin b × Fin b, jointFrequency x y p n) = 1 := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  simp only [jointFrequency, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Nat.cast_sum, jointCount_sum, mul_inv_cancel₀ hnR]

/-- A further cofinal subsequence has a joint probability law as limit.
The two prescribed cell limits survive this extraction. -/
private theorem joint_limit_with_defect {b : ℕ}
    (x y : ℕ → Fin b) (c c' d : Fin b) (m : ℕ → ℕ)
    (hm : StrictMono m) (l l' : ℝ) (hne : l ≠ l')
    (hl : Tendsto (fun n => jointFrequency x y (c, d) (m n)) atTop (𝓝 l))
    (hl' : Tendsto (fun n => jointFrequency x y (c', d) (m n)) atTop (𝓝 l')) :
    ∃ (s : ℕ → ℕ) (π : Fin b × Fin b → ℝ),
      StrictMono s ∧ (∀ p, 0 ≤ π p) ∧ (∑ p, π p) = 1 ∧
      π (c, d) ≠ π (c', d) ∧
      ∀ p, Tendsto (fun n => jointFrequency x y p (s n)) atTop (𝓝 (π p)) := by
  classical
  let f : ℕ → (Fin b × Fin b → ℝ) :=
    fun n p => jointFrequency x y p (m n)
  have hcompact :
      IsCompact {v : Fin b × Fin b → ℝ | ∀ p, v p ∈ Set.Icc (0 : ℝ) 1} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  have hf (n : ℕ) :
      f n ∈ {v : Fin b × Fin b → ℝ | ∀ p, v p ∈ Set.Icc (0 : ℝ) 1} := by
    intro p
    exact jointFrequency_mem_Icc x y p (m n)
  obtain ⟨π, hπ, φ, hφ, hlim⟩ := hcompact.tendsto_subseq hf
  let s : ℕ → ℕ := m ∘ φ
  have hs : StrictMono s := hm.comp hφ
  have hcell (p : Fin b × Fin b) :
      Tendsto (fun n => jointFrequency x y p (s n)) atTop (𝓝 (π p)) :=
    (tendsto_pi_nhds.mp hlim) p
  have hc : π (c, d) = l :=
    tendsto_nhds_unique (hcell (c, d)) (hl.comp hφ.tendsto_atTop)
  have hc' : π (c', d) = l' :=
    tendsto_nhds_unique (hcell (c', d)) (hl'.comp hφ.tendsto_atTop)
  have hnonneg (p : Fin b × Fin b) : 0 ≤ π p := (hπ p).1
  have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin b × Fin b))
    (fun p _ => hcell p)
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < s n :=
    hs.tendsto_atTop.eventually (eventually_gt_atTop 0)
  have hone : Tendsto (fun n => ∑ p : Fin b × Fin b, jointFrequency x y p (s n))
      atTop (𝓝 (1 : ℝ)) := by
    apply (tendsto_const_nhds (x := (1 : ℝ))).congr'
    filter_upwards [hpos] with n hn
    exact (jointFrequency_sum x y hn).symm
  have hmass : (∑ p, π p) = 1 := tendsto_nhds_unique hsum hone
  refine ⟨s, π, hs, hnonneg, hmass, ?_, hcell⟩
  rw [hc, hc']
  exact hne

/-! ### Positive conditional weights with strictly deficient cost -/

/-- A nonuniform column of a joint law gives positive normalized
conditional weights with expected base-b coding cost strictly below one.
Zero-mass columns are assigned the uniform conditional law before smoothing. -/
theorem exists_positive_conditional_weights {b : ℕ} (hb : 2 ≤ b)
    (π : Fin b × Fin b → ℝ) (hπ : ∀ p, 0 ≤ π p) (hmass : ∑ p, π p = 1)
    (c c' d : Fin b) (hdefect : π (c, d) ≠ π (c', d)) :
    ∃ R : Fin b → Fin b → ℝ,
      (∀ e a, 0 < R e a) ∧ (∀ e, ∑ a, R e a = 1) ∧
      (∑ p : Fin b × Fin b, (π p * (-Real.logb b (R p.2 p.1)))) < 1 := by
  classical
  let : Nonempty (Fin b) := ⟨d⟩
  have hbR : 1 < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
  have hb0 : 0 < (b : ℝ) := zero_lt_one.trans hbR
  let w (e : Fin b) : ℝ := ∑ a, π (a, e)
  let q (e a : Fin b) : ℝ :=
    if w e = 0 then 1 / (b : ℝ) else π (a, e) / w e
  have hw (e : Fin b) : 0 ≤ w e :=
    Finset.sum_nonneg (fun a _ => hπ (a, e))
  have hw_sum : (∑ e, w e) = 1 := by
    change (∑ e : Fin b, ∑ a : Fin b, π (a, e)) = 1
    rw [← Fintype.sum_prod_type_right]
    exact hmass
  have hq_nonneg (e a : Fin b) : 0 ≤ q e a := by
    change 0 ≤ if w e = 0 then 1 / (b : ℝ) else π (a, e) / w e
    split
    · exact div_nonneg zero_le_one hb0.le
    · exact div_nonneg (hπ (a, e)) (hw e)
  have hq_sum (e : Fin b) : (∑ a, q e a) = 1 := by
    by_cases hz : w e = 0
    · simp [q, hz, hb0.ne']
    · change (∑ a : Fin b, if w e = 0 then 1 / (b : ℝ)
        else π (a, e) / w e) = 1
      simp only [ite_eq_right hz, div_eq_mul_inv]
      rw [← Finset.sum_mul]
      change w e * (w e)⁻¹ = 1
      exact mul_inv_cancel₀ hz
  have hfactor (e a : Fin b) : π (a, e) = w e * q e a := by
    by_cases hz : w e = 0
    · have hle : π (a, e) ≤ w e :=
        Finset.single_le_sum (fun j _ => hπ (j, e)) (Finset.mem_univ a)
      rw [hz] at hle
      rw [hz, zero_mul]
      exact le_antisymm hle (hπ (a, e))
    · change π (a, e) = w e * (if w e = 0 then 1 / (b : ℝ)
        else π (a, e) / w e)
      rw [ite_eq_right hz, mul_comm, div_mul_cancel₀ _ hz]
  have hwd : 0 < w d := by
    apply lt_of_le_of_ne (hw d)
    intro hz
    apply hdefect
    rw [hfactor d c, hfactor d c', ← hz, zero_mul, zero_mul]
  have hq_defect : q d c ≠ q d c' := by
    intro he
    apply hdefect
    rw [hfactor d c, hfactor d c', he]
  have hq_not_uniform : ∃ a : Fin b, q d a ≠ 1 / (Fintype.card (Fin b) : ℝ) := by
    by_cases he : q d c = 1 / (Fintype.card (Fin b) : ℝ)
    · refine ⟨c', fun he' => ?_⟩
      exact hq_defect (he.trans he'.symm)
    · exact ⟨c, he⟩
  let E (e : Fin b) : ℝ := ∑ a, Real.negMulLog (q e a)
  have hE (e : Fin b) : E e ≤ Real.log (b : ℝ) := by
    change (∑ a, Real.negMulLog (q e a)) ≤ Real.log (b : ℝ)
    simpa only [Fintype.card_fin] using
      entropy_le_log_card (q e) (hq_nonneg e) (hq_sum e)
  have hEd : E d < Real.log (b : ℝ) := by
    change (∑ a, Real.negMulLog (q d a)) < Real.log (b : ℝ)
    simpa only [Fintype.card_fin] using
      entropy_lt_log_card (q d) (hq_nonneg d) (hq_sum d) hq_not_uniform
  let H : ℝ := ∑ e, (w e * E e)
  have hH : H < Real.log (b : ℝ) := by
    change (∑ e, (w e * E e)) < Real.log (b : ℝ)
    calc
      _ < ∑ e, (w e * Real.log (b : ℝ)) :=
        Finset.sum_lt_sum
          (fun e _ => mul_le_mul_of_nonneg_left (hE e) (hw e))
          ⟨d, Finset.mem_univ d, mul_lt_mul_of_pos_left hEd hwd⟩
      _ = Real.log (b : ℝ) := by rw [← Finset.sum_mul, hw_sum, one_mul]
  let η : ℝ := 1 - Real.exp ((H - Real.log (b : ℝ)) / 2)
  have hexp_lt : Real.exp ((H - Real.log (b : ℝ)) / 2) < 1 := by
    have he := Real.exp_lt_exp.mpr (show (H - Real.log (b : ℝ)) / 2 < 0 by linarith)
    rw [Real.exp_zero] at he
    exact he
  have hη_pos : 0 < η := sub_pos.mpr hexp_lt
  have hη_lt : η < 1 := by
    change 1 - Real.exp ((H - Real.log (b : ℝ)) / 2) < 1
    linarith [Real.exp_pos ((H - Real.log (b : ℝ)) / 2)]
  have hlog : Real.log (1 - η) = (H - Real.log (b : ℝ)) / 2 := by
    have he : 1 - η = Real.exp ((H - Real.log (b : ℝ)) / 2) := by
      change 1 - (1 - Real.exp ((H - Real.log (b : ℝ)) / 2)) =
        Real.exp ((H - Real.log (b : ℝ)) / 2)
      ring
    rw [he, Real.log_exp]
  let R (e a : Fin b) : ℝ := (1 - η) * q e a + η / (b : ℝ)
  have hR (e : Fin b) :
      (∀ a, 0 < R e a) ∧ (∑ a, R e a) = 1 ∧
      (∑ a, (q e a * (-Real.log (R e a)))) ≤ E e - Real.log (1 - η) := by
    change (∀ a, 0 < (1 - η) * q e a + η / (b : ℝ)) ∧
      (∑ a, ((1 - η) * q e a + η / (b : ℝ))) = 1 ∧
      (∑ a, (q e a * (-Real.log ((1 - η) * q e a + η / (b : ℝ))))) ≤
        (∑ a, Real.negMulLog (q e a)) - Real.log (1 - η)
    simpa only [Fintype.card_fin] using
      smoothing_bound (q e) (hq_nonneg e) (hq_sum e) η hη_pos hη_lt
  have hrow (e : Fin b) :
      (∑ a, (π (a, e) * (-Real.log (R e a)))) ≤
        w e * (E e - Real.log (1 - η)) := by
    calc
      _ = w e * (∑ a, (q e a * (-Real.log (R e a)))) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        rw [hfactor e a, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hR e).2.2 (hw e)
  have hnat_cost :
      (∑ p : Fin b × Fin b, (π p * (-Real.log (R p.2 p.1)))) <
        Real.log (b : ℝ) := by
    rw [Fintype.sum_prod_type_right]
    calc
      _ ≤ ∑ e, (w e * (E e - Real.log (1 - η))) :=
        Finset.sum_le_sum (fun e _ => hrow e)
      _ = H - Real.log (1 - η) := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul, H]
      _ < Real.log (b : ℝ) := by rw [hlog]; linarith
  refine ⟨R, fun e a => (hR e).1 a, fun e => (hR e).2.1, ?_⟩
  have heq :
      (∑ p : Fin b × Fin b, (π p * (-Real.logb b (R p.2 p.1)))) =
        (∑ p : Fin b × Fin b, (π p * (-Real.log (R p.2 p.1)))) /
          Real.log (b : ℝ) := by
    simp only [Real.logb, div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [heq]
  apply (div_lt_iff₀ (Real.log_pos hbR)).mpr
  simpa only [one_mul] using hnat_cost

/-! ### A prefix code for each oracle block -/

/-- The product conditional weights define a probability law on primary
blocks for each oracle block, with positive Shannon code lengths. -/
theorem exists_conditional_block_code {b : ℕ} (hb : 2 ≤ b)
    (k : ℕ) (hk : 1 ≤ k) (R : Fin b → Fin b → ℝ)
    (hpos : ∀ e a, 0 < R e a) (hsum : ∀ e, ∑ a, R e a = 1) :
    ∃ code : (Fin 2 → Fin k → Fin b) → List (Fin b),
      (∀ v : Fin k → Fin b, PrefixFree (fun u : Fin k → Fin b => code ![u, v])) ∧
      (∀ u, code u ≠ []) ∧
      ∀ u, ((code u).length : ℝ) ≤
        1 + ∑ j : Fin k, (-Real.logb b (R (u 1 j) (u 0 j))) := by
  classical
  let W (v u : Fin k → Fin b) : ℝ := ∏ j, R (v j) (u j)
  have hw_pos (v u : Fin k → Fin b) : 0 < W v u := by
    change 0 < ∏ j, R (v j) (u j)
    exact Finset.prod_pos (fun j _ => hpos (v j) (u j))
  have hw_sum (v : Fin k → Fin b) : (∑ u, W v u) = 1 := by
    have h := Finset.prod_univ_sum
      (fun _ : Fin k => (Finset.univ : Finset (Fin b)))
      (fun j a => R (v j) a)
    change (∑ u : Fin k → Fin b, ∏ j, R (v j) (u j)) = 1
    simpa [hsum] using h.symm
  have hcard : 2 ≤ Fintype.card (Fin k → Fin b) := by
    have hinj : Function.Injective (fun a : Fin b => fun _ : Fin k => a) := by
      intro a a' he
      exact congrFun he (⟨0, hk⟩ : Fin k)
    have hc := Fintype.card_le_of_injective _ hinj
    exact hb.trans (by simpa only [Fintype.card_fin] using hc)
  have hex (v : Fin k → Fin b) :=
    exists_prefix_code_of_weights b hb hcard (W v) (hw_pos v) (hw_sum v).le
  choose C hCfree hCne hClen using hex
  refine ⟨fun u => C (u 1) (u 0), ?_, ?_, ?_⟩
  · intro v
    exact hCfree v
  · intro u
    exact hCne (u 1) (u 0)
  · intro u
    have h := (hClen (u 1) (u 0)).le
    change ((C (u 1) (u 0)).length : ℝ) ≤
      1 - Real.logb b (∏ j : Fin k, R (u 1 j) (u 0 j)) at h
    rw [Real.logb_prod _ _ (fun j _ => (hpos (u 1 j) (u 0 j)).ne')] at h
    simpa only [Finset.sum_neg_distrib, sub_eq_add_neg] using h

/-! ### Exact accounting of finite code lengths -/

private theorem flatMap_range_length {A : Type*} (f : ℕ → List A) (n : ℕ) :
    ((List.range n).flatMap f).length = ∑ j ∈ Finset.range n, (f j).length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
      List.length_append, Finset.sum_range_succ, ih]

/-- Grouping the first q times k letters into q complete blocks is an
exact partition of a real-valued sum. -/
private theorem sum_block_cost (F : ℕ → ℝ) (q k : ℕ) :
    (∑ j ∈ Finset.range q, ∑ s : Fin k, F (j * k + s.val)) =
      ∑ i ∈ Finset.range (q * k), F i := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, ih, Nat.succ_mul, Finset.sum_range_add]
    exact congrArg (fun S : ℝ => (∑ i ∈ Finset.range (q * k), F i) + S)
      (Finset.sum_range (n := k) (fun i => F (q * k + i))).symm

/-- Each completed block contributes one unit of overhead and its
letterwise cost. Dropping the unfinished block cannot increase the
cost when all letter costs are nonnegative. -/
theorem blockOut_cost_le {b : ℕ} (k : ℕ) (hk : 1 ≤ k)
    (code : (Fin 2 → Fin k → Fin b) → List (Fin b))
    (cost : Fin b × Fin b → ℝ) (hcost : ∀ p, 0 ≤ cost p)
    (hlen : ∀ u, ((code u).length : ℝ) ≤
      1 + ∑ j : Fin k, cost (u 0 j, u 1 j))
    (x y : ℕ → Fin b) (t : ℕ) :
    ((blockOut k code (input2 x y) t).length : ℝ) ≤
      (t : ℝ) / k + ∑ i ∈ Finset.range t, cost (x i, y i) := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hfloor : ((t / k : ℕ) : ℝ) ≤ (t : ℝ) / k := by
    apply (le_div_iff₀ hkR).mpr
    exact_mod_cast Nat.div_mul_le_self t k
  have hsum :
      (∑ i ∈ Finset.range ((t / k) * k), cost (x i, y i)) ≤
        ∑ i ∈ Finset.range t, cost (x i, y i) :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.div_mul_le_self t k)) (fun i _ _ => hcost (x i, y i))
  unfold blockOut
  rw [flatMap_range_length, Nat.cast_sum]
  calc
    _ ≤ ∑ j ∈ Finset.range (t / k),
        (1 + ∑ s : Fin k, cost (x (j * k + s.val), y (j * k + s.val))) := by
      apply Finset.sum_le_sum
      intro j _
      exact hlen (fun l => blockAt k (input2 x y l) j)
    _ = ((t / k : ℕ) : ℝ) +
        ∑ i ∈ Finset.range ((t / k) * k), cost (x i, y i) := by
      rw [Finset.sum_add_distrib, sum_block_cost (fun i => cost (x i, y i))]
      simp
    _ ≤ _ := add_le_add hfloor hsum

/-- Regroup the observed letter costs by joint letter counts. -/
private theorem sum_joint_cost {b : ℕ} (x y : ℕ → Fin b)
    (cost : Fin b × Fin b → ℝ) (n : ℕ) :
    (∑ p : Fin b × Fin b, ((jointCount x y p n : ℝ) * cost p)) =
      ∑ i ∈ Finset.range n, cost (x i, y i) := by
  classical
  calc
    _ = ∑ p : Fin b × Fin b, ∑ i ∈ Finset.range n,
        (if (x i, y i) = p then cost p else 0) := by
      apply Finset.sum_congr rfl
      intro p _
      simp only [jointCount, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : (x i, y i) = p <;> simp [h]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      simp

private theorem joint_frequency_cost {b : ℕ} (x y : ℕ → Fin b)
    (cost : Fin b × Fin b → ℝ) (n : ℕ) :
    (∑ p : Fin b × Fin b, (jointFrequency x y p n * cost p)) =
      (∑ i ∈ Finset.range n, cost (x i, y i)) / n := by
  calc
    _ = (∑ p : Fin b × Fin b, ((jointCount x y p n : ℝ) * cost p)) / n := by
      simp only [jointFrequency, div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p _
      ring
    _ = _ := by rw [sum_joint_cost]

/-- The all-cutoff ratio is bounded by a letterwise empirical average
and the reciprocal block length. -/
private theorem blockOut_ratio_le {b : ℕ} (k : ℕ) (hk : 1 ≤ k)
    (code : (Fin 2 → Fin k → Fin b) → List (Fin b))
    (cost : Fin b × Fin b → ℝ) (hcost : ∀ p, 0 ≤ cost p)
    (hlen : ∀ u, ((code u).length : ℝ) ≤
      1 + ∑ j : Fin k, cost (u 0 j, u 1 j))
    (x y : ℕ → Fin b) {t : ℕ} (ht : 0 < t) :
    ((blockOut k code (input2 x y) t).length : ℝ) / t ≤
      1 / (k : ℝ) + ∑ p : Fin b × Fin b, (jointFrequency x y p t * cost p) := by
  have htR : 0 < (t : ℝ) := by exact_mod_cast ht
  calc
    _ ≤ ((t : ℝ) / k + ∑ i ∈ Finset.range t, cost (x i, y i)) / t :=
      div_le_div_of_nonneg_right (blockOut_cost_le k hk code cost hcost hlen x y t) htR.le
    _ = _ := by
      rw [joint_frequency_cost, add_div, div_div, mul_comm (k : ℝ) (t : ℝ),
        ← div_div, div_self htR.ne']

/-- A cofinal limiting joint law of strictly deficient expected cost
gives an extended-real liminf of the compressor's ratios below one. -/
private theorem conditional_ratio_lt_one {b : ℕ} (hb : 2 ≤ b)
    (x y : ℕ → Fin b) (s : ℕ → ℕ) (hs : StrictMono s)
    (π : Fin b × Fin b → ℝ)
    (hlim : ∀ p, Tendsto (fun n => jointFrequency x y p (s n)) atTop (𝓝 (π p)))
    (R : Fin b → Fin b → ℝ) (hpos : ∀ e a, 0 < R e a)
    (hsum : ∀ e, ∑ a, R e a = 1)
    (hdef : (∑ p : Fin b × Fin b, (π p * (-Real.logb b (R p.2 p.1)))) < 1) :
    rhoCond x y < 1 := by
  classical
  have hbR : 1 < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
  have hb' : 1 ≤ b := by omega
  let cost (p : Fin b × Fin b) : ℝ := -Real.logb b (R p.2 p.1)
  have hcost (p : Fin b × Fin b) : 0 ≤ cost p := by
    have hle : R p.2 p.1 ≤ 1 := by
      rw [← hsum p.2]
      exact Finset.single_le_sum (fun a _ => (hpos p.2 a).le) (Finset.mem_univ p.1)
    change 0 ≤ -Real.logb b (R p.2 p.1)
    exact neg_nonneg.mpr (Real.logb_nonpos hbR (hpos p.2 p.1).le hle)
  let C : ℝ := ∑ p, (π p * cost p)
  have hC : C < 1 := hdef
  have hgap : 0 < 1 - C := sub_pos.mpr hC
  obtain ⟨k, hklarge⟩ := exists_nat_gt (1 / (1 - C))
  have hkR : 0 < (k : ℝ) := (div_pos zero_lt_one hgap).trans hklarge
  have hk : 1 ≤ k := Nat.cast_pos.mp hkR
  have hkcost : 1 / (k : ℝ) + C < 1 := by
    have hp := (div_lt_iff₀ hgap).mp hklarge
    have hsmall : 1 / (k : ℝ) < 1 - C := by
      apply (div_lt_iff₀ hkR).mpr
      simpa only [mul_comm (1 - C) (k : ℝ)] using hp
    linarith
  obtain ⟨code, hfree, hne, hlen⟩ := exists_conditional_block_code hb k hk R hpos hsum
  have hlen' (u : Fin 2 → Fin k → Fin b) :
      ((code u).length : ℝ) ≤ 1 + ∑ j : Fin k, cost (u 0 j, u 1 j) :=
    hlen u
  let M := blockTransducer k hb' hk Nat.two_pos code
  have hM : Compressor M := blockTransducer_compressor k hb' hk code hfree hne
  have hacc : M.Accepts (input2 x y) :=
    blockTransducer_accepts k hb' hk Nat.two_pos code hne (input2 x y)
  have hrho : rhoCond x y ≤ M.ratio Nat.two_pos (input2 x y) := by
    unfold rhoCond
    apply iInf_le_of_le M
    apply iInf_le_of_le hM
    exact iInf_le _ hacc
  have hcostlim : Tendsto (fun n =>
      ∑ p : Fin b × Fin b, (jointFrequency x y p (s n) * cost p))
      atTop (𝓝 C) :=
    tendsto_finsetSum (Finset.univ : Finset (Fin b × Fin b))
      (fun p _ => (hlim p).mul_const (cost p))
  have hboundlim : Tendsto (fun n =>
      1 / (k : ℝ) + ∑ p : Fin b × Fin b, (jointFrequency x y p (s n) * cost p))
      atTop (𝓝 (1 / (k : ℝ) + C)) :=
    tendsto_const_nhds.add hcostlim
  obtain ⟨B, hB, hB_one⟩ := exists_between hkcost
  have hgood : ∀ᶠ n : ℕ in atTop,
      1 / (k : ℝ) + ∑ p : Fin b × Fin b, (jointFrequency x y p (s n) * cost p) < B :=
    hboundlim.eventually (gt_mem_nhds hB)
  have hpositive : ∀ᶠ n : ℕ in atTop, 0 < s n :=
    hs.tendsto_atTop.eventually (eventually_gt_atTop 0)
  let v (t : ℕ) : ℝ≥0∞ :=
    if t = 0 then 0 else
      ((blockOut k code (input2 x y) t).length : ℝ≥0∞) / (t : ℝ≥0∞)
  have hratio_bound : ∀ᶠ n : ℕ in atTop, v (s n) ≤ ENNReal.ofReal B := by
    filter_upwards [hgood, hpositive] with n hn hnt
    have hreal := (blockOut_ratio_le k hk code cost hcost hlen' x y hnt).trans hn.le
    have hntR : 0 < (s n : ℝ) := by exact_mod_cast hnt
    have he :
        ENNReal.ofReal (((blockOut k code (input2 x y) (s n)).length : ℝ) / s n) =
          ((blockOut k code (input2 x y) (s n)).length : ℝ≥0∞) / (s n : ℝ≥0∞) := by
      rw [ENNReal.ofReal_div_of_pos hntR, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    change (if s n = 0 then (0 : ℝ≥0∞) else
      ((blockOut k code (input2 x y) (s n)).length : ℝ≥0∞) / (s n : ℝ≥0∞)) ≤
        ENNReal.ofReal B
    rw [ite_eq_right (Nat.ne_of_gt hnt), ← he]
    exact ENNReal.ofReal_le_ofReal hreal
  have hfreq : ∃ᶠ t : ℕ in atTop, v t ≤ ENNReal.ofReal B := by
    apply frequently_atTop.mpr
    intro N
    have hlarge : ∀ᶠ n : ℕ in atTop, N ≤ s n :=
      hs.tendsto_atTop.eventually (eventually_ge_atTop N)
    obtain ⟨n, hn, hn'⟩ := (hlarge.and hratio_bound).exists
    exact ⟨s n, hn, hn'⟩
  have hMratio : M.ratio Nat.two_pos (input2 x y) = liminf v atTop :=
    blockTransducer_ratio k hb' hk Nat.two_pos code (input2 x y)
  calc
    rhoCond x y ≤ M.ratio Nat.two_pos (input2 x y) := hrho
    _ = liminf v atTop := hMratio
    _ ≤ ENNReal.ofReal B := liminf_le_of_frequently_le' hfreq
    _ < 1 := ENNReal.ofReal_lt_one.mpr hB_one

/-- Proposition 3.3: a joint-frequency defect lets the oracle y help to compress x. -/
theorem frequency_defect : frequencyDefectStatement := by
  intro b hb x y c c' d m hm h
  obtain ⟨l, l', hne, hl, hl'⟩ := h
  have hcell :
      Tendsto (fun n => jointFrequency x y (c, d) (m n)) atTop (𝓝 l) := by
    simpa only [jointFrequency, jointCount, Prod.mk.injEq] using hl
  have hcell' :
      Tendsto (fun n => jointFrequency x y (c', d) (m n)) atTop (𝓝 l') := by
    simpa only [jointFrequency, jointCount, Prod.mk.injEq] using hl'
  obtain ⟨s, π, hs, hπ, hmass, hdefect, hlim⟩ :=
    joint_limit_with_defect x y c c' d m hm l l' hne hcell hcell'
  obtain ⟨R, hRpos, hRsum, hRcost⟩ :=
    exists_positive_conditional_weights hb π hπ hmass c c' d hdefect
  exact conditional_ratio_lt_one hb x y s hs π hlim R hRpos hRsum hRcost

end

end Agafonov.Becher
