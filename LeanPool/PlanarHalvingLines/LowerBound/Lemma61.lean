/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.LowerBound.Info

/-! # Conditional leaf estimates for Lemma 6.1 -/

@[expose] public section

namespace Halving.LowerBound

open Finset Real

/-- The sum over `y` of `Λ y * q y v`. -/
noncomputable def qavg {𝒴 β : Type*} [Fintype 𝒴] (Λ : 𝒴 → ℝ) (q : 𝒴 → β → ℝ) (v : β) : ℝ :=
  ∑ y, Λ y * q y v

lemma qavg_nonneg {𝒴 β : Type*} [Fintype 𝒴] (Λ : 𝒴 → ℝ) (hΛ : ∀ y, 0 ≤ Λ y)
    (q : 𝒴 → β → ℝ) (hq0 : ∀ y v, 0 ≤ q y v) (v : β) : 0 ≤ qavg Λ q v :=
  sum_nonneg fun y _ => mul_nonneg (hΛ y) (hq0 y v)

lemma qavg_sum_le {𝒴 β : Type*} [Fintype 𝒴] (Λ : 𝒴 → ℝ) (hΛ : ∀ y, 0 ≤ Λ y)
    (hΛ1 : ∑ y, Λ y = 1) (q : 𝒴 → β → ℝ) (T : Finset β) (hq1 : ∀ y, ∑ v ∈ T, q y v ≤ 1) :
    ∑ v ∈ T, qavg Λ q v ≤ 1 := by
  unfold qavg
  rw [sum_comm]
  calc ∑ y, ∑ v ∈ T, Λ y * q y v = ∑ y, Λ y * ∑ v ∈ T, q y v :=
        sum_congr rfl fun y _ => (mul_sum _ _ _).symm
    _ ≤ ∑ y, Λ y * 1 := sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hq1 y) (hΛ y)
    _ = 1 := by simpa using hΛ1

lemma qavg_ge {Ω 𝒴 β : Type*} [Fintype 𝒴] (Λ : 𝒴 → ℝ) (hΛ : ∀ y, 0 ≤ Λ y)
    (q : 𝒴 → β → ℝ) (hq0 : ∀ y v, 0 ≤ q y v)
    (hit : Ω → 𝒴 → Prop) [∀ ω y, Decidable (hit ω y)] (ω : Ω) (v : β) (ℓ : ℝ)
    (hlam : 0 < ∑ y with hit ω y, Λ y)
    (hcode : ∀ y, hit ω y → 0 < Λ y → 0 < q y v ∧ -logb 2 (q y v) ≤ ℓ) :
    0 < qavg Λ q v ∧ -logb 2 (qavg Λ q v) ≤ -logb 2 (∑ y with hit ω y, Λ y) + ℓ := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (-ℓ) := rpow_pos_of_pos (by norm_num) _
  have hlow : (∑ y with hit ω y, Λ y) * (2 : ℝ) ^ (-ℓ) ≤ qavg Λ q v := by
    rw [sum_mul]
    calc ∑ y with hit ω y, Λ y * (2 : ℝ) ^ (-ℓ) ≤ ∑ y with hit ω y, Λ y * q y v := by
          apply sum_le_sum
          intro y hy
          have hy' := (mem_filter.1 hy).2
          rcases (hΛ y).eq_or_lt with h0 | hp
          · rw [← h0]; simp
          · obtain ⟨hq, hl⟩ := hcode y hy' hp
            apply mul_le_mul_of_nonneg_left _ hp.le
            calc (2 : ℝ) ^ (-ℓ) ≤ (2 : ℝ) ^ (logb 2 (q y v)) :=
                  rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
              _ = q y v := rpow_logb (by norm_num) (by norm_num) hq
      _ ≤ qavg Λ q v := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun y _ _ => mul_nonneg (hΛ y) (hq0 y v))
  have hpos : 0 < (∑ y with hit ω y, Λ y) * (2 : ℝ) ^ (-ℓ) := mul_pos hlam h2
  refine ⟨lt_of_lt_of_le hpos hlow, ?_⟩
  have hm := logb_le_logb_of_le (b := 2) (by norm_num) hpos hlow
  rw [logb_mul hlam.ne' h2.ne', logb_rpow (by norm_num) (by norm_num)] at hm
  linarith

theorem leaf_gibbs {Ω β : Type*} [Fintype Ω] [DecidableEq β]
    (σ : Ω → ℝ) (hσ : ∀ ω, 0 ≤ σ ω) (N0 : Finset Ω)
    (V0 : Ω → β) (T : Finset β) (hT : ∀ ω ∈ N0, V0 ω ∈ T)
    (qb : β → ℝ) (hq0 : ∀ v, 0 ≤ qb v) (hq1 : ∑ v ∈ T, qb v ≤ 1)
    (hpos : ∀ ω ∈ N0, 0 < σ ω → 0 < qb (V0 ω)) :
    ∑ ω ∈ N0, σ ω * (-logb 2 (fibMass σ V0 (V0 ω)))
      ≤ ∑ ω ∈ N0, σ ω * (-logb 2 (qb (V0 ω))) + 2 := by
  set fib : Ω → ℝ := fun ω => fibMass σ V0 (V0 ω) with hfibdef
  have hfib_ge : ∀ ω, σ ω ≤ fib ω := fun ω =>
    single_le_sum (f := σ) (fun ω' _ => hσ ω') (mem_filter.2 ⟨mem_univ ω, rfl⟩)
  have hfib0 : ∀ ω, 0 ≤ fib ω := fun ω => sum_nonneg fun ω' _ => hσ ω'
  set Q : Ω → ℝ := fun ω => σ ω * qb (V0 ω) / fib ω with hQ
  have hQ0 : ∀ ω, 0 ≤ Q ω := fun ω => div_nonneg (mul_nonneg (hσ ω) (hq0 _)) (hfib0 ω)
  have hpq : ∀ ω ∈ N0, 0 < σ ω → 0 < Q ω := fun ω hω hp =>
    div_pos (mul_pos hp (hpos ω hω hp)) (lt_of_lt_of_le hp (hfib_ge ω))
  have hg := gibbs N0 σ Q (fun ω _ => hσ ω) (fun ω _ => hQ0 ω) hpq
  have hQtot : ∑ ω ∈ N0, Q ω ≤ 1 := by
    rw [← sum_fiberwise_of_maps_to (s := N0) (t := T) (g := V0) hT]
    calc ∑ v ∈ T, ∑ ω ∈ N0 with V0 ω = v, Q ω
        = ∑ v ∈ T, qb v * ((∑ ω ∈ N0 with V0 ω = v, σ ω) / fibMass σ V0 v) := by
          refine sum_congr rfl fun v _ => ?_
          rw [sum_div, mul_sum]
          refine sum_congr rfl fun ω hω => ?_
          have e := (mem_filter.1 hω).2
          change σ ω * qb (V0 ω) / fibMass σ V0 (V0 ω) = qb v * (σ ω / fibMass σ V0 v)
          rw [e]; ring
      _ ≤ ∑ v ∈ T, qb v * 1 := by
          apply sum_le_sum
          intro v _
          apply mul_le_mul_of_nonneg_left _ (hq0 v)
          apply div_le_one_of_le₀ _ (sum_nonneg fun ω _ => hσ ω)
          apply sum_le_sum_of_subset_of_nonneg
          · intro ω hω
            simp only [mem_filter] at hω ⊢
            exact ⟨mem_univ ω, hω.2⟩
          · intro ω _ _; exact hσ ω
      _ ≤ 1 := by simpa using hq1
  have hterm : ∀ ω ∈ N0, σ ω * logb 2 (Q ω / σ ω) =
      σ ω * (-logb 2 (fib ω)) - σ ω * (-logb 2 (qb (V0 ω))) := by
    intro ω hω
    rcases (hσ ω).eq_or_lt with h0 | hp
    · rw [← h0]; simp
    · have hf : 0 < fib ω := lt_of_lt_of_le hp (hfib_ge ω)
      have hqp := hpos ω hω hp
      have e : Q ω / σ ω = qb (V0 ω) / fib ω := by
        change σ ω * qb (V0 ω) / fib ω / σ ω = qb (V0 ω) / fib ω
        rw [div_div, div_eq_div_iff (mul_pos hf hp).ne' hf.ne']
        ring
      rw [e, logb_div hqp.ne' hf.ne']
      ring
  rw [sum_congr rfl hterm, sum_sub_distrib] at hg
  have hσN0 : 0 ≤ ∑ ω ∈ N0, σ ω := sum_nonneg fun ω _ => hσ ω
  have hb : (∑ ω ∈ N0, Q ω - ∑ ω ∈ N0, σ ω) / Real.log 2 ≤ 2 := by
    rw [div_le_iff₀ log_two_pos']
    nlinarith [log_two_ge_half]
  linarith

theorem info_refine {Ω 𝒴 β : Type*} [Fintype Ω] [Fintype 𝒴] [DecidableEq β]
    (σ : Ω → ℝ) (hσ : ∀ ω, 0 ≤ σ ω) (N0 : Finset Ω)
    (Λ : 𝒴 → ℝ) (hΛ : ∀ y, 0 ≤ Λ y) (hΛ1 : ∑ y, Λ y = 1)
    (hit : Ω → 𝒴 → Prop) [∀ ω y, Decidable (hit ω y)]
    (V0 : Ω → β) (T : Finset β) (hT : ∀ ω ∈ N0, V0 ω ∈ T)
    (q : 𝒴 → β → ℝ) (hq0 : ∀ y v, 0 ≤ q y v) (hq1 : ∀ y, ∑ v ∈ T, q y v ≤ 1)
    (ℓ : Ω → ℝ)
    (hlam : ∀ ω ∈ N0, 0 < σ ω → 0 < ∑ y with hit ω y, Λ y)
    (hcode : ∀ ω ∈ N0, 0 < σ ω → ∀ y, hit ω y → 0 < Λ y →
      0 < q y (V0 ω) ∧ -logb 2 (q y (V0 ω)) ≤ ℓ ω) :
    ∑ ω ∈ N0, σ ω * (-logb 2 (fibMass σ V0 (V0 ω))) - ∑ ω ∈ N0, σ ω * ℓ ω - 2
      ≤ ∑ ω ∈ N0, σ ω * (-logb 2 (∑ y with hit ω y, Λ y)) := by
  have hper : ∀ ω ∈ N0, 0 < σ ω → 0 < qavg Λ q (V0 ω) ∧
      -logb 2 (qavg Λ q (V0 ω)) ≤ -logb 2 (∑ y with hit ω y, Λ y) + ℓ ω := fun ω hω hp =>
    qavg_ge Λ hΛ q hq0 hit ω (V0 ω) (ℓ ω) (hlam ω hω hp) (hcode ω hω hp)
  have hg := leaf_gibbs σ hσ N0 V0 T hT (qavg Λ q) (qavg_nonneg Λ hΛ q hq0)
    (qavg_sum_le Λ hΛ hΛ1 q T hq1) (fun ω hω hp => (hper ω hω hp).1)
  have hsum : ∑ ω ∈ N0, σ ω * (-logb 2 (qavg Λ q (V0 ω))) ≤
      ∑ ω ∈ N0, σ ω * (-logb 2 (∑ y with hit ω y, Λ y)) + ∑ ω ∈ N0, σ ω * ℓ ω := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro ω hω
    rcases (hσ ω).eq_or_lt with h0 | hp
    · rw [← h0]; simp
    · rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hper ω hω hp).2 hp.le
  linarith

section Tree

variable {Ω : Type*}

/-- The pre data in the lower bound construction. -/
def pre (path : Ω → ℕ → Bool × Bool) (ω : Ω) : ℕ → List (Bool × Bool)
  | 0 => []
  | k + 1 => pre path ω k ++ [path ω k]

variable (path : Ω → ℕ → Bool × Bool)

lemma pre_succ (ω : Ω) (k : ℕ) : pre path ω (k + 1) = pre path ω k ++ [path ω k] := rfl

@[simp] lemma pre_length (ω : Ω) (k : ℕ) : (pre path ω k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [pre_succ, ih]

lemma pre_take (ω : Ω) {j k : ℕ} (h : j ≤ k) : (pre path ω k).take j = pre path ω j := by
  induction k with
  | zero =>
    have : j = 0 := by omega
    subst this; rfl
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le h with h' | h'
    · rw [pre_succ, List.take_append, ih (by omega)]
      have : j - (pre path ω k).length = 0 := by simp; omega
      rw [this]; simp
    · subst h'; exact List.take_of_length_le (by simp)
lemma pre_eq_of_le {ω ω' : Ω} {j k : ℕ} (h : pre path ω' k = pre path ω k) (hjk : j ≤ k) :
    pre path ω' j = pre path ω j := by
  rw [← pre_take path ω' hjk, h, pre_take path ω hjk]

lemma pre_succ_eq_iff (ω' : Ω) (s : List (Bool × Bool)) (a : Bool × Bool) :
    pre path ω' (s.length + 1) = s ++ [a] ↔ pre path ω' s.length = s ∧ path ω' s.length = a := by
  rw [pre_succ]
  constructor
  · intro h
    have := List.append_inj h (by simp)
    exact ⟨this.1, by simpa using this.2⟩
  · rintro ⟨h1, h2⟩; rw [h1, h2]

variable [Fintype Ω] (σ : Ω → ℝ)

/-- The sum over `ω with pre path ω s.length = s` of `σ ω`. -/
noncomputable def cyl (s : List (Bool × Bool)) : ℝ := ∑ ω with pre path ω s.length = s, σ ω

/-- The sum defining the cyl h in the lower bound calculation. -/
noncomputable def cylH (s : List (Bool × Bool)) (h : Bool) : ℝ :=
  ∑ ω with pre path ω s.length = s ∧ (path ω s.length).1 = h, σ ω

variable {σ}

lemma cyl_nonneg (hσ : ∀ ω, 0 ≤ σ ω) (s) : 0 ≤ cyl path σ s := sum_nonneg fun ω _ => hσ ω
lemma cylH_nonneg (hσ : ∀ ω, 0 ≤ σ ω) (s h) : 0 ≤ cylH path σ s h :=
  sum_nonneg fun ω _ => hσ ω

lemma cylH_le_cyl (hσ : ∀ ω, 0 ≤ σ ω) (s h) : cylH path σ s h ≤ cyl path σ s := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro ω hω; simp only [mem_filter] at hω ⊢; exact ⟨hω.1, hω.2.1⟩
  · intro ω _ _; exact hσ ω

lemma cylH_sum (s) : cylH path σ s true + cylH path σ s false = cyl path σ s := by
  rw [cylH, cylH, cyl, sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun ω _ => ?_
  by_cases hP : pre path ω s.length = s <;> cases hb : (path ω s.length).1 <;> simp [hP]

lemma cyl_append_sum (s) (h : Bool) :
    cyl path σ (s ++ [(h, true)]) + cyl path σ (s ++ [(h, false)]) = cylH path σ s h := by
  simp only [cyl, cylH, List.length_append, List.length_singleton, pre_succ_eq_iff]
  rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun ω _ => ?_
  by_cases hP : pre path ω s.length = s
  · rcases hpw : path ω s.length with ⟨b1, b2⟩
    cases h <;> cases b1 <;> cases b2 <;> simp [hP]
  · simp [hP]

lemma self_le_cyl (hσ : ∀ ω, 0 ≤ σ ω) (ω : Ω) (k : ℕ) : σ ω ≤ cyl path σ (pre path ω k) :=
  single_le_sum (f := σ) (fun ω' _ => hσ ω') (mem_filter.2 ⟨mem_univ ω, by simp⟩)

lemma self_le_cylH (hσ : ∀ ω, 0 ≤ σ ω) (ω : Ω) (k : ℕ) :
    σ ω ≤ cylH path σ (pre path ω k) (path ω k).1 :=
  single_le_sum (f := σ) (fun ω' _ => hσ ω') (mem_filter.2 ⟨mem_univ ω, by simp⟩)

lemma cyl_anti (hσ : ∀ ω, 0 ≤ σ ω) (ω : Ω) {j k : ℕ} (h : j ≤ k) :
    cyl path σ (pre path ω k) ≤ cyl path σ (pre path ω j) := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro ω' hω'
    simp only [mem_filter, pre_length] at hω' ⊢
    exact ⟨hω'.1, pre_eq_of_le path hω'.2 h⟩
  · intro ω _ _; exact hσ ω

lemma cyl_le_total (hσ : ∀ ω, 0 ≤ σ ω) (s) : cyl path σ s ≤ ∑ ω, σ ω :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun ω _ _ => hσ ω)

variable (σ)

/--
The u h given by `-logb 2 (cylH path σ (pre path ω j) (path ω j).1 / cyl path σ (pre path ω
j))`.
-/
noncomputable def uH (ω : Ω) (j : ℕ) : ℝ :=
  -logb 2 (cylH path σ (pre path ω j) (path ω j).1 / cyl path σ (pre path ω j))

/-- The info q given by `-logb 2 (cyl path σ (pre path ω (j + 1)) / cyl path σ (pre path ω j))`. -/
noncomputable def infoQ (ω : Ω) (j : ℕ) : ℝ :=
  -logb 2 (cyl path σ (pre path ω (j + 1)) / cyl path σ (pre path ω j))

/-- The mleaf given by `-logb 2 (cyl path σ (pre path ω (τ ω)))`. -/
noncomputable def Mleaf (τ : Ω → ℕ) (ω : Ω) : ℝ := -logb 2 (cyl path σ (pre path ω (τ ω)))

variable {σ}

lemma infoQ_nonneg (hσ : ∀ ω, 0 ≤ σ ω) (ω : Ω) (j : ℕ) : 0 ≤ infoQ path σ ω j := by
  unfold infoQ
  have h1 := cyl_anti path hσ ω (Nat.le_succ j)
  have h0 := cyl_nonneg path hσ (pre path ω (j + 1))
  have : logb 2 (cyl path σ (pre path ω (j + 1)) / cyl path σ (pre path ω j)) ≤ 0 :=
    logb_nonpos (by norm_num) (div_nonneg h0 (cyl_nonneg path hσ _))
      (div_le_one_of_le₀ h1 (cyl_nonneg path hσ _))
  linarith

variable {𝒴 : Type*}

open Classical in
/-- The existence condition `∃ ω' ∈ cand, pre path ω' (s.length + 1) = s ++ [a] ∧ hit ω' y`. -/
def feas (cand : Finset Ω) (hit : Ω → 𝒴 → Prop) (y : 𝒴) (s : List (Bool × Bool))
    (a : Bool × Bool) : Prop :=
  ∃ ω' ∈ cand, pre path ω' (s.length + 1) = s ++ [a] ∧ hit ω' y

variable (σ)
open Classical in
/-- The numerical code w used in the lower bound estimate. -/
noncomputable def codeW (cand : Finset Ω) (hit : Ω → 𝒴 → Prop) (y : 𝒴)
    (s : List (Bool × Bool)) (a : Bool × Bool) : ℝ :=
  if feas path cand hit y s a then
    cylH path σ s a.1 / cyl path σ s *
      (if feas path cand hit y s (a.1, !a.2) then cyl path σ (s ++ [a]) / cylH path σ s a.1
        else 1)
  else 0

variable {σ}

lemma codeW_nonneg (hσ : ∀ ω, 0 ≤ σ ω) (cand : Finset Ω) (hit : Ω → 𝒴 → Prop) (y : 𝒴) (s a) :
    0 ≤ codeW path σ cand hit y s a := by
  unfold codeW
  have h1 := cylH_nonneg path hσ s a.1
  have h2 := cyl_nonneg path hσ s
  have h3 := cyl_nonneg path hσ (s ++ [a])
  split_ifs <;> positivity

lemma codeW_sum_le_one (hσ : ∀ ω, 0 ≤ σ ω) (cand : Finset Ω) (hit : Ω → 𝒴 → Prop) (y : 𝒴)
    (s : List (Bool × Bool)) : ∑ a, codeW path σ cand hit y s a ≤ 1 := by
  rw [Fintype.sum_prod_type]
  have hcyl := cyl_nonneg path hσ s
  have per : ∀ h : Bool, ∑ v, codeW path σ cand hit y s (h, v) ≤ cylH path σ s h /
      cyl path σ s := by
    intro h
    rw [Fintype.sum_bool]
    have hH := cylH_nonneg path hσ s h
    have ha : 0 ≤ cylH path σ s h / cyl path σ s := div_nonneg hH hcyl
    have hsum := cyl_append_sum path (σ := σ) s h
    have ht := cyl_nonneg path hσ (s ++ [(h, true)])
    have hf := cyl_nonneg path hσ (s ++ [(h, false)])
    unfold codeW
    by_cases Ft : feas path cand hit y s (h, true) <;>
      by_cases Ff : feas path cand hit y s (h, false) <;>
        simp only [Bool.not_true, Bool.not_false, Ft, Ff, ite_true, ite_false]
    · rw [← mul_add, ← add_div]
      calc cylH path σ s h / cyl path σ s *
            ((cyl path σ (s ++ [(h, true)]) + cyl path σ (s ++ [(h, false)])) / cylH path σ s h)
          ≤ cylH path σ s h / cyl path σ s * 1 :=
            mul_le_mul_of_nonneg_left (div_le_one_of_le₀ hsum.le hH) ha
        _ = _ := mul_one _
    · simp
    · simp
    · simpa using ha
  calc ∑ h, ∑ v, codeW path σ cand hit y s (h, v) ≤ ∑ h : Bool, cylH path σ s h / cyl path σ s :=
        sum_le_sum fun h _ => per h
    _ ≤ 1 := by
        rw [Fintype.sum_bool, ← add_div]
        exact div_le_one_of_le₀ (cylH_sum path s).le hcyl

lemma wt_pre (cand : Finset Ω) (hit : Ω → 𝒴 → Prop) (y : 𝒴) (ω : Ω) (k : ℕ) :
    wt (codeW path σ cand hit y) [] (pre path ω k) =
      ∏ j ∈ range k, codeW path σ cand hit y (pre path ω j) (path ω j) := by
  induction k with
  | zero => simp [pre, wt]
  | succ k ih => rw [pre_succ, wt_append, ih, wt_singleton, List.nil_append, prod_range_succ]

lemma codeW_true_path (hσ : ∀ ω, 0 ≤ σ ω) (cand : Finset Ω) (hit : Ω → 𝒴 → Prop) (y : 𝒴)
    (near : Ω → ℕ → Prop) [∀ ω j, Decidable (near ω j)]
    (ω : Ω) (hωc : ω ∈ cand) (hpos : 0 < σ ω) (hy : hit ω y) (j : ℕ)
    (hgeo : feas path cand hit y (pre path ω j) ((path ω j).1, !(path ω j).2) → near ω j) :
    0 < codeW path σ cand hit y (pre path ω j) (path ω j) ∧
      -logb 2 (codeW path σ cand hit y (pre path ω j) (path ω j)) ≤
        uH path σ ω j + (if near ω j then infoQ path σ ω j else 0) := by
  have hfeas : feas path cand hit y (pre path ω j) (path ω j) :=
    ⟨ω, hωc, by rw [pre_length]; rfl, hy⟩
  have hc : 0 < cyl path σ (pre path ω j) := lt_of_lt_of_le hpos (self_le_cyl path hσ ω j)
  have hH : 0 < cylH path σ (pre path ω j) (path ω j).1 :=
    lt_of_lt_of_le hpos (self_le_cylH path hσ ω j)
  have hc1 : 0 < cyl path σ (pre path ω j ++ [path ω j]) :=
    lt_of_lt_of_le hpos (self_le_cyl path hσ ω (j + 1))
  have hHle := cylH_le_cyl path hσ (pre path ω j) (path ω j).1
  have hr1 : 0 < cylH path σ (pre path ω j) (path ω j).1 / cyl path σ (pre path ω j) :=
    div_pos hH hc
  unfold codeW
  rw [ite_eq_left hfeas]
  by_cases h2 : feas path cand hit y (pre path ω j) ((path ω j).1, !(path ω j).2)
  · rw [ite_eq_left h2]
    have hr2 : 0 < cyl path σ (pre path ω j ++ [path ω j]) /
        cylH path σ (pre path ω j) (path ω j).1 := div_pos hc1 hH
    refine ⟨mul_pos hr1 hr2, ?_⟩
    rw [logb_mul hr1.ne' hr2.ne', ite_eq_left (hgeo h2)]
    have hmono : logb 2 (cyl path σ (pre path ω (j + 1)) / cyl path σ (pre path ω j)) ≤
        logb 2 (cyl path σ (pre path ω j ++ [path ω j]) /
          cylH path σ (pre path ω j) (path ω j).1) := by
      apply logb_le_logb_of_le (by norm_num) (div_pos hc1 hc)
      exact div_le_div_of_nonneg_left hc1.le hH hHle
    unfold uH infoQ
    linarith
  · rw [ite_eq_right h2, mul_one]
    refine ⟨hr1, ?_⟩
    have := infoQ_nonneg path hσ ω j
    unfold uH
    split_ifs <;> linarith

end Tree

theorem lemma6_1_local {Ω 𝒴 : Type*} [Fintype Ω] [Fintype 𝒴]
    (σ : Ω → ℝ) (hσ : ∀ ω, 0 ≤ σ ω) (hσ1 : ∑ ω, σ ω ≤ 1)
    (path : Ω → ℕ → Bool × Bool) (τ : Ω → ℕ)
    (hstop : ∀ ω ω', pre path ω' (τ ω) = pre path ω (τ ω) → τ ω' = τ ω)
    (N0 : Finset Ω)
    (m : 𝒴 → ℝ) (hm : ∀ y, 0 ≤ m y) (hit : Ω → 𝒴 → Prop) [∀ ω y, Decidable (hit ω y)]
    (C12 rold : ℝ) (hC12 : 1 ≤ C12) (hrold : 0 < rold) (rnew : Ω → ℝ)
    (h12tot : ∑ y, m y ≤ C12 * rold)
    (h12 : ∀ ω ∈ N0, 0 < σ ω → 0 < rnew ω ∧ rnew ω ≤ C12 * ∑ y with hit ω y, m y)
    (near : Ω → ℕ → Prop) [∀ ω j, Decidable (near ω j)]
    (hgeo : ∀ ω ∈ N0, 0 < σ ω → ∀ y, hit ω y → 0 < m y → ∀ j < τ ω, ∀ ω' ∈ N0, 0 < σ ω' →
      pre path ω' (j + 1) = pre path ω j ++ [((path ω j).1, !(path ω j).2)] → hit ω' y →
      near ω j) :
    ∑ ω ∈ N0, σ ω * Mleaf path σ τ ω
        - ∑ ω ∈ N0, σ ω * ∑ j ∈ range (τ ω), uH path σ ω j
        - ∑ ω ∈ N0, σ ω * ∑ j ∈ range (τ ω), (if near ω j then infoQ path σ ω j else 0)
        - (2 + 2 * logb 2 C12)
      ≤ ∑ ω ∈ N0, σ ω * logb 2 (rold / rnew ω) := by
  have hC12pos : 0 < C12 := by linarith
  have hlogC : 0 ≤ logb 2 C12 := logb_nonneg (by norm_num) hC12
  have hσN0 : ∑ ω ∈ N0, σ ω ≤ 1 :=
    le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun ω _ _ => hσ ω)) hσ1
  have hσN0' : 0 ≤ ∑ ω ∈ N0, σ ω := sum_nonneg fun ω _ => hσ ω
  set M := ∑ y, m y with hMdef
  rcases (sum_nonneg fun y _ => hm y : 0 ≤ M).eq_or_lt with hM0 | hMpos
  · have hz : ∀ ω ∈ N0, σ ω = 0 := by
      intro ω hω
      by_contra hne
      have hp : 0 < σ ω := lt_of_le_of_ne (hσ ω) (Ne.symm hne)
      obtain ⟨h1, h2⟩ := h12 ω hω hp
      have : ∑ y with hit ω y, m y ≤ M :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun y _ _ => hm y)
      nlinarith
    have hzero : ∀ f : Ω → ℝ, ∑ ω ∈ N0, σ ω * f ω = 0 := fun f =>
      sum_eq_zero fun ω hω => by rw [hz ω hω, zero_mul]
    rw [hzero, hzero, hzero, hzero]
    linarith
  set Λ : 𝒴 → ℝ := fun y => m y / M with hΛdef
  have hΛ0 : ∀ y, 0 ≤ Λ y := fun y => div_nonneg (hm y) hMpos.le
  have hΛ1 : ∑ y, Λ y = 1 := by rw [hΛdef]; simp only; rw [← sum_div, div_self hMpos.ne']
  have hΛhit : ∀ ω, ∑ y with hit ω y, Λ y = (∑ y with hit ω y, m y) / M := fun ω => by
    rw [hΛdef]; simp only; rw [sum_div]
  have h12log : ∀ ω ∈ N0, 0 < σ ω →
      -logb 2 (∑ y with hit ω y, Λ y) - 2 * logb 2 C12 ≤ logb 2 (rold / rnew ω) := by
    intro ω hω hp
    obtain ⟨h1, h2⟩ := h12 ω hω hp
    have hhit : 0 < ∑ y with hit ω y, m y := by
      by_contra hn; push Not at hn; nlinarith
    have hlow : rnew ω / (C12 ^ 2 * rold) ≤ ∑ y with hit ω y, Λ y := by
      rw [hΛhit, div_le_div_iff₀ (by positivity) hMpos]
      calc rnew ω * M ≤ (C12 * ∑ y with hit ω y, m y) * (C12 * rold) :=
            mul_le_mul h2 h12tot hMpos.le (by positivity)
        _ = (∑ y with hit ω y, m y) * (C12 ^ 2 * rold) := by ring
    have hmono := logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hlow
    have hid : logb 2 (rnew ω / (C12 ^ 2 * rold)) = -logb 2 (rold / rnew ω) - 2 * logb 2 C12 := by
      rw [logb_div h1.ne' (by positivity), logb_mul (by positivity) hrold.ne', logb_pow,
        logb_div hrold.ne' h1.ne']
      push_cast; ring
    linarith
  set cand := N0.filter (fun ω => 0 < σ ω) with hcand
  set V0 : Ω → List (Bool × Bool) := fun ω => pre path ω (τ ω) with hV0
  set q : 𝒴 → List (Bool × Bool) → ℝ := fun y v => wt (codeW path σ cand hit y) [] v with hqdef
  set ℓ : Ω → ℝ := fun ω => ∑ j ∈ range (τ ω),
    (uH path σ ω j + if near ω j then infoQ path σ ω j else 0) with hℓ
  have hq0 : ∀ y v, 0 ≤ q y v := fun y v => wt_nonneg _ (codeW_nonneg path hσ cand hit y) [] v
  have hpf : ∀ t ∈ N0.image V0, ∀ t' ∈ N0.image V0, t <+: t' → t = t' := by
    intro t ht t' ht' hpre
    obtain ⟨ω1, _, rfl⟩ := mem_image.1 ht
    obtain ⟨ω2, _, rfl⟩ := mem_image.1 ht'
    have hlen : τ ω1 ≤ τ ω2 := by simpa [hV0] using hpre.length_le
    have htk : pre path ω2 (τ ω1) = pre path ω1 (τ ω1) := by
      have := List.prefix_iff_eq_take.1 hpre
      simp only [hV0, pre_length] at this
      rw [this, pre_take path ω2 hlen]
    have hτ := hstop ω1 ω2 htk
    simp only [hV0, hτ, htk]
  have hq1 : ∀ y, ∑ v ∈ N0.image V0, q y v ≤ 1 := fun y =>
    kraft _ (codeW_nonneg path hσ cand hit y) (codeW_sum_le_one path hσ cand hit y) _ hpf
  have hcode : ∀ ω ∈ N0, 0 < σ ω → ∀ y, hit ω y → 0 < Λ y →
      0 < q y (V0 ω) ∧ -logb 2 (q y (V0 ω)) ≤ ℓ ω := by
    intro ω hω hp y hy hΛy
    have hmy : 0 < m y := by
      have := hΛy; rw [hΛdef] at this; simp only at this
      exact (div_pos_iff_of_pos_right hMpos).1 this
    have hωc : ω ∈ cand := mem_filter.2 ⟨hω, hp⟩
    have hfac : ∀ j ∈ range (τ ω),
        0 < codeW path σ cand hit y (pre path ω j) (path ω j) ∧
        -logb 2 (codeW path σ cand hit y (pre path ω j) (path ω j)) ≤
          uH path σ ω j + (if near ω j then infoQ path σ ω j else 0) := by
      intro j hj
      apply codeW_true_path path hσ cand hit y near ω hωc hp hy j
      rintro ⟨ω', hω'c, hpre', hy'⟩
      obtain ⟨hω'N, hω'p⟩ := mem_filter.1 hω'c
      rw [pre_length] at hpre'
      exact hgeo ω hω hp y hy hmy j (mem_range.1 hj) ω' hω'N hω'p hpre' hy'
    have hprod : q y (V0 ω) = ∏ j ∈ range (τ ω),
        codeW path σ cand hit y (pre path ω j) (path ω j) := by
      simp only [hqdef, hV0]; exact wt_pre path cand hit y ω (τ ω)
    have hpos : 0 < q y (V0 ω) := by
      rw [hprod]; exact prod_pos fun j hj => (hfac j hj).1
    refine ⟨hpos, ?_⟩
    rw [hprod]
    have hlog : logb 2 (∏ j ∈ range (τ ω), codeW path σ cand hit y (pre path ω j) (path ω j)) =
        ∑ j ∈ range (τ ω), logb 2 (codeW path σ cand hit y (pre path ω j) (path ω j)) := by
      simp only [logb]
      rw [Real.log_prod (fun j hj => (hfac j hj).1.ne'), sum_div]
    rw [hlog, ← sum_neg_distrib]
    exact sum_le_sum fun j hj => (hfac j hj).2
  have hlam : ∀ ω ∈ N0, 0 < σ ω → 0 < ∑ y with hit ω y, Λ y := by
    intro ω hω hp
    obtain ⟨h1, h2⟩ := h12 ω hω hp
    have hhit : 0 < ∑ y with hit ω y, m y := by
      by_contra hn; push Not at hn; nlinarith
    rw [hΛhit]; exact div_pos hhit hMpos
  have hinfo := info_refine σ hσ N0 Λ hΛ0 hΛ1 hit V0 (N0.image V0)
    (fun ω hω => mem_image_of_mem V0 hω) q (fun y v => hq0 y v) hq1 ℓ hlam hcode
  have hfib : ∀ ω, fibMass σ V0 (V0 ω) = cyl path σ (pre path ω (τ ω)) := by
    intro ω
    unfold fibMass cyl
    rw [pre_length]
    apply sum_congr _ (fun _ _ => rfl)
    ext ω'
    simp only [mem_filter, mem_univ, true_and, hV0]
    constructor
    · intro h
      have hl : τ ω' = τ ω := by simpa using congrArg List.length h
      rw [hl] at h; exact h
    · intro h
      have hl := hstop ω ω' h
      rw [hl]; exact h
  simp only [hfib] at hinfo
  have hcomb : ∑ ω ∈ N0, σ ω * (-logb 2 (∑ y with hit ω y, Λ y)) - 2 * logb 2 C12
      ≤ ∑ ω ∈ N0, σ ω * logb 2 (rold / rnew ω) := by
    have hterm : ∀ ω ∈ N0, σ ω * (-logb 2 (∑ y with hit ω y, Λ y)) - σ ω * (2 * logb 2 C12)
        ≤ σ ω * logb 2 (rold / rnew ω) := by
      intro ω hω
      rcases (hσ ω).eq_or_lt with h0 | hp
      · rw [← h0]; simp
      · have := h12log ω hω hp
        rw [← mul_sub]
        exact mul_le_mul_of_nonneg_left this (hσ ω)
    have := sum_le_sum hterm
    rw [sum_sub_distrib, ← sum_mul] at this
    nlinarith
  have hℓsplit : ∑ ω ∈ N0, σ ω * ℓ ω =
      ∑ ω ∈ N0, σ ω * ∑ j ∈ range (τ ω), uH path σ ω j
        + ∑ ω ∈ N0, σ ω * ∑ j ∈ range (τ ω), (if near ω j then infoQ path σ ω j else 0) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun ω _ => ?_
    rw [hℓ]; simp only; rw [sum_add_distrib, mul_add]
  unfold Mleaf
  linarith

/-- The sum defining the b eq3 2 in the lower bound calculation. -/
noncomputable def B_eq3_2 {Ω : Type*} [Fintype Ω] (σ : Ω → ℝ) (path : Ω → ℕ → Bool × Bool)
    (near : Ω → ℕ → Prop) [∀ ω j, Decidable (near ω j)] (n : ℕ) (C D : ℝ) : ℝ :=
  ∑ ω, σ ω * ∑ j ∈ range n,
    (if (2 : ℝ) ^ (-D) ≤ cyl path σ (pre path ω j) ∧ near ω j then
      min (infoQ path σ ω j) (C * D) else 0)

theorem near_le_B_eq3_2 {Ω : Type*} [Fintype Ω] (σ : Ω → ℝ) (hσ : ∀ ω, 0 ≤ σ ω)
    (hσ1 : ∑ ω, σ ω ≤ 1) (path : Ω → ℕ → Bool × Bool) (τ : Ω → ℕ) (N0 : Finset Ω)
    (near : Ω → ℕ → Prop) [∀ ω j, Decidable (near ω j)] (n : ℕ) (C D : ℝ) (hCD : 0 ≤ C * D)
    (hn : ∀ ω ∈ N0, τ ω ≤ n)
    (hτD : ∀ ω ∈ N0, ∀ j < τ ω, (2 : ℝ) ^ (-D) < cyl path σ (pre path ω j))
    (hM : ∀ ω ∈ N0, 0 < σ ω → Mleaf path σ τ ω ≤ C * D) :
    ∑ ω ∈ N0, σ ω * ∑ j ∈ range (τ ω), (if near ω j then infoQ path σ ω j else 0)
      ≤ B_eq3_2 σ path near n C D := by
  have hnn : ∀ ω j, 0 ≤ (if (2 : ℝ) ^ (-D) ≤ cyl path σ (pre path ω j) ∧ near ω j then
      min (infoQ path σ ω j) (C * D) else 0) := by
    intro ω j
    split_ifs
    · exact le_min (infoQ_nonneg path hσ ω j) hCD
    · exact le_rfl
  unfold B_eq3_2
  calc ∑ ω ∈ N0, σ ω * ∑ j ∈ range (τ ω), (if near ω j then infoQ path σ ω j else 0)
      ≤ ∑ ω ∈ N0, σ ω * ∑ j ∈ range n,
          (if (2 : ℝ) ^ (-D) ≤ cyl path σ (pre path ω j) ∧ near ω j then
            min (infoQ path σ ω j) (C * D) else 0) := by
        apply sum_le_sum
        intro ω hω
        rcases (hσ ω).eq_or_lt with h0 | hp
        · rw [← h0]; simp
        apply mul_le_mul_of_nonneg_left _ (hσ ω)
        calc ∑ j ∈ range (τ ω), (if near ω j then infoQ path σ ω j else 0)
            = ∑ j ∈ range (τ ω), (if (2 : ℝ) ^ (-D) ≤ cyl path σ (pre path ω j) ∧ near ω j then
                min (infoQ path σ ω j) (C * D) else 0) := by
              refine sum_congr rfl fun j hj => ?_
              have hjt := mem_range.1 hj
              have hD := (hτD ω hω j hjt).le
              have hinf : infoQ path σ ω j ≤ C * D := by
                have hτpos : 0 < cyl path σ (pre path ω (τ ω)) :=
                  lt_of_lt_of_le hp (self_le_cyl path hσ ω _)
                have h1 : cyl path σ (pre path ω (τ ω)) ≤ cyl path σ (pre path ω (j + 1)) :=
                  cyl_anti path hσ ω (by omega)
                have hj1 : 0 < cyl path σ (pre path ω (j + 1)) := lt_of_lt_of_le hτpos h1
                have hj0 : 0 < cyl path σ (pre path ω j) :=
                  lt_of_lt_of_le hp (self_le_cyl path hσ ω _)
                have hle1 : cyl path σ (pre path ω j) ≤ 1 :=
                  le_trans (cyl_le_total path hσ _) hσ1
                have hl0 : logb 2 (cyl path σ (pre path ω j)) ≤ 0 :=
                    logb_nonpos (by norm_num) hj0.le hle1
                have hl1 := logb_le_logb_of_le (b := 2) (by norm_num) hτpos h1
                have := hM ω hω hp
                unfold Mleaf at this
                unfold infoQ
                rw [logb_div hj1.ne' hj0.ne']
                linarith
              by_cases hnr : near ω j
              · simp [hnr, hD, min_eq_left hinf]
              · simp [hnr]
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg
              (range_subset_range.2 (hn ω hω)) (fun j _ _ => hnn ω j)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun ω _ _ => mul_nonneg (hσ ω) (sum_nonneg fun j _ => hnn ω j))

end Halving.LowerBound
