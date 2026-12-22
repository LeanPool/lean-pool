/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Segments.Lemma4_4

/-! # Depth and sums over descendants -/

@[expose] public section

namespace Halving.Segments

open Finset Real

noncomputable section

open scoped Classical in
theorem le_sum_indicator {x : ℝ} (_hx : 0 ≤ x) {N : ℕ} (hN : x ≤ N) :
    x ≤ ∑ t ∈ range N, (if (t : ℝ) < x then (1 : ℝ) else 0) := by
  rw [sum_boole]
  have hc : ⌈x⌉₊ ≤ N := Nat.ceil_le.2 hN
  have : (range N).filter (fun t : ℕ => (t : ℝ) < x) = range ⌈x⌉₊ := by
    ext t; simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨-, h⟩; exact Nat.lt_ceil.2 h
    · intro h; exact ⟨lt_of_lt_of_le h hc, Nat.lt_ceil.1 h⟩
  rw [this, card_range]
  exact Nat.le_ceil x

namespace FlagTree

variable {Ω : Type*} [Fintype Ω] (T : FlagTree Ω)

open scoped Classical in
/--
The dlt given by `max (logb 2 (T.cm i ω) - logb 2 (T.cm (i + B) ω) - ((B : ℝ) + 2 * logb 2
B)) 0`.
-/
def Dlt (B i : ℕ) (ω : Ω) : ℝ :=
  max (logb 2 (T.cm i ω) - logb 2 (T.cm (i + B) ω) - ((B : ℝ) + 2 * logb 2 B)) 0

open scoped Classical in
theorem Dlt_nonneg (B i : ℕ) (ω : Ω) : 0 ≤ T.Dlt B i ω := le_max_right _ _

open scoped Classical in
theorem sum_J_le_Dlt (B : ℕ) {i j : ℕ} (ω : Ω) (hij : i ≤ j) (hj : j ≤ i + B) :
    ∑ k ∈ Ico i j, T.J k ω ≤ B + 2 * logb 2 B + T.Dlt B i ω := by
  have h1 : ∑ k ∈ Ico i j, T.J k ω = logb 2 (T.cm i ω) - logb 2 (T.cm j ω) := by
    rw [sum_Ico_eq_sub _ hij, T.sum_infoP triv, T.sum_infoP triv]
    ring
  have h2 : logb 2 (T.cm (i + B) ω) ≤ logb 2 (T.cm j ω) :=
    logb_le_logb_of_le (by norm_num) (T.cmP_pos triv _ _) (T.cmP_anti triv hj ω)
  have h3 : logb 2 (T.cm i ω) - logb 2 (T.cm (i + B) ω) - ((B : ℝ) + 2 * logb 2 B) ≤
      T.Dlt B i ω := le_max_left _ _
  linarith

open scoped Classical in
theorem key_add_bounds (i d : ℕ) (ω : Ω) :
    2 ^ d * T.key i ω ≤ T.key (i + d) ω ∧ T.key (i + d) ω < 2 ^ d * T.key i ω + 2 ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h := T.key_succ (i + d) ω
    obtain ⟨h1, h2⟩ := ih
    rw [← add_assoc, pow_succ]
    constructor
    · have h3 : 2 * T.key (i + d) ω ≤ T.key (i + d + 1) ω := by omega
      linarith
    · have h3 : T.key (i + d + 1) ω ≤ 2 * T.key (i + d) ω + 1 := by omega
      have h4 : T.key (i + d) ω + 1 ≤ 2 ^ d * T.key i ω + 2 ^ d := h2
      linarith

open scoped Classical in
theorem mass_small_desc_le (B i : ℕ) (ω₀ : Ω) (c : ℝ) (hc : 0 ≤ c) :
    T.mass ((T.cellP triv i ω₀).filter fun ω => T.cm (i + B) ω < c * T.cm i ω₀) ≤
      2 ^ B * c * T.cm i ω₀ := by
  set s := (T.cellP triv i ω₀).filter fun ω => T.cm (i + B) ω < c * T.cm i ω₀ with hs
  set k := T.key i ω₀ with hk
  have hmaps : ∀ ω ∈ s, T.key (i + B) ω ∈ Ico (2 ^ B * k) (2 ^ B * k + 2 ^ B) := by
    intro ω hω
    have h1 := (T.mem_cell).1 (mem_filter.1 hω).1
    have h2 := T.key_add_bounds i B ω
    rw [h1] at h2
    exact mem_Ico.2 h2
  have hcard : (Ico (2 ^ B * k) (2 ^ B * k + 2 ^ B)).card = 2 ^ B := by
    rw [Int.card_Ico, add_sub_cancel_left]
    exact_mod_cast Int.toNat_natCast (2 ^ B)
  unfold mass
  rw [← sum_fiberwise_of_maps_to hmaps]
  calc ∑ b ∈ Ico (2 ^ B * k) (2 ^ B * k + 2 ^ B), ∑ ω ∈ s.filter (fun ω => T.key (i + B) ω = b),
      T.μ ω
      ≤ ∑ b ∈ Ico (2 ^ B * k) (2 ^ B * k + 2 ^ B), c * T.cm i ω₀ := by
        refine sum_le_sum fun b _ => ?_
        rcases (s.filter fun ω => T.key (i + B) ω = b).eq_empty_or_nonempty with he | ⟨ω₁, h₁⟩
        · rw [he, sum_empty]
          exact mul_nonneg hc (T.cmP_pos triv i ω₀).le
        · have h2 := (mem_filter.1 (mem_filter.1 h₁).1).2
          refine le_trans (T.mass_mono (t := T.cellP triv (i + B) ω₁) ?_) h2.le
          intro ω hω
          rw [T.mem_cell, (mem_filter.1 hω).2, (mem_filter.1 h₁).2]
    _ = 2 ^ B * c * T.cm i ω₀ := by
        rw [sum_const, hcard, nsmul_eq_mul]; push_cast; ring

open scoped Classical in
theorem sum_cell_Dlt_le (B : ℕ) (hB : 1 ≤ B) (i : ℕ) (ω₀ : Ω) :
    ∑ ω ∈ T.cellP triv i ω₀, T.μ ω * T.Dlt B i ω ≤
      ∑ ω ∈ T.cellP triv i ω₀, T.μ ω * (2 / (B : ℝ) ^ 2) := by
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ ω, T.Dlt B i ω ≤ N := by
    obtain ⟨N, hN⟩ := exists_nat_ge (∑ ω, T.Dlt B i ω)
    exact ⟨N, fun ω => (single_le_sum (f := fun ω => T.Dlt B i ω)
      (fun ω _ => T.Dlt_nonneg B i ω) (mem_univ ω)).trans hN⟩
  have hc : ∀ t : ℕ, 0 < ((2 : ℝ) ^ B * (B : ℝ) ^ 2 * 2 ^ t)⁻¹ := fun t => by positivity
  have hcm : 0 < T.cm i ω₀ := T.cmP_pos triv i ω₀
  have hlog : ∀ t : ℕ, logb 2 (((2 : ℝ) ^ B * (B : ℝ) ^ 2 * 2 ^ t)⁻¹ * T.cm i ω₀) =
      logb 2 (T.cm i ω₀) - (B + 2 * logb 2 B + t) := by
    intro t
    rw [logb_mul (hc t).ne' hcm.ne', logb_inv, logb_mul (by positivity) (by positivity),
      logb_mul (by positivity) (by positivity), logb_pow, logb_pow, logb_pow,
      logb_self_eq_one (by norm_num)]
    push_cast
    ring
  have hstep : ∀ (t : ℕ) (ω : Ω), ω ∈ T.cellP triv i ω₀ → (t : ℝ) < T.Dlt B i ω →
      T.cm (i + B) ω < ((2 : ℝ) ^ B * (B : ℝ) ^ 2 * 2 ^ t)⁻¹ * T.cm i ω₀ := by
    intro t ω hω ht
    unfold Dlt at ht
    rw [lt_max_iff] at ht
    rcases ht with ht | ht
    · rw [show T.cm i ω = T.cm i ω₀ from T.cmP_congr triv hω] at ht
      rw [← logb_lt_logb_iff (b := 2) (by norm_num) (T.cmP_pos triv _ _) (mul_pos (hc t) hcm),
        hlog]
      linarith
    · exact absurd ht (not_lt.2 (Nat.cast_nonneg t))
  calc ∑ ω ∈ T.cellP triv i ω₀, T.μ ω * T.Dlt B i ω
      ≤ ∑ ω ∈ T.cellP triv i ω₀,
          T.μ ω * ∑ t ∈ range N, (if (t : ℝ) < T.Dlt B i ω then (1 : ℝ) else 0) :=
        sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
          (le_sum_indicator (T.Dlt_nonneg B i ω) (hN ω)) (T.μ_pos ω).le
    _ = ∑ t ∈ range N, ∑ ω ∈ T.cellP triv i ω₀,
          T.μ ω * (if (t : ℝ) < T.Dlt B i ω then (1 : ℝ) else 0) := by
        simp_rw [mul_sum]
        exact sum_comm
    _ ≤ ∑ t ∈ range N, (1 / (B : ℝ) ^ 2 * T.cm i ω₀) * (1 / 2) ^ t := by
        refine sum_le_sum fun t _ => ?_
        simp_rw [mul_ite, mul_one, mul_zero]
        rw [← sum_filter]
        calc T.mass ((T.cellP triv i ω₀).filter fun ω => (t : ℝ) < T.Dlt B i ω)
            ≤ T.mass ((T.cellP triv i ω₀).filter fun ω =>
                T.cm (i + B) ω < ((2 : ℝ) ^ B * (B : ℝ) ^ 2 * 2 ^ t)⁻¹ * T.cm i ω₀) := by
              refine T.mass_mono fun ω hω => ?_
              rw [mem_filter] at hω ⊢
              exact ⟨hω.1, hstep t ω hω.1 hω.2⟩
          _ ≤ 2 ^ B * ((2 : ℝ) ^ B * (B : ℝ) ^ 2 * 2 ^ t)⁻¹ * T.cm i ω₀ :=
              T.mass_small_desc_le B i ω₀ _ (hc t).le
          _ = (1 / (B : ℝ) ^ 2 * T.cm i ω₀) * (1 / 2) ^ t := by
              rw [one_div_pow]
              field_simp
    _ ≤ (1 / (B : ℝ) ^ 2 * T.cm i ω₀) * 2 := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_geometric_two_le N) (by positivity)
    _ = ∑ ω ∈ T.cellP triv i ω₀, T.μ ω * (2 / (B : ℝ) ^ 2) := by
        rw [← sum_mul]
        change _ = T.cm i ω₀ * _
        ring

open scoped Classical in
theorem E_Dlt_le (B : ℕ) (hB : 1 ≤ B) (i : ℕ) (A : Ω → Prop)
    (hA : ∀ ω ω', T.key i ω' = T.key i ω → (A ω' ↔ A ω)) :
    ∑ ω, T.μ ω * (if A ω then T.Dlt B i ω else 0) ≤
      2 / (B : ℝ) ^ 2 * ∑ ω, T.μ ω * (if A ω then 1 else 0) := by
  have h := T.sum_le_sum_of_cellP triv i (fun ω => if A ω then (1 : ℝ) else 0) (T.Dlt B i)
    (fun _ => 2 / (B : ℝ) ^ 2)
    (fun ω ω' hω => by
      have := hA ω ω' ((T.mem_cell).1 hω)
      simp only [this])
    (fun ω => by split_ifs <;> norm_num)
    (fun ω₀ _ => T.sum_cell_Dlt_le B hB i ω₀)
  calc ∑ ω, T.μ ω * (if A ω then T.Dlt B i ω else 0)
      = ∑ ω, T.μ ω * (if A ω then (1 : ℝ) else 0) * T.Dlt B i ω := by
        refine sum_congr rfl fun ω _ => ?_
        split_ifs <;> ring
    _ ≤ ∑ ω, T.μ ω * (if A ω then (1 : ℝ) else 0) * (2 / (B : ℝ) ^ 2) := h
    _ = _ := by rw [← sum_mul, mul_comm]

open scoped Classical in
theorem E_sum_Dlt_le (τ : Ω → ℕ) (hτ : T.IsStop τ) (maj : ℕ → Ω → Prop)
    (hmaj : ∀ i ω ω', T.key i ω' = T.key i ω → (maj i ω' ↔ maj i ω)) (B : ℕ) (hB : 1 ≤ B) :
    T.E (fun ω => ∑ i ∈ range (τ ω), if maj i ω then T.Dlt B i ω else 0) ≤
      2 / (B : ℝ) ^ 2 * T.E (fun ω => ∑ i ∈ range (τ ω), if maj i ω then (1 : ℝ) else 0) := by
  set N := univ.sup τ with hN
  have key : ∀ f : ℕ → Ω → ℝ, T.E (fun ω => ∑ i ∈ range (τ ω), if maj i ω then f i ω else 0) =
      ∑ i ∈ range N, ∑ ω, T.μ ω * (if i < τ ω ∧ maj i ω then f i ω else 0) := by
    intro f
    unfold E
    rw [sum_comm]
    refine sum_congr rfl fun ω _ => ?_
    rw [← mul_sum]
    congr 1
    change ∑ i ∈ range (τ ω), (if maj i ω then f i ω else 0) = _
    have hsub : range (τ ω) = (range N).filter fun i => i < τ ω := by
      ext i
      rw [mem_filter, mem_range, mem_range]
      exact ⟨fun h => ⟨h.trans_le (le_sup (f := τ) (mem_univ ω)), h⟩, fun h => h.2⟩
    rw [hsub, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases h1 : i < τ ω <;> by_cases h2 : maj i ω <;> simp [h1, h2]
  rw [key (fun i ω => T.Dlt B i ω), key (fun _ _ => 1), mul_sum]
  refine sum_le_sum fun i _ => ?_
  have h := T.E_Dlt_le B hB i (fun ω => i < τ ω ∧ maj i ω) fun ω ω' h => by
    rw [hτ i ω ω' h, hmaj i ω ω' h]
  convert h

end FlagTree

end

end Halving.Segments
