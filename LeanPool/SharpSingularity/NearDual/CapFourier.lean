/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import LeanPool.SharpSingularity.NearDual.Defs
public import LeanPool.SharpSingularity.TypeSum.Occupancy

/-!
# Fourier coefficients of the cap event, estimate (13)

For the cap event `E = {x : some residue occurs more than cap times}` on `(ℤ/p)^n` and
`L* = ⌊n/(cap+1)⌋`,
`|Ê(w)| ≤ (p+1)^{L*} (2L*/p)^{#supp w}`.
By inclusion–exclusion `1_E = ∑_{∅ ≠ L} (-1)^{|L|+1} 1_{F_L}` with
`F_L = {x : every a ∈ L occurs more than cap times}`, and `F_L = ∅` once `|L| > L*`.
Each `1_{F_L}` depends on `x` only through the pattern `i ↦ (x_i if x_i ∈ L, else ⋆)`;
summing over the fibres of the pattern, a coordinate with `w_i ≠ 0` contributes at most
`|L| + |∑_{b ∉ L} e(w_i b)| ≤ 2|L|`, and a coordinate with `w_i = 0` at most `p`.
-/

@[expose] public section


namespace SharpSingularity

open Finset

variable {n : ℕ} {p : ℕ} [NeZero p]

/-- Sums of characters against a predicate that is constant on the fibres of a coordinatewise
pattern map `ψ0`. -/
theorem norm_sum_fibreConst {β : Type*} [Fintype β] [DecidableEq β] (ψ0 : ZMod p → β)
    (P : (Fin n → ZMod p) → Prop) [DecidablePred P]
    (hP : ∀ x x', (∀ i, ψ0 (x i) = ψ0 (x' i)) → P x → P x') (w : Fin n → ZMod p) :
    ‖∑ x : Fin n → ZMod p, (if P x then (1 : ℂ) else 0) * eM p (w ⬝ᵥ x)‖ ≤
      ∏ i, ∑ c : β, ‖∑ b ∈ univ.filter (fun b => ψ0 b = c), eM p (w i * b)‖ := by
  classical
  rw [← sum_fiberwise univ (fun x : Fin n → ZMod p => fun i => ψ0 (x i)), Fintype.prod_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun y _ => ?_)
  have hfib : (univ.filter fun x : Fin n → ZMod p => (fun i => ψ0 (x i)) = y) =
      Fintype.piFinset fun i => univ.filter fun b => ψ0 b = y i := by
    ext x; simp [funext_iff]
  have hprod : ∑ x ∈ Fintype.piFinset (fun i => univ.filter fun b => ψ0 b = y i),
      eM p (w ⬝ᵥ x) = ∏ i, ∑ b ∈ univ.filter (fun b => ψ0 b = y i), eM p (w i * b) := by
    rw [prod_univ_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [dotProduct, addChar_map_sum]
  rw [hfib, ← norm_prod, ← hprod]
  by_cases h : ∃ x0 ∈ Fintype.piFinset (fun i => univ.filter fun b => ψ0 b = y i), P x0
  · obtain ⟨x0, hx0, hP0⟩ := h
    refine le_of_eq (congrArg _ (sum_congr rfl fun x hx => ?_))
    have : P x := hP x0 x (fun i => by
      simp only [Fintype.mem_piFinset, mem_filter, mem_univ, true_and] at hx0 hx
      rw [hx0, hx]) hP0
    simp only [this, ↓reduceIte, one_mul]
  · push Not at h
    rw [sum_eq_zero fun x hx => by simp only [h x hx, ↓reduceIte, zero_mul], norm_zero]
    exact norm_nonneg _

/-- The pattern map: keep labels in `L`, collapse the others. -/
def patL (L : Finset (ZMod p)) (b : ZMod p) : Option (ZMod p) := if b ∈ L then some b else none

theorem filter_patL_none (L : Finset (ZMod p)) :
    (univ.filter fun b => patL L b = none) = univ.filter fun b => b ∉ L := by
  ext b; unfold patL; by_cases h : b ∈ L <;> simp [h]

theorem filter_patL_some (L : Finset (ZMod p)) (c : ZMod p) :
    (univ.filter fun b => patL L b = some c) = L.filter fun b => b = c := by
  ext b; unfold patL; by_cases h : b ∈ L <;> simp [h]

/-- The trivial bound for any pattern map: the fibres partition `ℤ/p`. -/
theorem coord_bound_triv {β : Type*} [Fintype β] [DecidableEq β] (ψ0 : ZMod p → β)
    (a : ZMod p) : ∑ c : β, ‖∑ b ∈ univ.filter (fun b => ψ0 b = c), eM p (a * b)‖ ≤ p := by
  classical
  calc ∑ c : β, ‖∑ b ∈ univ.filter (fun b => ψ0 b = c), eM p (a * b)‖
      ≤ ∑ c : β, ((univ.filter (fun b => ψ0 b = c)).card : ℝ) := by
        refine sum_le_sum fun c _ => (norm_sum_le _ _).trans (le_of_eq ?_)
        rw [sum_congr rfl fun b _ => AddChar.norm_apply _ _, sum_const, nsmul_eq_mul, mul_one]
    _ = p := by
        rw [← Nat.cast_sum, ← card_eq_sum_card_fiberwise (fun _ _ => mem_coe.mpr (mem_univ _)),
          card_univ, ZMod.card]

/-- A coordinate with `a ≠ 0` contributes at most `2|L|`. -/
theorem coord_bound_ne (L : Finset (ZMod p)) {a : ZMod p} (ha : a ≠ 0) :
    ∑ c : Option (ZMod p), ‖∑ b ∈ univ.filter (fun b => patL L b = c), eM p (a * b)‖ ≤
      2 * L.card := by
  classical
  rw [Fintype.sum_option, filter_patL_none]
  have h1 : ‖∑ b ∈ univ.filter (fun b => b ∉ L), eM p (a * b)‖ ≤ L.card := by
    have hs := sum_filter_add_sum_filter_not univ (fun b => b ∈ L) (fun b => eM p (a * b))
    have h0 : ∑ b : ZMod p, eM p (a * b) = 0 := by
      have := AddChar.sum_mulShift (ψ := eM p) a (ZMod.isPrimitive_stdAddChar p)
      simp only [ha, ↓reduceIte] at this
      rw [Nat.cast_zero] at this
      rw [← this]; exact sum_congr rfl fun b _ => by rw [mul_comm]
    rw [h0, filter_mem_eq_inter, univ_inter] at hs
    rw [eq_neg_of_add_eq_zero_right hs, norm_neg]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    rw [sum_congr rfl fun b _ => AddChar.norm_apply _ _, sum_const, nsmul_eq_mul, mul_one]
  have h2 : ∑ c : ZMod p, ‖∑ b ∈ univ.filter (fun b => patL L b = some c), eM p (a * b)‖ ≤
      L.card := by
    simp_rw [filter_patL_some, filter_eq']
    calc ∑ c : ZMod p, ‖∑ b ∈ (if c ∈ L then {c} else ∅), eM p (a * b)‖
        ≤ ∑ c : ZMod p, (if c ∈ L then (1 : ℝ) else 0) := by
          refine sum_le_sum fun c _ => ?_
          split_ifs
          · rw [sum_singleton, AddChar.norm_apply]
          · simp
      _ = L.card := by rw [sum_boole, filter_mem_eq_inter, univ_inter]
  linarith

/-- The number of occurrences of the label `a` in the word `x`. -/
def labelCnt (x : Fin n → ZMod p) (a : ZMod p) : ℕ := (univ.filter fun i => x i = a).card

omit [NeZero p] in
theorem patL_eq_iff {L : Finset (ZMod p)} {b b' a : ZMod p} (ha : a ∈ L)
    (h : patL L b = patL L b') : b = a ↔ b' = a := by
  unfold patL at h
  constructor
  · rintro rfl
    simp only [ha, ↓reduceIte] at h
    split_ifs at h with h'
    simp_all
  · rintro rfl
    simp only [ha, ↓reduceIte] at h
    split_ifs at h with h'
    simp_all

/-- **The per-set bound.** -/
theorem norm_sum_allExceed (cap : ℕ) (L : Finset (ZMod p)) (w : Fin n → ZMod p) :
    ‖∑ x : Fin n → ZMod p, (if ∀ a ∈ L, cap < labelCnt x a then (1 : ℂ) else 0) *
      eM p (w ⬝ᵥ x)‖ ≤
      (p : ℝ) ^ n * ((2 * L.card : ℝ) / p) ^ (univ.filter fun i => w i ≠ 0).card := by
  classical
  have hp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  refine (norm_sum_fibreConst (patL L) _ (fun x x' hxx' hx a ha => ?_) w).trans ?_
  · have : (univ.filter fun i => x' i = a) = univ.filter fun i => x i = a := by
      ext i; simp only [mem_filter, mem_univ, true_and]
      exact (patL_eq_iff ha (hxx' i)).symm
    unfold labelCnt; rw [this]; exact hx a ha
  calc ∏ i, ∑ c : Option (ZMod p), ‖∑ b ∈ univ.filter (fun b => patL L b = c), eM p (w i * b)‖
      ≤ ∏ i, ((p : ℝ) * (if w i = 0 then 1 else (2 * L.card : ℝ) / p)) := by
        refine prod_le_prod₀ (fun i _ => sum_nonneg fun _ _ => norm_nonneg _) fun i _ => ?_
        by_cases hw : w i = 0
        · simp only [hw, ↓reduceIte, mul_one]; exact coord_bound_triv _ _
        · simp only [hw, ↓reduceIte]
          rw [mul_div_cancel₀ _ hp.ne']
          exact coord_bound_ne L hw
    _ = (p : ℝ) ^ n * ((2 * L.card : ℝ) / p) ^ (univ.filter fun i => w i ≠ 0).card := by
        rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_ite, prod_const_one,
          one_mul, prod_const]

open Classical in
omit [NeZero p] in
theorem capExceeded_iff (cap : ℕ) (x : Fin n → ZMod p) :
    CapExceeded cap x ↔ ∃ a, cap < labelCnt x a := by
  unfold CapExceeded labelCnt
  simp_rw [ncard_eq_card_filter]

open Classical in
/-- **Inclusion–exclusion** for the cap event. -/
theorem capIndicator_eq (cap : ℕ) (x : Fin n → ZMod p) :
    (if CapExceeded cap x then (1 : ℂ) else 0) =
      ∑ t ∈ (univ : Finset (ZMod p)).powerset.erase ∅,
        (-(-1) ^ t.card) * (if ∀ a ∈ t, cap < labelCnt x a then (1 : ℂ) else 0) := by
  set χ : ZMod p → ℂ := fun a => if cap < labelCnt x a then 1 else 0 with hχ
  have hprod : ∏ a, (-χ a + 1) = ∑ t ∈ (univ : Finset (ZMod p)).powerset,
      (-1) ^ t.card * (if ∀ a ∈ t, cap < labelCnt x a then (1 : ℂ) else 0) := by
    rw [prod_add]
    refine sum_congr rfl fun t _ => ?_
    rw [prod_const_one, mul_one, prod_neg, hχ, prod_boole]
    congr 1
    split_ifs <;> simp_all
  have hP : ∏ a, (-χ a + 1) = if CapExceeded cap x then 0 else 1 := by
    by_cases hE : CapExceeded cap x
    · obtain ⟨a, ha⟩ := (capExceeded_iff cap x).mp hE
      simp only [hE, ↓reduceIte]
      exact prod_eq_zero (mem_univ a) (by simp [hχ, ha])
    · have : ∀ a, ¬ cap < labelCnt x a := fun a h => hE ((capExceeded_iff cap x).mpr ⟨a, h⟩)
      simp only [hE, ↓reduceIte]
      exact prod_eq_one fun a _ => by simp [hχ, this a]
  rw [← add_sum_erase _ _ (empty_mem_powerset _)] at hprod
  simp only [card_empty, pow_zero, notMem_empty, IsEmpty.forall_iff, implies_true, ↓reduceIte,
    mul_one] at hprod
  rw [hP] at hprod
  have : ∑ t ∈ (univ : Finset (ZMod p)).powerset.erase ∅,
      (-(-1) ^ t.card) * (if ∀ a ∈ t, cap < labelCnt x a then (1 : ℂ) else 0) =
      -∑ t ∈ (univ : Finset (ZMod p)).powerset.erase ∅,
        (-1) ^ t.card * (if ∀ a ∈ t, cap < labelCnt x a then (1 : ℂ) else 0) := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun t _ => by ring
  rw [this]
  split_ifs at hprod ⊢ <;> linear_combination -hprod

omit [NeZero p] in
/-- No word has more than `n/(cap+1)` labels each occurring more than `cap` times. -/
theorem card_le_of_allExceed {cap : ℕ} {t : Finset (ZMod p)} {x : Fin n → ZMod p}
    (h : ∀ a ∈ t, cap < labelCnt x a) : t.card ≤ n / (cap + 1) := by
  classical
  rw [Nat.le_div_iff_mul_le (Nat.succ_pos cap)]
  calc t.card * (cap + 1) = ∑ _a ∈ t, (cap + 1) := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ a ∈ t, labelCnt x a := sum_le_sum fun a ha => h a ha
    _ = (univ.filter fun i => x i ∈ t).card := by
        unfold labelCnt; exact sum_card_fiberwise_eq_card_filter _ _ _
    _ ≤ n := (card_filter_le _ _).trans (by rw [card_univ, Fintype.card_fin])

/-- Sets of at most `K` labels. -/
theorem card_small_subsets (K : ℕ) :
    ((univ : Finset (ZMod p)).powerset.filter fun t => t.card ≤ K).card ≤ (p + 1) ^ K := by
  classical
  have hsub : ((univ : Finset (ZMod p)).powerset.filter fun t => t.card ≤ K) ⊆
      (range (K + 1)).biUnion fun k => powersetCard k (univ : Finset (ZMod p)) := by
    intro t ht
    simp only [mem_filter, mem_powerset] at ht
    simp only [mem_biUnion, mem_range, mem_powersetCard]
    exact ⟨t.card, by omega, ht.1, rfl⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  rw [add_pow]
  refine sum_le_sum fun k hk => ?_
  rw [card_powersetCard, card_univ, ZMod.card, one_pow, mul_one]
  have hk' : k ≤ K := by simp only [mem_range] at hk; omega
  calc p.choose k ≤ p ^ k := Nat.choose_le_pow p k
    _ ≤ p ^ k * K.choose k := Nat.le_mul_of_pos_right _ (Nat.choose_pos hk')

open Classical in
/-- **Estimate (13).** -/
theorem capFourier_le (cap : ℕ) (w : Fin n → ZMod p) :
    ‖fhat p (fun x => if CapExceeded cap x then 1 else 0) w‖ ≤
      ((p : ℝ) + 1) ^ (n / (cap + 1)) *
        ((2 * (n / (cap + 1) : ℕ) : ℝ) / p) ^ (univ.filter fun i => w i ≠ 0).card := by
  set K := n / (cap + 1)
  set u := (univ.filter fun i => w i ≠ 0).card
  have hp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  set G : Finset (ZMod p) → ℂ := fun t => ∑ x : Fin n → ZMod p,
    (if ∀ a ∈ t, cap < labelCnt x a then (1 : ℂ) else 0) * eM p (w ⬝ᵥ x) with hG
  set M : ℝ := (p : ℝ) ^ n * ((2 * K : ℝ) / p) ^ u with hM
  have hM0 : 0 ≤ M := by positivity
  have hGt : ∀ t, ‖G t‖ ≤ if t.card ≤ K then M else 0 := by
    intro t
    split_ifs with ht
    · refine (norm_sum_allExceed cap t w).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity))
      gcongr
    · rw [hG]
      beta_reduce
      rw [sum_eq_zero fun x _ => ?_, norm_zero]
      have : ¬ ∀ a ∈ t, cap < labelCnt x a := fun h => ht (card_le_of_allExceed h)
      simp only [this, ↓reduceIte, zero_mul]
  have hsum : ∑ x : Fin n → ZMod p,
      (((if CapExceeded cap x then 1 else 0 : ℝ)) : ℂ) * eM p (w ⬝ᵥ x) =
      ∑ t ∈ (univ : Finset (ZMod p)).powerset.erase ∅, (-(-1) ^ t.card) * G t := by
    simp_rw [hG, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    simp_rw [← mul_assoc]
    rw [← sum_mul, ← capIndicator_eq]
    congr 1
    split_ifs <;> simp
  unfold fhat
  rw [hsum, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  have hb : ‖∑ t ∈ (univ : Finset (ZMod p)).powerset.erase ∅, (-(-1) ^ t.card) * G t‖ ≤
      ((p : ℝ) + 1) ^ K * M := by
    calc ‖∑ t ∈ (univ : Finset (ZMod p)).powerset.erase ∅, (-(-1) ^ t.card) * G t‖
        ≤ ∑ t ∈ (univ : Finset (ZMod p)).powerset.erase ∅, ‖G t‖ := by
          refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun t _ => ?_))
          rw [norm_mul, norm_neg, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      _ ≤ ∑ t ∈ (univ : Finset (ZMod p)).powerset, (if t.card ≤ K then M else 0) :=
          (sum_le_sum fun t _ => hGt t).trans (sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
            fun t _ _ => by split_ifs <;> simp [hM0])
      _ = (((univ : Finset (ZMod p)).powerset.filter fun t => t.card ≤ K).card : ℝ) * M := by
          rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
      _ ≤ ((p : ℝ) + 1) ^ K * M := by
          refine mul_le_mul_of_nonneg_right ?_ hM0
          exact_mod_cast card_small_subsets K
  calc ((p : ℝ) ^ n)⁻¹ * ‖∑ t ∈ (univ : Finset (ZMod p)).powerset.erase ∅, (-(-1) ^ t.card) * G t‖
      ≤ ((p : ℝ) ^ n)⁻¹ * (((p : ℝ) + 1) ^ K * M) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = ((p : ℝ) + 1) ^ K * ((2 * K : ℝ) / p) ^ u := by
        rw [hM]; field_simp

open Classical in
/-- The trivial bound: `|Ê(w)| ≤ P(E)`. -/
theorem capFourier_le_prob (cap : ℕ) (w : Fin n → ZMod p) :
    ‖fhat p (fun x => if CapExceeded cap x then 1 else 0) w‖ ≤
      ((univ.filter fun x : Fin n → ZMod p => CapExceeded cap x).card : ℝ) / (p : ℝ) ^ n := by
  unfold fhat
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine (norm_sum_le _ _).trans ?_
  rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
  refine sum_le_sum fun x _ => ?_
  rw [norm_mul, AddChar.norm_apply, mul_one]
  by_cases h : CapExceeded cap x <;> simp [h]

end SharpSingularity
