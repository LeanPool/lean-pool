/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Logic.Equiv.Finset
public import Mathlib.Tactic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.GroupTheory.Perm.DomMulAct
public import Mathlib.Data.Sym.Card

/-!
# Factorial ratios and word types (Section 2)

Two elementary counting inputs to the bound `|C_W(π)| ≤ C^{k₀} Λ^{dn/2}` of Section 2:

* `multinomial_ratio_le`: the factorial ratio of (8) is at most
  `e (e√d)^{k₀} ∏ (c_a/n)^{(d-1)c_a}` (two-sided Stirling bounds);
* `sum_factorial_counts_le`: grouping words by type,
  `∑_t ∏_a n_a(t)!/N! = #types ≤ 2^(N + |Γ|)`.
-/

@[expose] public section

namespace SharpSingularity

open Finset Real

/-! ### Stirling bounds -/

/-- Upper Stirling bound `m! ≤ e √m (m/e)^m` for `m ≥ 1`. -/
theorem factorial_le_stirling_upper {m : ℕ} (hm : 1 ≤ m) :
    (m.factorial : ℝ) ≤ exp 1 * √(m : ℝ) * ((m : ℝ) / exp 1) ^ m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : Stirling.stirlingSeq m ≤ exp 1 / √2 := by
    rw [← Stirling.stirlingSeq_one]
    have := Stirling.stirlingSeq'_antitone (Nat.zero_le (m - 1))
    simp only [Function.comp, Nat.succ_eq_add_one, Nat.sub_add_cancel hm, zero_add] at this
    exact this
  have hpos : 0 < √(2 * m : ℝ) * ((m : ℝ) / exp 1) ^ m :=
    mul_pos (Real.sqrt_pos.mpr (by positivity)) (pow_pos (div_pos hm' (exp_pos 1)) m)
  have h2 : (m.factorial : ℝ) = Stirling.stirlingSeq m * (√(2 * m : ℝ) * ((m : ℝ) / exp 1) ^ m)
    := by
    unfold Stirling.stirlingSeq
    field_simp
  rw [h2]
  calc _ ≤ exp 1 / √2 * (√(2 * m : ℝ) * ((m : ℝ) / exp 1) ^ m) :=
        mul_le_mul_of_nonneg_right h1 hpos.le
    _ = exp 1 * √(m : ℝ) * ((m : ℝ) / exp 1) ^ m := by
        rw [Real.sqrt_mul (by norm_num)]
        have : (0 : ℝ) < √2 := by positivity
        field_simp

/-- `(dc)!/c! ≤ K(c) d^{dc} c^{(d-1)c} / e^{(d-1)c}` with `K(0) = 1`, `K(c) = e√d` otherwise. -/
theorem factorial_ratio_single (d c : ℕ) (hd : 1 ≤ d) :
    ((d * c).factorial : ℝ) / (c.factorial : ℝ) ≤
      (if c = 0 then 1 else exp 1 * √(d : ℝ)) *
        ((d : ℝ) ^ (d * c) * (c : ℝ) ^ ((d - 1) * c) / exp 1 ^ ((d - 1) * c)) := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  rw [ite_eq_right hc.ne']
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hdc : 1 ≤ d * c := Nat.mul_pos (by omega) hc
  have hU := factorial_le_stirling_upper hdc
  have hL := Stirling.le_factorial_stirling c
  have hLpos : 0 < √(2 * π * c) * ((c : ℝ) / exp 1) ^ c :=
    mul_pos (Real.sqrt_pos.mpr (by positivity)) (pow_pos (div_pos hc' (exp_pos 1)) c)
  set k := (d - 1) * c with hk
  have hkc : d * c = k + c := by
    rw [hk, ← add_one_mul]; congr 1; omega
  have e1 : (c : ℝ) ^ (d * c) = (c : ℝ) ^ k * (c : ℝ) ^ c := by rw [← pow_add, hkc]
  have e2 : exp 1 ^ (d * c) = exp 1 ^ k * exp 1 ^ c := by rw [← pow_add, hkc]
  have hpi : (1 : ℝ) ≤ √(2 * π) := by
    rw [Real.one_le_sqrt]; nlinarith [Real.pi_gt_three]
  calc ((d * c).factorial : ℝ) / (c.factorial : ℝ)
      ≤ (exp 1 * √((d * c : ℕ) : ℝ) * (((d * c : ℕ) : ℝ) / exp 1) ^ (d * c)) /
          (√(2 * π * c) * ((c : ℝ) / exp 1) ^ c) :=
        div_le_div₀ (by positivity) hU hLpos hL
    _ = exp 1 * √(d : ℝ) / √(2 * π) *
          ((d : ℝ) ^ (d * c) * (c : ℝ) ^ k / exp 1 ^ k) := by
        rw [Nat.cast_mul, div_pow, mul_pow, e1, e2, div_pow, Real.sqrt_mul hd'.le,
          Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π)]
        have : (0 : ℝ) < √(c : ℝ) := Real.sqrt_pos.mpr hc'
        have : (0 : ℝ) < √(d : ℝ) := Real.sqrt_pos.mpr hd'
        have : (0 : ℝ) < √(2 * π) := by positivity
        field_simp
    _ ≤ exp 1 * √(d : ℝ) * ((d : ℝ) ^ (d * c) * (c : ℝ) ^ k / exp 1 ^ k) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact div_le_self (by positivity) hpi

/-- `n!/(dn)! ≤ e · e^{(d-1)n} / (d^{dn} n^{(d-1)n})` for `n ≥ 1`. -/
theorem factorial_ratio_global (d n : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n) :
    (n.factorial : ℝ) / ((d * n).factorial : ℝ) ≤
      exp 1 * exp 1 ^ ((d - 1) * n) / ((d : ℝ) ^ (d * n) * (n : ℝ) ^ ((d - 1) * n)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hU := factorial_le_stirling_upper hn
  have hL := Stirling.le_factorial_stirling (d * n)
  have hdn' : (0 : ℝ) < ((d * n : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (by omega) hn
  have hLpos : 0 < √(2 * π * ((d * n : ℕ) : ℝ)) * (((d * n : ℕ) : ℝ) / exp 1) ^ (d * n) :=
    mul_pos (Real.sqrt_pos.mpr (by positivity)) (pow_pos (div_pos hdn' (exp_pos 1)) _)
  set k := (d - 1) * n with hk
  have hkn : d * n = k + n := by
    rw [hk, ← add_one_mul]; congr 1; omega
  have e1 : (n : ℝ) ^ (d * n) = (n : ℝ) ^ k * (n : ℝ) ^ n := by rw [← pow_add, hkn]
  have e2 : exp 1 ^ (d * n) = exp 1 ^ k * exp 1 ^ n := by rw [← pow_add, hkn]
  have hpi : (1 : ℝ) ≤ √(2 * π * d) := by
    rw [Real.one_le_sqrt]
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith [Real.pi_gt_three]
  calc (n.factorial : ℝ) / ((d * n).factorial : ℝ)
      ≤ (exp 1 * √(n : ℝ) * ((n : ℝ) / exp 1) ^ n) /
          (√(2 * π * ((d * n : ℕ) : ℝ)) * (((d * n : ℕ) : ℝ) / exp 1) ^ (d * n)) :=
        div_le_div₀ (by positivity) hU hLpos hL
    _ = exp 1 / √(2 * π * d) *
          (exp 1 ^ k / ((d : ℝ) ^ (d * n) * (n : ℝ) ^ k)) := by
        simp only [Nat.cast_mul, div_pow, mul_pow]
        rw [e1, e2, show (2 * π * ((d : ℝ) * n)) = (2 * π * d) * n by ring,
          Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π * d)]
        have : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.mpr hn'
        have : (0 : ℝ) < √(2 * π * d) := by positivity
        field_simp
    _ ≤ exp 1 * (exp 1 ^ k / ((d : ℝ) ^ (d * n) * (n : ℝ) ^ k)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact div_le_self (by positivity) hpi
    _ = exp 1 * exp 1 ^ k / ((d : ℝ) ^ (d * n) * (n : ℝ) ^ k) := by ring

/-- `(n!/∏ c_a!) · (∏ (d c_a)!/(dn)!) ≤ e (e√d)^{k₀} ∏ (c_a/n)^{(d-1)c_a}`, `k₀ = #supp c`. -/
theorem multinomial_ratio_le {Γ : Type*} [Fintype Γ] (c : Γ → ℕ) (d : ℕ) (hd : 1 ≤ d)
    (hn : 0 < ∑ a, c a) :
    ((∑ a, c a).factorial : ℝ) / (∏ a, ((c a).factorial : ℝ)) *
      ((∏ a, ((d * c a).factorial : ℝ)) / ((d * ∑ a, c a).factorial : ℝ)) ≤
    Real.exp 1 * (Real.exp 1 * Real.sqrt d) ^ (univ.filter fun a => c a ≠ 0).card *
      ∏ a, ((c a : ℝ) / (∑ b, c b : ℕ)) ^ ((d - 1) * c a) := by
  classical
  set n := ∑ a, c a with hndef
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hE : (0 : ℝ) < exp 1 := exp_pos 1
  -- regroup
  have hre : ((n.factorial : ℝ) / (∏ a, ((c a).factorial : ℝ)) *
      ((∏ a, ((d * c a).factorial : ℝ)) / ((d * n).factorial : ℝ))) =
      (n.factorial : ℝ) / ((d * n).factorial : ℝ) *
        ∏ a, (((d * c a).factorial : ℝ) / ((c a).factorial : ℝ)) := by
    rw [prod_div_distrib]
    have h1 : (∏ a, ((c a).factorial : ℝ)) ≠ 0 :=
      prod_ne_zero_iff.mpr fun a _ => by positivity
    have h2 : ((d * n).factorial : ℝ) ≠ 0 := by positivity
    field_simp
  rw [hre]
  set K : Γ → ℝ := fun a => if c a = 0 then 1 else exp 1 * √(d : ℝ)
  set Y : Γ → ℝ := fun a =>
    (d : ℝ) ^ (d * c a) * (c a : ℝ) ^ ((d - 1) * c a) / exp 1 ^ ((d - 1) * c a)
  have hK0 : ∀ a, 0 ≤ K a := fun a => by
    simp only [K]; split_ifs <;> positivity
  have hY0 : ∀ a, 0 ≤ Y a := fun a => by simp only [Y]; positivity
  have hstep : (n.factorial : ℝ) / ((d * n).factorial : ℝ) *
      ∏ a, (((d * c a).factorial : ℝ) / ((c a).factorial : ℝ)) ≤
      (exp 1 * exp 1 ^ ((d - 1) * n) / ((d : ℝ) ^ (d * n) * (n : ℝ) ^ ((d - 1) * n))) *
        ∏ a, (K a * Y a) :=
    mul_le_mul (factorial_ratio_global d n hd hn)
      (Finset.prod_le_prod₀ (fun a _ => by positivity) fun a _ => factorial_ratio_single d (c a) hd)
      (prod_nonneg fun a _ => by positivity) (by positivity)
  refine hstep.trans (le_of_eq ?_)
  -- evaluate the products
  have hKprod : ∏ a, K a = (exp 1 * √(d : ℝ)) ^ (univ.filter fun a => c a ≠ 0).card := by
    simp only [K]
    rw [prod_ite]
    simp only [prod_const_one, one_mul, prod_const]
  have hsum1 : ∑ a, d * c a = d * n := by rw [hndef, mul_sum]
  have hsum2 : ∑ a, (d - 1) * c a = (d - 1) * n := by rw [hndef, mul_sum]
  have hYprod : ∏ a, Y a = (d : ℝ) ^ (d * n) * (∏ a, (c a : ℝ) ^ ((d - 1) * c a)) /
      exp 1 ^ ((d - 1) * n) := by
    simp only [Y]
    rw [prod_div_distrib, prod_mul_distrib, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum, hsum1,
      hsum2]
  have hP : ∏ a, ((c a : ℝ) / (n : ℕ)) ^ ((d - 1) * c a) =
      (∏ a, (c a : ℝ) ^ ((d - 1) * c a)) / (n : ℝ) ^ ((d - 1) * n) := by
    simp only [div_pow]
    rw [prod_div_distrib, prod_pow_eq_pow_sum, hsum2]
  rw [prod_mul_distrib, hKprod, hYprod, hP]
  field_simp

/-! ### Words grouped by type -/

/-- The count vector (type) of a word. -/
def countVec {Γ : Type*} [DecidableEq Γ] {N : ℕ} (t : Fin N → Γ) : Γ → ℕ :=
  fun a => (univ.filter fun u => t u = a).card

theorem countVec_comp_perm {Γ : Type*} [DecidableEq Γ] {N : ℕ} (t : Fin N → Γ)
    (σ : Equiv.Perm (Fin N)) : countVec (t ∘ σ) = countVec t := by
  funext a
  unfold countVec
  rw [← card_map σ.toEmbedding]
  congr 1
  ext u
  simp only [mem_map, mem_filter, mem_univ, true_and, Function.comp, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨v, hv, rfl⟩; exact hv
  · intro hu; exact ⟨σ.symm u, by simpa using hu, by simp⟩

theorem exists_perm_of_countVec_eq {Γ : Type*} [DecidableEq Γ] {N : ℕ}
    {t t' : Fin N → Γ} (h : countVec t' = countVec t) : ∃ σ : Equiv.Perm (Fin N), t ∘ σ = t' := by
  have hc : ∀ a, Fintype.card {u // t' u = a} = Fintype.card {u // t u = a} := by
    intro a
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact congrFun h a
  let e : ∀ a, {u // t' u = a} ≃ {u // t u = a} := fun a => Fintype.equivOfCardEq (hc a)
  refine ⟨Equiv.ofFiberEquiv e, funext fun u => ?_⟩
  exact Equiv.ofFiberEquiv_map e u

/-- `#{t' of the same type as t} · ∏ n_a(t)! = N!`. -/
theorem card_fiber_mul_prod {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {N : ℕ} (t : Fin N → Γ) :
    (univ.filter fun t' : Fin N → Γ => countVec t' = countVec t).card *
      ∏ a, (countVec t a).factorial = N.factorial := by
  classical
  set F := univ.filter fun t' : Fin N → Γ => countVec t' = countVec t
  have hmaps : ∀ σ ∈ (univ : Finset (Equiv.Perm (Fin N))), t ∘ ⇑σ ∈ F := fun σ _ =>
    mem_filter.mpr ⟨mem_univ _, countVec_comp_perm t σ⟩
  have hfib : ∀ t' ∈ F, ((univ : Finset (Equiv.Perm (Fin N))).filter
      fun σ : Equiv.Perm (Fin N) => t ∘ ⇑σ = t').card = ∏ a, (countVec t a).factorial := by
    intro t' ht'
    obtain ⟨σ0, hσ0⟩ := exists_perm_of_countVec_eq (mem_filter.mp ht').2
    have hstab := DomMulAct.stabilizer_card t
    have hstab' : (univ.filter fun g : Equiv.Perm (Fin N) => t ∘ g = t).card =
        ∏ a, (countVec t a).factorial := by
      rw [← Fintype.card_subtype, hstab]
      refine prod_congr rfl fun a _ => ?_
      rw [Fintype.card_subtype]; rfl
    rw [← hstab']
    refine card_bij' (fun σ _ => σ * σ0⁻¹) (fun g _ => g * σ0) ?_ ?_ ?_ ?_
    · intro σ hσ
      have hσ' := (mem_filter.mp hσ).2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      funext u
      have := congrFun (hσ'.trans hσ0.symm) (σ0⁻¹ u)
      simpa [Equiv.Perm.mul_apply] using this
    · intro g hg
      have hg' := (mem_filter.mp hg).2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [← hσ0]
      funext u
      have := congrFun hg' (σ0 u)
      simpa [Equiv.Perm.mul_apply] using this
    · intro σ _; simp
    · intro g _; simp
  have h := card_eq_sum_card_fiberwise (s := (univ : Finset (Equiv.Perm (Fin N))))
    (t := F) (f := fun σ : Equiv.Perm (Fin N) => t ∘ ⇑σ) hmaps
  rw [card_univ, Fintype.card_perm, Fintype.card_fin, sum_congr rfl hfib, sum_const,
    smul_eq_mul] at h
  exact h.symm

theorem sum_inv_card_fiber {X Y : Type*} [DecidableEq Y] (s : Finset X) (f : X → Y) :
    ∑ x ∈ s, (1 : ℝ) / (s.filter fun x' => f x' = f x).card = (s.image f).card := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := f) (t := s.image f) fun x hx => mem_image_of_mem f hx]
  rw [card_eq_sum_ones, Nat.cast_sum]
  refine sum_congr rfl fun y hy => ?_
  have hne : (s.filter fun x => f x = y).Nonempty := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩
  have : ∀ x ∈ s.filter (fun x => f x = y),
      (1 : ℝ) / (s.filter fun x' => f x' = f x).card =
        1 / (s.filter fun x => f x = y).card := by
    intro x hx
    rw [(mem_filter.mp hx).2]
  rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
  have : (0 : ℝ) < (s.filter fun x => f x = y).card := by exact_mod_cast hne.card_pos
  field_simp
  simp

/-- The type of a word as an element of `Sym Γ N`. -/
def typeSym {Γ : Type*} {N : ℕ} (t : Fin N → Γ) : Sym Γ N :=
  ⟨Multiset.map t univ.val, by simp⟩

theorem countVec_eq_count {Γ : Type*} [DecidableEq Γ] {N : ℕ} (t : Fin N → Γ)
    (a : Γ) : countVec t a = Multiset.count a (typeSym t : Multiset Γ) := by
  change (univ.filter fun u => t u = a).card = Multiset.count a (Multiset.map t univ.val)
  rw [Multiset.count_map, card, filter_val]
  congr 1
  exact Multiset.filter_congr fun x _ => eq_comm

theorem card_image_countVec_le {Γ : Type*} [Fintype Γ] [DecidableEq Γ] (N : ℕ) :
    ((univ : Finset (Fin N → Γ)).image countVec).card ≤ 2 ^ (N + Fintype.card Γ) := by
  classical
  have hfac : (univ : Finset (Fin N → Γ)).image countVec =
      ((univ : Finset (Fin N → Γ)).image typeSym).image
        (fun s : Sym Γ N => fun a => Multiset.count a (s : Multiset Γ)) := by
    rw [image_image]
    congr 1
    funext t
    funext a
    exact countVec_eq_count t a
  rw [hfac]
  calc _ ≤ ((univ : Finset (Fin N → Γ)).image typeSym).card := card_image_le
    _ ≤ (univ : Finset (Sym Γ N)).card := card_le_card (subset_univ _)
    _ = (Fintype.card Γ + N - 1).choose N := by rw [card_univ, Sym.card_sym_eq_choose]
    _ ≤ 2 ^ (Fintype.card Γ + N - 1) := Nat.choose_le_two_pow _ _
    _ ≤ 2 ^ (N + Fintype.card Γ) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- Words grouped by type: `∑_t ∏_a n_a(t)!/N! = #types ≤ 2^(N + |Γ|)`. -/
theorem sum_factorial_counts_le {Γ : Type*} [Fintype Γ] [DecidableEq Γ] (N : ℕ) :
    ∑ t : Fin N → Γ, (∏ a, ((univ.filter fun u => t u = a).card.factorial : ℝ)) /
      (N.factorial : ℝ) ≤ 2 ^ (N + Fintype.card Γ) := by
  classical
  have h1 : ∀ t : Fin N → Γ, (∏ a, ((univ.filter fun u => t u = a).card.factorial : ℝ)) /
      (N.factorial : ℝ) =
      1 / ((univ : Finset (Fin N → Γ)).filter fun t' => countVec t' = countVec t).card := by
    intro t
    have h := card_fiber_mul_prod t
    have hmem : t ∈ (univ : Finset (Fin N → Γ)).filter fun t' => countVec t' = countVec t :=
      mem_filter.mpr ⟨mem_univ _, rfl⟩
    have hF : (0 : ℝ) < ((univ : Finset (Fin N → Γ)).filter
        fun t' => countVec t' = countVec t).card := by
      exact_mod_cast card_pos.mpr ⟨t, hmem⟩
    have h' : (((univ : Finset (Fin N → Γ)).filter
        fun t' => countVec t' = countVec t).card : ℝ) *
        (∏ a, ((univ.filter fun u => t u = a).card.factorial : ℝ)) = N.factorial := by
      exact_mod_cast h
    have hN : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
    rw [div_eq_div_iff hN.ne' hF.ne', one_mul, ← h', mul_comm]
  simp_rw [h1]
  rw [sum_inv_card_fiber]
  exact_mod_cast card_image_countVec_le N

end SharpSingularity
