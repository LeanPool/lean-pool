/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import LeanPool.SharpSingularity.Section2.TwistGroup
public import LeanPool.SharpSingularity.Section2.CosetGap
public import LeanPool.SharpSingularity.Defs

/-!
# Admitted words have far types

Let `q = p r` with distinct odd primes `p, r`, and let `t : Fin n → (ℤ/q)²` be a word whose
first coordinates `x` are far from constant modulo `p` and modulo `r` (the gate of (2)), and,
when `k = 0`, whose second coordinates `y` are far from constant modulo `q`. Then the type of
`t`, transported to the twisted group `Γ_k`, is `δ`-far from every coset of every self-dual
subgroup (`T = ⌊δ n⌋`, so `δ n < T + 1`).

* For `q ∤ k` some `ℓ ∈ {p, r}` has `ℓ ∤ 2k`, so `x` is constant modulo `ℓ` on each coset.
* For `k = 0` each prime pins `x` or `y`; if `y` is pinned at both, it is constant modulo `q`.
-/

@[expose] public section


namespace SharpSingularity

open Finset

variable {n : ℕ}

/-- Mass of a set under the type of a word, transported along `e`. -/
theorem sum_cnt_filter {Λ G : Type*} [DecidableEq Λ] [Fintype G]
    (e : Λ ≃ G) (t : Fin n → Λ) (P : G → Prop) [DecidablePred P] :
    ∑ x ∈ univ.filter P, (cnt t (e.symm x) : ℝ) / n =
      ((univ.filter fun i => P (e (t i))).card : ℝ) / n := by
  classical
  rw [← sum_div]
  congr 1
  have h : ∀ x, (cnt t (e.symm x) : ℝ) = ∑ i, if e (t i) = x then (1 : ℝ) else 0 := by
    intro x
    unfold cnt
    rw [Finset.card_filter]
    push_cast
    refine sum_congr rfl fun i _ => ?_
    simp only [Equiv.eq_symm_apply]
  simp only [h]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, mem_filter, mem_univ, true_and]
  rw [Finset.card_filter]
  push_cast
  rfl

/-- If a label statistic `χ` is constant on a set `S` while the word takes more than `T`
values off that constant, the set has mass at most `1 - δ`. -/
theorem mass_le_of_const {Λ G M : Type*} [DecidableEq Λ] [Fintype G]
    [DecidableEq M] (e : Λ ≃ G) {T : ℕ} (hn : 0 < n) (t : Fin n → Λ)
    (χ : Λ → M) (S : G → Prop) [DecidablePred S] (c0 : M)
    (hS : ∀ x, S x → χ (e.symm x) = c0)
    (hfar : T < (univ.filter fun i => χ (t i) ≠ c0).card) {δ : ℝ} (hδ : δ * n < T + 1) :
    ∑ x ∈ univ.filter S, (cnt t (e.symm x) : ℝ) / n ≤ 1 - δ := by
  classical
  rw [sum_cnt_filter]
  have hsub : (univ.filter fun i => S (e (t i))) ⊆ univ.filter fun i => χ (t i) = c0 := by
    intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    simpa using hS _ hi
  have hcard := card_le_card hsub
  have hsplit := card_filter_add_card_filter_not
    (s := (univ : Finset (Fin n))) (fun i => χ (t i) = c0)
  simp only [card_univ, Fintype.card_fin] at hsplit
  simp only [ne_eq] at hfar
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ hn']
  have h1 : ((univ.filter fun i => S (e (t i))).card : ℝ) + T + 1 ≤ n := by
    have : (univ.filter fun i => S (e (t i))).card + T + 1 ≤ n := by omega
    exact_mod_cast this
  nlinarith

theorem lt_card_of_not_nearConst {m T : ℕ} {x : Fin n → ZMod m} (h : ¬ NearConst T x)
    (c : ZMod m) : T < (univ.filter fun i => x i ≠ c).card := by
  by_contra h'
  push Not at h'
  refine h ⟨c, ?_⟩
  have : {i | x i ≠ c} = ↑(univ.filter fun i => x i ≠ c) := by ext; simp
  rw [this, Set.ncard_coe_finset]
  exact h'

section pin

variable {q : ℕ} [NeZero q]

open Classical in
/-- A pinned first coordinate modulo `ℓ` makes the type far. -/
theorem isFar_of_pinX {k ℓ : ℕ} (hℓq : ℓ ∣ q) {T : ℕ} (hn : 0 < n)
    (t : Fin n → ZMod q × ZMod q)
    (hx : ¬ NearConst T (fun i => ((t i).1).cast : Fin n → ZMod ℓ)) {δ : ℝ}
    (hδ : δ * n < T + 1) (H : AddSubgroup (TwistGroup q k))
    (hH : ∀ h ∈ H, ZMod.castHom hℓq (ZMod ℓ) (twX q k h) = 0)
    (a0 : TwistGroup q k) :
    ∑ x ∈ univ.filter (fun x => x - a0 ∈ H),
        (cnt t ((Equiv.ofBijective _ (twEmb_bijective q k)).symm x) : ℝ) / n ≤ 1 - δ := by
  set e := Equiv.ofBijective _ (twEmb_bijective q k)
  have he : ∀ x, (e.symm x).1 = twX q k x := by
    intro x
    conv_rhs => rw [← e.apply_symm_apply x]
    exact (twX_emb q k _).symm
  refine mass_le_of_const e hn t (fun s => ZMod.castHom hℓq (ZMod ℓ) s.1) _
    (ZMod.castHom hℓq (ZMod ℓ) (twX q k a0)) (fun x hx => ?_) ?_ hδ
  · have := hH _ hx
    rw [map_sub, map_sub, sub_eq_zero] at this
    simp only [he]
    exact this
  · have := lt_card_of_not_nearConst hx (ZMod.castHom hℓq (ZMod ℓ) (twX q k a0))
    convert this using 3; rw [ZMod.castHom_apply]

open Classical in
/-- A pinned second coordinate (`k = 0`) makes the type far. -/
theorem isFar_of_pinY0 {T : ℕ} (hn : 0 < n) (t : Fin n → ZMod q × ZMod q)
    (hy : ¬ NearConst T (fun i => (t i).2)) {δ : ℝ} (hδ : δ * n < T + 1)
    (H : AddSubgroup (TwistGroup q 0)) (hH : ∀ h ∈ H, twY0 q h = 0) (a0 : TwistGroup q 0) :
    ∑ x ∈ univ.filter (fun x => x - a0 ∈ H),
        (cnt t ((Equiv.ofBijective _ (twEmb_bijective q 0)).symm x) : ℝ) / n ≤ 1 - δ := by
  set e := Equiv.ofBijective _ (twEmb_bijective q 0)
  have he : ∀ x, (e.symm x).2 = twY0 q x := by
    intro x
    conv_rhs => rw [← e.apply_symm_apply x]
    exact (twY0_emb q _).symm
  refine mass_le_of_const e hn t (fun s => s.2) _ (twY0 q a0) (fun x hx => ?_)
    (lt_card_of_not_nearConst hy _) hδ
  have h0 := hH _ hx
  rw [map_sub, sub_eq_zero] at h0
  simp only [he]
  exact h0

/-- **Far types at one odd prime, `k = 0`**: both coordinates far from constant. -/
theorem isFar_twist_prime {p : ℕ} [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2) {T : ℕ}
    (hn : 0 < n) (t : Fin n → ZMod p × ZMod p) (hx : ¬ NearConst T (fun i => (t i).1))
    (hy : ¬ NearConst T (fun i => (t i).2)) {δ : ℝ} (hδ : δ * n < T + 1) :
    IsFar (twW p 0)
      (fun x => (cnt t ((Equiv.ofBijective _ (twEmb_bijective p 0)).symm x) : ℝ) / n) δ := by
  intro H hH a0
  have hiso : ∀ h ∈ H, twW p 0 h h = 1 := fun h hh => (hH h).mp hh h hh
  rcases twX_or_twY0 p hp hp2 (dvd_refl p) hiso with hX | hY
  · refine isFar_of_pinX (dvd_refl p) hn t ?_ hδ H hX a0
    simpa only [ZMod.cast_id', id] using hx
  · refine isFar_of_pinY0 hn t hy hδ H (fun h hh => ?_) a0
    have := hY h hh
    rwa [ZMod.castHom_apply, ZMod.cast_id', id] at this

end pin

section far

variable {p r : ℕ} [NeZero (p * r)]

/-- A first coordinate pinned at a prime `ℓ ∤ 2k`. -/
theorem isFar_twist_of_prime {k ℓ : ℕ} (hℓ : ℓ.Prime) (hℓq : ℓ ∣ p * r) (hℓk : ¬ ℓ ∣ 2 * k)
    {T : ℕ} (hn : 0 < n) (t : Fin n → ZMod (p * r) × ZMod (p * r))
    (hx : ¬ NearConst T (fun i => ((t i).1).cast : Fin n → ZMod ℓ)) {δ : ℝ}
    (hδ : δ * n < T + 1) :
    IsFar (twW (p * r) k)
      (fun x => (cnt t ((Equiv.ofBijective _ (twEmb_bijective (p * r) k)).symm x) : ℝ) / n)
      δ := by
  intro H hH a0
  exact isFar_of_pinX hℓq hn t hx hδ H
    (fun h hh => twX_cast_eq_zero (p * r) k hℓ hℓq hℓk ((hH h).mp hh h hh)) a0

theorem not_dvd_two_mul {ℓ k : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hk : ¬ ℓ ∣ k) :
    ¬ ℓ ∣ 2 * k := by
  intro h
  rcases (Nat.Prime.dvd_mul hℓ).mp h with h2 | h2
  · exact hℓ2 ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp h2)
  · exact hk h2

/-- **Far types, `q ∤ k`.** -/
theorem isFar_twist_of_not_dvd (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r) (hp2 : p ≠ 2)
    (hr2 : r ≠ 2) {k : ℕ} (hk : ¬ p * r ∣ k) {T : ℕ} (hn : 0 < n)
    (t : Fin n → ZMod (p * r) × ZMod (p * r))
    (hxp : ¬ NearConst T (fun i => ((t i).1).cast : Fin n → ZMod p))
    (hxr : ¬ NearConst T (fun i => ((t i).1).cast : Fin n → ZMod r)) {δ : ℝ}
    (hδ : δ * n < T + 1) :
    IsFar (twW (p * r) k)
      (fun x => (cnt t ((Equiv.ofBijective _ (twEmb_bijective (p * r) k)).symm x) : ℝ) / n)
      δ := by
  by_cases hpk : p ∣ k
  · have hrk : ¬ r ∣ k := fun hrk =>
      hk (Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes hp hr).mpr hpr) hpk hrk)
    exact isFar_twist_of_prime hr (dvd_mul_left r p) (not_dvd_two_mul hr hr2 hrk) hn t hxr hδ
  · exact isFar_twist_of_prime hp (dvd_mul_right p r) (not_dvd_two_mul hp hp2 hpk) hn t hxp hδ

theorem eq_zero_of_cast_eq_zero (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r) {z : ZMod (p * r)}
    (h1 : ZMod.castHom (dvd_mul_right p r) (ZMod p) z = 0)
    (h2 : ZMod.castHom (dvd_mul_left r p) (ZMod r) z = 0) : z = 0 := by
  rw [← ZMod.natCast_zmod_val z, map_natCast] at h1 h2
  rw [← ZMod.natCast_zmod_val z]
  rw [ZMod.natCast_eq_zero_iff] at h1 h2 ⊢
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes hp hr).mpr hpr) h1 h2

open Classical in
/-- **Far types, `k = 0`.** -/
theorem isFar_twist_zero (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r) (hp2 : p ≠ 2)
    (hr2 : r ≠ 2) {k : ℕ} (hk : k = 0) {T : ℕ} (hn : 0 < n)
    (t : Fin n → ZMod (p * r) × ZMod (p * r))
    (hxp : ¬ NearConst T (fun i => ((t i).1).cast : Fin n → ZMod p))
    (hxr : ¬ NearConst T (fun i => ((t i).1).cast : Fin n → ZMod r))
    (hy : ¬ NearConst T (fun i => (t i).2)) {δ : ℝ} (hδ : δ * n < T + 1) :
    IsFar (twW (p * r) k)
      (fun x => (cnt t ((Equiv.ofBijective _ (twEmb_bijective (p * r) k)).symm x) : ℝ) / n)
      δ := by
  subst hk
  intro H hH a0
  have hiso : ∀ h ∈ H, twW (p * r) 0 h h = 1 := fun h hh => (hH h).mp hh h hh
  rcases twX_or_twY0 (p * r) hp hp2 (dvd_mul_right p r) hiso with hX | hYp
  · exact isFar_of_pinX _ hn t hxp hδ H hX a0
  rcases twX_or_twY0 (p * r) hr hr2 (dvd_mul_left r p) hiso with hX | hYr
  · exact isFar_of_pinX _ hn t hxr hδ H hX a0
  set e := Equiv.ofBijective _ (twEmb_bijective (p * r) 0)
  have he : ∀ x, (e.symm x).2 = twY0 (p * r) x := by
    intro x
    conv_rhs => rw [← e.apply_symm_apply x]
    exact (twY0_emb (p * r) _).symm
  refine mass_le_of_const e hn t (fun s => s.2) _ (twY0 (p * r) a0) (fun x hx => ?_)
    (lt_card_of_not_nearConst hy _) hδ
  have h0 := eq_zero_of_cast_eq_zero hp hr hpr (hYp _ hx) (hYr _ hx)
  rw [map_sub, sub_eq_zero] at h0
  simp only [he]
  exact h0

/-- **Admitted words have far types** (`k : ℤ/q`). -/
theorem isFar_twist (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r) (hp2 : p ≠ 2) (hr2 : r ≠ 2)
    (k : ZMod (p * r)) {T : ℕ} (hn : 0 < n) (t : Fin n → ZMod (p * r) × ZMod (p * r))
    (hxp : ¬ NearConst T (fun i => ((t i).1).cast : Fin n → ZMod p))
    (hxr : ¬ NearConst T (fun i => ((t i).1).cast : Fin n → ZMod r))
    (hy : k = 0 → ¬ NearConst T (fun i => (t i).2)) {δ : ℝ} (hδ : δ * n < T + 1) :
    IsFar (twW (p * r) k.val)
      (fun x =>
        (cnt t ((Equiv.ofBijective _ (twEmb_bijective (p * r) k.val)).symm x) : ℝ) / n) δ := by
  by_cases hk : k = 0
  · exact isFar_twist_zero hp hr hpr hp2 hr2 (by rw [hk, ZMod.val_zero]) hn t hxp hxr (hy hk) hδ
  · refine isFar_twist_of_not_dvd hp hr hpr hp2 hr2 (fun hdvd => hk ?_) hn t hxp hxr hδ
    rw [← ZMod.natCast_zmod_val k, ZMod.natCast_eq_zero_iff]
    exact hdvd

end far

end SharpSingularity
